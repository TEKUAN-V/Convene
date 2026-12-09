"""Convene server: accounts, games, anonymous random chat, friends and friend messages (MongoDB).

Run:  uvicorn server:app --port 8000 --reload
"""
import asyncio
import difflib
import hashlib
import json
import os
import re
import secrets
import time
import traceback
import urllib.request
from collections import defaultdict, deque
from contextlib import asynccontextmanager
from datetime import datetime, timedelta, timezone

import bcrypt
from bson import ObjectId
from bson.errors import InvalidId
from dotenv import load_dotenv
from fastapi import FastAPI, Header, HTTPException, Request, WebSocket, WebSocketDisconnect
from fastapi.concurrency import run_in_threadpool
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import FileResponse, JSONResponse, Response
from pathlib import Path
from pydantic import BaseModel, Field
from pymongo import AsyncMongoClient
from pymongo.errors import DuplicateKeyError

load_dotenv()

MONGO_URL = os.getenv("MONGO_URL", "").strip()
DB_NAME = os.getenv("DB_NAME", "convene")
ORIGINS = [o.strip() for o in os.getenv("ALLOWED_ORIGINS", "*").split(",") if o.strip()]
GROQ_KEY = os.getenv("GROQ_API_KEY", "").strip()   # leave empty to switch the AI bot off
GROQ_MODEL = os.getenv("GROQ_MODEL", "openai/gpt-oss-120b").strip()
BOT_USER_DAILY = int(os.getenv("BOT_USER_DAILY", "60"))      # bot replies per person per day
BOT_GLOBAL_DAILY = int(os.getenv("BOT_GLOBAL_DAILY", "900"))  # bot replies for the whole site per day
ON_RENDER = bool(os.getenv("RENDER"))  # Render sets this automatically
TERMS_VERSION = "2026-12"  # bump this when the Terms change: everyone is asked to accept again
SESSION_DAYS = 30
MAX_GAMES_PER_USER = 30
MAX_MESSAGE_LEN = 500
MAX_CONNECTIONS_PER_USER = 5
AVOID_SECONDS = 15  # after pressing "Next", don't re-match the same person for this long
BANNER_COUNT = 12   # profile banners the page offers (stored as a number)
COLOR_COUNT = 10    # avatar colours the page offers (stored as a number)
MAX_BIO = 160
# Usernames (comma separated, any capitalisation) allowed to open the admin page. Set ADMIN_USERS in .env.
ADMINS = {u.strip().lower() for u in os.getenv("ADMIN_USERS", "").split(",") if u.strip()}
BAN_DAYS = {"1d": 1, "7d": 7, "30d": 30, "permanent": None}

# Most popular first: the position in this list is used to order the game picker.
SEED_GAMES = [
    "Minecraft", "Fortnite", "Roblox", "Valorant", "League of Legends", "Counter-Strike 2",
    "Call of Duty: Warzone", "Apex Legends", "Grand Theft Auto V", "Dota 2", "Overwatch 2",
    "Rocket League", "Among Us", "Genshin Impact", "Elden Ring", "EA Sports FC 25", "Rainbow Six Siege",
    "PUBG: Battlegrounds", "Free Fire", "Mobile Legends: Bang Bang", "Clash of Clans", "Clash Royale",
    "Brawl Stars", "Terraria", "Stardew Valley", "Rust", "ARK: Survival Evolved", "Palworld",
    "Helldivers 2", "Baldur's Gate 3", "Cyberpunk 2077", "The Witcher 3", "Red Dead Redemption 2",
    "World of Warcraft", "Final Fantasy XIV", "Diablo IV", "Path of Exile", "Destiny 2", "Warframe",
    "Sea of Thieves", "No Man's Sky", "Lethal Company", "Phasmophobia", "Fall Guys", "Valheim",
    "Dead by Daylight", "Left 4 Dead 2", "Team Fortress 2", "Escape from Tarkov", "DayZ",
    "Super Smash Bros", "Mario Kart", "Animal Crossing", "Splatoon", "Pokemon", "The Legend of Zelda",
    "Monster Hunter", "Skyrim", "Fallout 76", "Hades", "Hollow Knight", "Overcooked", "It Takes Two",
    "Tekken 8", "Street Fighter 6", "Mortal Kombat 1", "NBA 2K", "Madden NFL", "Teamfight Tactics",
    "Hearthstone", "StarCraft II", "Age of Empires II", "Civilization VI", "Satisfactory", "Factorio",
    "Chess", "Hunt: Showdown", "Lost Ark",
]


def now():
    return datetime.now(timezone.utc)


def iso(dt):
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc)
    return dt.astimezone(timezone.utc).isoformat().replace("+00:00", "Z")


# ---------- game name helpers ----------

def game_key(name: str) -> str:
    """Lowercase letters and digits only, so 'Counter-Strike 2' and 'counter strike2' match."""
    return re.sub(r"[\W_]+", "", name.lower())


def clean_game_name(raw: str) -> str:
    s = re.sub(r"\s+", " ", raw).strip()
    s = re.sub(r"[^\w :'&.!+\-]", "", s).strip()
    if s == s.lower():  # typed in all lowercase: capitalise each word
        s = " ".join(w[:1].upper() + w[1:] for w in s.split(" "))
    return s


async def seed_games(db):
    for rank, name in enumerate(SEED_GAMES):
        try:
            await db.games.update_one(
                {"key": game_key(name)},
                {"$setOnInsert": {
                    "name": name, "name_lower": name.lower(), "key": game_key(name),
                    "rank": rank, "approved": True, "created_by": None, "created_at": now(),
                }},
                upsert=True,
            )
        except DuplicateKeyError:
            pass


# ---------- live connections, matchmaking and anonymous sessions (kept in memory) ----------

class Member:
    __slots__ = ("uid", "name", "ws")

    def __init__(self, uid, name, ws):
        self.uid, self.name, self.ws = uid, name, ws


class Session:
    """One anonymous 1-to-1 chat. Names are never sent to the other side."""

    def __init__(self, game_id, game_name, a: Member, b: Member):
        self.id = secrets.token_urlsafe(8)
        self.game_id = game_id
        self.game_name = game_name
        self.members = (a, b)
        self.log = deque(maxlen=40)  # recent messages, kept only so a report can include them

    def me(self, ws):
        return self.members[0] if self.members[0].ws is ws else self.members[1]

    def other(self, ws):
        return self.members[1] if self.members[0].ws is ws else self.members[0]


def pair_key(a, b) -> str:
    x, y = sorted([str(a), str(b)])
    return "%s:%s" % (x, y)


def _avoided(a, b) -> bool:
    t = time.monotonic()
    return bool(
        (a["avoid"] is not None and a["avoid"] == b["uid"] and t - a["t"] < AVOID_SECONDS)
        or (b["avoid"] is not None and b["avoid"] == a["uid"] and t - b["t"] < AVOID_SECONDS)
    )


async def is_blocked(db, a: str, b: str) -> bool:
    A, B = ObjectId(a), ObjectId(b)
    found = await db.blocks.find_one({"$or": [
        {"user_id": A, "blocked_id": B},
        {"user_id": B, "blocked_id": A},
    ]})
    return bool(found)


class Hub:
    def __init__(self):
        self.conns = {}     # user id (str) -> {websocket: username}
        self.queues = {}    # game id (str) -> [waiting entries], oldest first
        self.queued = {}    # websocket -> its waiting entry
        self.sessions = {}  # websocket -> Session
        self.bots = {}      # websocket -> AI bot chat (only while that person waits in the queue)
        self.lock = asyncio.Lock()

    def is_online(self, uid: str) -> bool:
        return uid in self.conns

    async def kick(self, uid: str):
        """Close every live connection of this account (used when it gets banned)."""
        for ws in list(self.conns.get(uid, {})):
            try:
                await ws.close(code=4401)
            except Exception:
                pass

    def waiting(self) -> dict:
        return {g: len(q) for g, q in self.queues.items() if q}

    async def send(self, ws, payload):
        try:
            await ws.send_json(payload)
        except Exception:
            pass

    async def notify(self, uid: str, payload):
        for ws in list(self.conns.get(uid, {})):
            await self.send(ws, payload)

    def add_conn(self, uid, ws, name) -> bool:
        first = uid not in self.conns
        self.conns.setdefault(uid, {})[ws] = name
        return first

    def remove_conn(self, uid, ws) -> bool:
        members = self.conns.get(uid)
        if members is None:
            return False
        members.pop(ws, None)
        if not members:
            del self.conns[uid]
            return True
        return False

    async def leave_queue(self, ws) -> bool:
        self.bots.pop(ws, None)
        async with self.lock:
            entry = self.queued.pop(ws, None)
            if entry:
                q = self.queues.get(entry["game_id"], [])
                if entry in q:
                    q.remove(entry)
                if not q:
                    self.queues.pop(entry["game_id"], None)
        return entry is not None

    async def end_session(self, ws, tell_partner=True):
        sess = self.sessions.pop(ws, None)
        if not sess:
            return None
        other = sess.other(ws)
        self.sessions.pop(other.ws, None)
        if tell_partner:
            await self.send(other.ws, {"type": "partner_left"})
        return sess

    async def search(self, db, ws, uid, name, game, avoid=None):
        await self.leave_queue(ws)
        await self.end_session(ws)
        gid = str(game["_id"])
        entry = {"ws": ws, "uid": uid, "name": name, "game_id": gid,
                 "game_name": game["name"], "avoid": avoid, "t": time.monotonic()}
        partner = None
        async with self.lock:
            queue = self.queues.setdefault(gid, [])
            for cand in list(queue):
                if cand["uid"] == uid or _avoided(entry, cand):
                    continue
                if await is_blocked(db, uid, cand["uid"]):
                    continue
                partner = cand
                break
            if partner is None:
                queue.append(entry)
                self.queued[ws] = entry
            else:
                queue.remove(partner)
                self.queued.pop(partner["ws"], None)
                if not queue:
                    self.queues.pop(gid, None)
                sess = Session(gid, game["name"], Member(uid, name, ws),
                               Member(partner["uid"], partner["name"], partner["ws"]))
                self.sessions[ws] = sess
                self.sessions[partner["ws"]] = sess
                self.bots.pop(ws, None)
                self.bots.pop(partner["ws"], None)
        if partner is None:
            await self.send(ws, {"type": "searching", "game": game["name"]})
        else:
            for w in (ws, partner["ws"]):
                await self.send(w, {"type": "matched", "game": game["name"], "gameId": gid})


hub = Hub()


@asynccontextmanager
async def lifespan(app: FastAPI):
    if not MONGO_URL:
        raise RuntimeError(
            "MONGO_URL not found. Check that .env is in the same folder as server.py "
            "and line 1 starts with MONGO_URL="
        )
    if "<" in MONGO_URL or ">" in MONGO_URL:
        raise RuntimeError(
            "MONGO_URL still has the < > placeholder. Replace <password> with your "
            "real password, without the brackets."
        )
    client = AsyncMongoClient(MONGO_URL, serverSelectionTimeoutMS=8000)
    try:
        await client.admin.command("ping")
    except Exception as e:
        await client.close()
        raise RuntimeError(
            "Cannot reach MongoDB. Check the password in MONGO_URL and that your IP "
            "is allowed in Atlas under Network Access. (%s)" % e
        )
    db = client[DB_NAME]
    await db.users.create_index("username_lower", unique=True)
    await db.sessions.create_index("token_hash", unique=True)
    await db.sessions.create_index("expires_at", expireAfterSeconds=0)  # auto-delete expired sessions
    await db.games.create_index("name_lower", unique=True)
    await db.games.create_index("key", unique=True)
    await db.user_games.create_index([("user_id", 1), ("game_id", 1)], unique=True)
    await db.friendships.create_index("pair", unique=True)
    await db.friendships.create_index("users")
    await db.friend_requests.create_index([("from_id", 1), ("to_id", 1)], unique=True)
    await db.friend_requests.create_index("to_id")
    await db.dms.create_index([("pair", 1), ("ts", -1)])
    await db.dm_reads.create_index([("user_id", 1), ("pair", 1)], unique=True)
    await db.blocks.create_index([("user_id", 1), ("blocked_id", 1)], unique=True)
    await db.reports.create_index([("created_at", -1)])
    await db.reports.create_index("reported_id")
    await db.users.create_index("public", sparse=True)
    await db.admin_log.create_index([("at", -1)])
    if not ADMINS:
        print("Note: ADMIN_USERS is not set in .env, so nobody can open the admin page yet.")
    await seed_games(db)
    app.state.db = db
    print("Connected to MongoDB database '%s'" % DB_NAME)
    yield
    await client.close()


app = FastAPI(title="Convene", lifespan=lifespan)
@app.middleware("http")
async def security_headers(request: Request, call_next):
    resp = await call_next(request)
    resp.headers["X-Content-Type-Options"] = "nosniff"
    resp.headers["X-Frame-Options"] = "DENY"
    resp.headers["Referrer-Policy"] = "same-origin"
    return resp


app.add_middleware(
    CORSMiddleware,
    allow_origins=ORIGINS,
    allow_methods=["*"],
    allow_headers=["*"],
)


# ---------- helpers ----------

def clean_username(raw: str) -> str:
    """Spaces become _, only letters/numbers/_/- kept, repeated _ collapsed."""
    s = re.sub(r"\s+", "_", raw.strip())
    s = re.sub(r"[^A-Za-z0-9_-]", "", s)
    s = re.sub(r"_{2,}", "_", s)
    return s.strip("_-")


def clean_text(t: str) -> str:
    return re.sub(r"\s+", " ", t).strip()[:MAX_MESSAGE_LEN]


def check_password(p: str):
    if len(p) < 8:
        raise HTTPException(400, "Password needs at least 8 characters.")
    if len(p.encode()) > 72:
        raise HTTPException(400, "Password is too long (72 bytes max).")


def _hash(p: str) -> str:
    return bcrypt.hashpw(p.encode(), bcrypt.gensalt()).decode()


def _verify(p: str, h: str) -> bool:
    try:
        return bcrypt.checkpw(p.encode()[:72], h.encode())
    except ValueError:
        return False


DUMMY_HASH = _hash("convene-dummy-password")  # so unknown usernames take as long as real ones


def sha(token: str) -> str:
    return hashlib.sha256(token.encode()).hexdigest()


_hits = defaultdict(deque)


def allow(key: str, limit: int, window: float) -> bool:
    """Simple in-memory rate limit: at most `limit` hits per `window` seconds for `key`."""
    t = time.monotonic()
    q = _hits[key]
    while q and t - q[0] > window:
        q.popleft()
    if len(q) >= limit:
        return False
    q.append(t)
    return True


def rate_limit(request: Request, limit: int = 10, window: int = 60):
    """Per-IP limit on login/register. (Behind a proxy you would use the real client IP.)"""
    ip = request.client.host if request.client else "unknown"
    if ON_RENDER:
        # Render's proxy appends the real client address to X-Forwarded-For, so the LAST entry is
        # the trustworthy one (earlier entries can be forged by the client).
        xff = request.headers.get("x-forwarded-for", "")
        if xff:
            ip = xff.split(",")[-1].strip() or ip
    if not allow("ip:" + ip, limit, window):
        raise HTTPException(429, "Too many attempts. Wait a minute and try again.")


def active_ban(u):
    """The account's ban if it is still in force, else None. Timed bans lapse by themselves."""
    b = u.get("ban")
    if not b:
        return None
    until = b.get("until")
    if until is not None:
        if until.tzinfo is None:
            until = until.replace(tzinfo=timezone.utc)
        if until <= now():
            return None
    return b


def ban_message(b) -> str:
    msg = "This account is banned"
    if b.get("until") is not None:
        msg += " until " + iso(b["until"])[:16].replace("T", " ") + " UTC"
    msg += "."
    if b.get("reason"):
        msg += " Reason: " + b["reason"]
    return msg


def ban_out(u):
    b = active_ban(u)
    if not b:
        return None
    return {
        "until": iso(b["until"]) if b.get("until") is not None else None,
        "permanent": b.get("until") is None,
        "reason": b.get("reason", ""),
        "by": b.get("by", ""),
        "at": iso(b["at"]) if b.get("at") else None,
    }


async def new_session(db, user_id) -> str:
    token = secrets.token_urlsafe(32)
    await db.sessions.insert_one({
        "token_hash": sha(token),
        "user_id": user_id,
        "created_at": now(),
        "expires_at": now() + timedelta(days=SESSION_DAYS),
    })
    return token


async def user_from_token(db, token: str):
    if not token:
        return None
    sess = await db.sessions.find_one({"token_hash": sha(token), "expires_at": {"$gt": now()}})
    if not sess:
        return None
    user = await db.users.find_one({"_id": sess["user_id"]})
    if user and active_ban(user):
        return None
    return user


async def require_user(request: Request, authorization: str):
    if not authorization.lower().startswith("bearer "):
        raise HTTPException(401, "Not signed in.")
    user = await user_from_token(request.app.state.db, authorization[7:].strip())
    if not user:
        raise HTTPException(401, "Session expired. Please sign in again.")
    return user


def to_oid(value):
    try:
        return ObjectId(value)
    except (InvalidId, TypeError):
        return None


def game_out(g) -> dict:
    return {"id": str(g["_id"]), "name": g["name"]}


# ---------- friends helpers ----------

async def friend_ids(db, me):
    ids = []
    async for d in db.friendships.find({"users": me}):
        ids.append(next(u for u in d["users"] if u != me))
    return ids


async def friend_user(db, me, username: str):
    other = await db.users.find_one({"username_lower": username.strip().lower()})
    if not other or not await db.friendships.find_one({"pair": pair_key(me, other["_id"])}):
        raise HTTPException(404, "Not your friend.")
    return other


async def make_friends(db, a, b):
    users = sorted([a, b], key=str)
    try:
        await db.friendships.insert_one({"users": users, "pair": pair_key(a, b), "created_at": now()})
    except DuplicateKeyError:
        pass


async def announce_friends(db, a, b, in_session=False):
    ua = await db.users.find_one({"_id": a})
    ub = await db.users.find_one({"_id": b})
    if ua and ub:
        await hub.notify(str(a), {"type": "friend_added", "user": ub["username"], "inSession": in_session})
        await hub.notify(str(b), {"type": "friend_added", "user": ua["username"], "inSession": in_session})


async def friend_request(db, a: str, b: str, game_name: str):
    """Returns ('already'|'friends'|'sent'|'offered', request_id_or_None)."""
    A, B = ObjectId(a), ObjectId(b)
    if await db.friendships.find_one({"pair": pair_key(A, B)}):
        return "already", None
    theirs = await db.friend_requests.find_one({"from_id": B, "to_id": A, "status": "pending"})
    if theirs:  # they already asked me, so asking back makes us friends
        await db.friend_requests.update_one({"_id": theirs["_id"]}, {"$set": {"status": "accepted"}})
        await make_friends(db, A, B)
        return "friends", None
    if await db.friend_requests.find_one({"from_id": A, "to_id": B}):
        return "sent", None  # pending or declined: stay quiet either way
    try:
        res = await db.friend_requests.insert_one({
            "from_id": A, "to_id": B, "game": game_name, "status": "pending", "created_at": now(),
        })
    except DuplicateKeyError:
        return "sent", None
    return "offered", str(res.inserted_id)


async def tell_friends_presence(db, uid: str, name: str, online: bool):
    for fid in await friend_ids(db, ObjectId(uid)):
        await hub.notify(str(fid), {"type": "friend_online", "user": name, "online": online})


# ---------- accounts ----------

class Creds(BaseModel):
    username: str = Field(max_length=100)
    password: str = Field(max_length=200)
    accept_terms: bool = False  # only checked when registering


@app.get("/health")
async def health():
    return {"app": "Convene", "status": "ok"}


# The pages are served by this same server (same origin, so no CORS needed). Only these exact
# files are ever served: never mount the whole folder, it holds server.py and .env.
BASE = Path(__file__).resolve().parent
PAGES = {"/": "index.html", "/index.html": "index.html", "/main.html": "main.html", "/admin.html": "admin.html",
         "/terms.html": "terms.html", "/terms": "terms.html"}


def _page(name: str):
    def handler():
        f = BASE / name
        if not f.is_file():
            raise HTTPException(404, "Page not found")
        return FileResponse(f, media_type="text/html", headers={"Cache-Control": "no-cache"})
    return handler


for _path, _name in PAGES.items():
    app.add_api_route(_path, _page(_name), methods=["GET"], include_in_schema=False)


FAVICON = (
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64">'
    '<defs><linearGradient id="g" x1="0" y1="0" x2="1" y2="1"><stop offset="0" stop-color="#0a1a4a"/>'
    '<stop offset="1" stop-color="#1d5bd6"/></linearGradient></defs>'
    '<rect width="64" height="64" rx="14" fill="url(#g)"/>'
    '<circle cx="24" cy="32" r="14" fill="#4cc3ff" fill-opacity=".92"/>'
    '<circle cx="40" cy="32" r="14" fill="#2f7bff" fill-opacity=".85"/></svg>'
)


@app.get("/favicon.svg", include_in_schema=False)
@app.get("/favicon.ico", include_in_schema=False)
async def favicon():
    return Response(FAVICON, media_type="image/svg+xml", headers={"Cache-Control": "public, max-age=86400"})


@app.post("/register", status_code=201)
async def register(body: Creds, request: Request):
    rate_limit(request)
    if not body.accept_terms:
        raise HTTPException(400, "Please agree to the Terms of Service and Privacy Policy to create an account.")
    name = clean_username(body.username)
    if len(name) < 3 or len(name) > 20:
        raise HTTPException(400, "Username must be 3 to 20 characters (letters, numbers, _ and -).")
    check_password(body.password)
    pw_hash = await run_in_threadpool(_hash, body.password)
    try:
        await request.app.state.db.users.insert_one({
            "username": name,
            "username_lower": name.lower(),
            "password_hash": pw_hash,
            "created_at": now(),
            "last_seen": now(),
            "terms": {"v": TERMS_VERSION, "at": now()},
        })
    except DuplicateKeyError:
        raise HTTPException(409, "That username is taken.")
    return {"username": name}


@app.post("/login")
async def login(body: Creds, request: Request):
    rate_limit(request)
    db = request.app.state.db
    name = clean_username(body.username)
    user = await db.users.find_one({"username_lower": name.lower()}) if name else None
    ok = await run_in_threadpool(_verify, body.password, user["password_hash"] if user else DUMMY_HASH)
    if not user or not ok:
        raise HTTPException(401, "Wrong username or password.")
    ban = active_ban(user)  # only told after the password was right, so names cannot be probed
    if ban:
        raise HTTPException(403, ban_message(ban))
    token = await new_session(db, user["_id"])
    await db.users.update_one({"_id": user["_id"]}, {"$set": {"last_seen": now()}})
    return {"token": token, "username": user["username"]}


def profile_out(u) -> dict:
    return {
        "username": u["username"],
        "created_at": iso(u["created_at"]),
        "bio": u.get("bio", ""),
        "banner": u.get("banner", 0),
        "color": u.get("color"),
    }


@app.get("/me")
async def me(request: Request, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    out = profile_out(user)
    out["admin"] = user["username_lower"] in ADMINS
    out["public"] = bool(user.get("public"))
    out["terms_ok"] = (user.get("terms") or {}).get("v") == TERMS_VERSION
    return out


@app.post("/me/terms")
async def accept_terms(request: Request, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    await request.app.state.db.users.update_one(
        {"_id": user["_id"]}, {"$set": {"terms": {"v": TERMS_VERSION, "at": now()}}})
    return {"ok": True}


class ProfileIn(BaseModel):
    bio: str = Field(default="", max_length=600)
    banner: int = 0
    color: int | None = None
    public: bool | None = None  # True = listed in People, anyone can see the profile and message you


@app.put("/me/profile")
async def update_profile(body: ProfileIn, request: Request, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    bio = re.sub(r"\s+", " ", body.bio).strip()
    if len(bio) > MAX_BIO:
        raise HTTPException(400, "About you can be up to %d characters." % MAX_BIO)
    if not 0 <= body.banner < BANNER_COUNT:
        raise HTTPException(400, "Pick a banner from the list.")
    if body.color is not None and not 0 <= body.color < COLOR_COUNT:
        raise HTTPException(400, "Pick a colour from the list.")
    fields = {"bio": bio, "banner": body.banner, "color": body.color}
    if body.public is not None:
        fields["public"] = body.public
    await request.app.state.db.users.update_one({"_id": user["_id"]}, {"$set": fields})
    user.update(fields)
    out = profile_out(user)
    out["public"] = bool(user.get("public"))
    return out


class PwIn(BaseModel):
    old_password: str = Field(max_length=200)
    new_password: str = Field(max_length=200)


@app.post("/me/password")
async def change_password(body: PwIn, request: Request, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    if not allow("pw:%s" % user["_id"], 5, 600):
        raise HTTPException(429, "Too many attempts. Try again in a few minutes.")
    if not await run_in_threadpool(_verify, body.old_password, user["password_hash"]):
        raise HTTPException(400, "Your current password is wrong.")
    check_password(body.new_password)
    new_hash = await run_in_threadpool(_hash, body.new_password)
    db = request.app.state.db
    await db.users.update_one({"_id": user["_id"]}, {"$set": {"password_hash": new_hash}})
    # sign out every other device, keep this one
    await db.sessions.delete_many({"user_id": user["_id"],
                                   "token_hash": {"$ne": sha(authorization[7:].strip())}})
    return {"ok": True}


@app.post("/logout")
async def logout(request: Request, authorization: str = Header(default="")):
    await require_user(request, authorization)
    await request.app.state.db.sessions.delete_one({"token_hash": sha(authorization[7:].strip())})
    return {"ok": True}


@app.get("/stats")
async def stats(request: Request, authorization: str = Header(default="")):
    await require_user(request, authorization)
    return {"online": len(hub.conns), "waiting": hub.waiting()}


# ---------- games ----------

class GameIn(BaseModel):
    name: str = Field(max_length=80)
    force: bool = False


@app.get("/games")
async def list_games(request: Request, q: str = "", authorization: str = Header(default="")):
    await require_user(request, authorization)
    db = request.app.state.db
    q = q.strip()[:40].lower()
    flt = {"name_lower": {"$regex": re.escape(q)}} if q else {}
    cur = db.games.find(flt).sort([("rank", 1), ("name_lower", 1)]).limit(30)
    return [game_out(g) async for g in cur]


@app.post("/games")
async def add_game(body: GameIn, request: Request, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    if not allow("addgame:%s" % user["_id"], 10, 3600):
        raise HTTPException(429, "You are adding games too fast. Try again later.")
    db = request.app.state.db
    name = clean_game_name(body.name)
    key = game_key(name)
    if len(name) < 2 or len(name) > 40 or len(key) < 2:
        raise HTTPException(400, "Game name must be 2 to 40 characters.")

    existing = await db.games.find_one({"key": key})
    if existing:
        return {"game": game_out(existing), "existed": True}

    if not body.force:  # catch typos like "Fortnight" for "Fortnite"
        by_key = {g["key"]: g async for g in db.games.find({}, {"name": 1, "key": 1})}
        close = difflib.get_close_matches(key, list(by_key), n=1, cutoff=0.8)
        if close:
            g = by_key[close[0]]
            return JSONResponse(status_code=409, content={
                "detail": "Did you mean %s?" % g["name"],
                "suggestion": game_out(g),
            })

    doc = {
        "name": name, "name_lower": name.lower(), "key": key, "rank": 9999,
        "approved": False, "created_by": user["_id"], "created_at": now(),
    }
    try:
        res = await db.games.insert_one(doc)
    except DuplicateKeyError:
        existing = await db.games.find_one({"key": key})
        return {"game": game_out(existing), "existed": True}
    doc["_id"] = res.inserted_id
    return {"game": game_out(doc), "existed": False}


@app.get("/me/games")
async def my_games(request: Request, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    db = request.app.state.db
    ids = [r["game_id"] async for r in db.user_games.find({"user_id": user["_id"]})]
    cur = db.games.find({"_id": {"$in": ids}}).sort("name_lower", 1)
    return [game_out(g) async for g in cur]


@app.post("/me/games/{game_id}")
async def add_my_game(game_id: str, request: Request, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    db = request.app.state.db
    gid = to_oid(game_id)
    game = await db.games.find_one({"_id": gid}) if gid else None
    if not game:
        raise HTTPException(404, "Game not found.")
    if await db.user_games.count_documents({"user_id": user["_id"]}) >= MAX_GAMES_PER_USER:
        raise HTTPException(400, "You can add up to %d games." % MAX_GAMES_PER_USER)
    try:
        await db.user_games.insert_one({"user_id": user["_id"], "game_id": gid, "added_at": now()})
    except DuplicateKeyError:
        pass
    return game_out(game)


@app.delete("/me/games/{game_id}")
async def remove_my_game(game_id: str, request: Request, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    gid = to_oid(game_id)
    if gid:
        await request.app.state.db.user_games.delete_one({"user_id": user["_id"], "game_id": gid})
    return {"ok": True}


# ---------- friends ----------

@app.get("/friends")
async def list_friends(request: Request, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    db = request.app.state.db
    me_id = user["_id"]
    ids = await friend_ids(db, me_id)
    out = []
    if ids:
        names = {u["_id"]: u async for u in db.users.find({"_id": {"$in": ids}}, {"username": 1, "color": 1})}
        reads = {r["pair"]: r["last_read"] async for r in db.dm_reads.find({"user_id": me_id})}
        for fid in ids:
            if fid not in names:
                continue
            pair = pair_key(me_id, fid)
            flt = {"pair": pair, "from_id": {"$ne": me_id}}
            if reads.get(pair):
                flt["ts"] = {"$gt": reads[pair]}
            out.append({
                "username": names[fid]["username"],
                "color": names[fid].get("color"),
                "online": hub.is_online(str(fid)),
                "unread": await db.dms.count_documents(flt),
            })
    out.sort(key=lambda f: (not f["online"], f["username"].lower()))
    return out


@app.get("/friends/requests")
async def list_friend_requests(request: Request, authorization: str = Header(default="")):
    """Incoming requests. The sender stays anonymous until you accept."""
    user = await require_user(request, authorization)
    cur = request.app.state.db.friend_requests.find(
        {"to_id": user["_id"], "status": "pending"}).sort("created_at", -1).limit(50)
    return [{"id": str(r["_id"]), "game": r.get("game", ""), "message": r.get("message", ""),
             "created_at": iso(r["created_at"])} async for r in cur]


@app.post("/friends/requests/{request_id}/accept")
async def accept_friend_request(request_id: str, request: Request, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    db = request.app.state.db
    rid = to_oid(request_id)
    r = await db.friend_requests.find_one({"_id": rid, "to_id": user["_id"], "status": "pending"}) if rid else None
    if not r:
        raise HTTPException(404, "Request not found.")
    await db.friend_requests.update_one({"_id": rid}, {"$set": {"status": "accepted"}})
    await make_friends(db, r["from_id"], user["_id"])
    other = await db.users.find_one({"_id": r["from_id"]})
    if r.get("message") and other:  # a message sent from a public profile becomes the first chat message
        await db.dms.insert_one({"pair": pair_key(r["from_id"], user["_id"]), "from_id": r["from_id"],
                                 "from_name": other["username"], "text": r["message"], "ts": r["created_at"]})
    await announce_friends(db, r["from_id"], user["_id"])
    return {"friend": other["username"] if other else ""}


@app.post("/friends/requests/{request_id}/block")
async def block_friend_request(request_id: str, request: Request, authorization: str = Header(default="")):
    """Decline, block the sender, and send the message to the moderators."""
    user = await require_user(request, authorization)
    db = request.app.state.db
    rid = to_oid(request_id)
    r = await db.friend_requests.find_one({"_id": rid, "to_id": user["_id"], "status": "pending"}) if rid else None
    if not r:
        raise HTTPException(404, "Request not found.")
    await db.friend_requests.update_one({"_id": rid}, {"$set": {"status": "declined"}})
    await db.blocks.update_one({"user_id": user["_id"], "blocked_id": r["from_id"]},
                               {"$setOnInsert": {"created_at": now()}}, upsert=True)
    sender = await db.users.find_one({"_id": r["from_id"]})
    await db.reports.insert_one({
        "reporter_id": user["_id"], "reporter_name": user["username"], "status": "open",
        "reported_id": r["from_id"], "reported_name": sender["username"] if sender else "",
        "game": "Public profile message", "reason": "Blocked a message request", "created_at": now(),
        "transcript": [{"from": "reported", "text": r.get("message", "") or "(friend request, no message)", "ts": r["created_at"]}],
    })
    return {"ok": True}


@app.post("/friends/requests/{request_id}/decline")
async def decline_friend_request(request_id: str, request: Request, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    rid = to_oid(request_id)
    if rid:
        await request.app.state.db.friend_requests.update_one(
            {"_id": rid, "to_id": user["_id"], "status": "pending"}, {"$set": {"status": "declined"}})
    return {"ok": True}


@app.get("/friends/{username}/messages")
async def friend_messages(username: str, request: Request, limit: int = 50, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    db = request.app.state.db
    other = await friend_user(db, user["_id"], username)
    pair = pair_key(user["_id"], other["_id"])
    cur = db.dms.find({"pair": pair}).sort("ts", -1).limit(max(1, min(limit, 100)))
    docs = [d async for d in cur]
    docs.reverse()
    await db.dm_reads.update_one({"user_id": user["_id"], "pair": pair},
                                 {"$set": {"last_read": now()}}, upsert=True)
    return [{"id": str(d["_id"]), "from": d["from_name"], "text": d["text"], "ts": iso(d["ts"])} for d in docs]


@app.post("/friends/{username}/read")
async def friend_mark_read(username: str, request: Request, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    db = request.app.state.db
    other = await friend_user(db, user["_id"], username)
    await db.dm_reads.update_one({"user_id": user["_id"], "pair": pair_key(user["_id"], other["_id"])},
                                 {"$set": {"last_read": now()}}, upsert=True)
    return {"ok": True}


@app.get("/friends/{username}/profile")
async def friend_profile(username: str, request: Request, authorization: str = Header(default="")):
    """Profiles are only visible to friends. People met on Random never see them."""
    user = await require_user(request, authorization)
    db = request.app.state.db
    other = await friend_user(db, user["_id"], username)
    ids = [r["game_id"] async for r in db.user_games.find({"user_id": other["_id"]})]
    games = [g["name"] async for g in db.games.find({"_id": {"$in": ids}}).sort("name_lower", 1)]
    out = profile_out(other)
    out["games"] = games
    out["online"] = hub.is_online(str(other["_id"]))
    return out


@app.delete("/friends/{username}")
async def unfriend(username: str, request: Request, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    db = request.app.state.db
    other = await friend_user(db, user["_id"], username)
    await db.friendships.delete_one({"pair": pair_key(user["_id"], other["_id"])})
    await db.friend_requests.delete_many({"$or": [
        {"from_id": user["_id"], "to_id": other["_id"]},
        {"from_id": other["_id"], "to_id": user["_id"]},
    ]})
    await hub.notify(str(other["_id"]), {"type": "friends_changed"})
    return {"ok": True}


# ---------- people: opt-in public profiles anyone can open and message ----------

MAX_PM = 300


async def public_user(db, me_id, username: str):
    """A public, not-banned, not-blocked user other than me, or a 404 that never says which."""
    other = await db.users.find_one({"username_lower": username.strip().lower()})
    if (not other or not other.get("public") or other["_id"] == me_id or active_ban(other)
            or await is_blocked(db, str(me_id), str(other["_id"]))):
        raise HTTPException(404, "That person is not available.")
    return other


async def games_of(db, uid) -> list:
    ids = [r["game_id"] async for r in db.user_games.find({"user_id": uid})]
    return [g["name"] async for g in db.games.find({"_id": {"$in": ids}}).sort("name_lower", 1)]


@app.get("/people")
async def list_people(request: Request, q: str = "", authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    db = request.app.state.db
    flt = {"public": True, "_id": {"$ne": user["_id"]}}
    q = q.strip().lower()[:30]
    if q:
        flt["username_lower"] = {"$regex": re.escape(q)}
    blocked = set()
    async for b in db.blocks.find({"$or": [{"user_id": user["_id"]}, {"blocked_id": user["_id"]}]}):
        blocked.add(b["blocked_id"] if b["user_id"] == user["_id"] else b["user_id"])
    out = []
    async for u in db.users.find(flt).sort("last_seen", -1).limit(80):
        if u["_id"] in blocked or active_ban(u):
            continue
        out.append({
            "username": u["username"], "color": u.get("color"), "banner": u.get("banner", 0),
            "bio": u.get("bio", ""), "online": hub.is_online(str(u["_id"])),
            "games": (await games_of(db, u["_id"]))[:4],
        })
        if len(out) >= 40:
            break
    out.sort(key=lambda p: not p["online"])
    return out


@app.get("/people/{username}")
async def person_profile(username: str, request: Request, authorization: str = Header(default="")):
    user = await require_user(request, authorization)
    db = request.app.state.db
    other = await public_user(db, user["_id"], username)
    out = profile_out(other)
    out["games"] = await games_of(db, other["_id"])
    out["online"] = hub.is_online(str(other["_id"]))
    out["friends"] = bool(await db.friendships.find_one({"pair": pair_key(user["_id"], other["_id"])}))
    return out


class PmIn(BaseModel):
    text: str = Field(max_length=1000)


@app.post("/people/{username}/message")
async def message_person(username: str, body: PmIn, request: Request, authorization: str = Header(default="")):
    """First contact with a public profile arrives as a message request the person can accept, decline or block."""
    user = await require_user(request, authorization)
    db = request.app.state.db
    text = clean_text(body.text)
    if not text:
        raise HTTPException(400, "Write a message first.")
    if len(text) > MAX_PM:
        raise HTTPException(400, "Messages to new people can be up to %d characters." % MAX_PM)
    if not allow("pm:%s" % user["_id"], 5, 3600):
        raise HTTPException(429, "You have messaged a lot of people. Try again later.")
    other = await public_user(db, user["_id"], username)
    result, rid = await friend_request(db, str(user["_id"]), str(other["_id"]), "")
    if result == "already":
        raise HTTPException(400, "You are already friends. Open the Friends tab to chat.")
    if result == "sent":
        raise HTTPException(400, "You already sent this person a message.")
    if result == "friends":  # they had already asked to be friends with me
        await db.dms.insert_one({"pair": pair_key(user["_id"], other["_id"]), "from_id": user["_id"],
                                 "from_name": user["username"], "text": text, "ts": now()})
        await announce_friends(db, user["_id"], other["_id"])
        return {"status": "friends"}
    await db.friend_requests.update_one({"_id": to_oid(rid)}, {"$set": {"message": text}})
    await hub.notify(str(other["_id"]), {"type": "message_request"})
    return {"status": "sent"}


# ---------- admin: review reports, ban and unban accounts ----------

OPEN_REPORT = {"$or": [{"status": {"$exists": False}}, {"status": "open"}]}  # older reports have no status


async def require_admin(request: Request, authorization: str):
    user = await require_user(request, authorization)
    if user["username_lower"] not in ADMINS:
        raise HTTPException(403, "This account is not an admin.")
    return user


async def log_admin(db, admin, action: str, target: str = "", detail: str = ""):
    await db.admin_log.insert_one({
        "admin": admin["username"], "action": action, "target": target,
        "detail": detail[:300], "at": now(),
    })


@app.get("/admin/stats")
async def admin_stats(request: Request, authorization: str = Header(default="")):
    await require_admin(request, authorization)
    db = request.app.state.db
    banned = 0
    async for u in db.users.find({"ban": {"$exists": True}}):
        if active_ban(u):
            banned += 1
    return {
        "open_reports": await db.reports.count_documents(OPEN_REPORT),
        "reports_total": await db.reports.count_documents({}),
        "users": await db.users.count_documents({}),
        "banned": banned,
        "online": len(hub.conns),
        "in_chat": len(hub.sessions) // 2,
        "waiting": sum(len(q) for q in hub.queues.values()),
    }


@app.get("/admin/reports")
async def admin_reports(request: Request, status: str = "open", limit: int = 50,
                        authorization: str = Header(default="")):
    await require_admin(request, authorization)
    db = request.app.state.db
    if status == "open":
        flt = OPEN_REPORT
    elif status in ("actioned", "dismissed"):
        flt = {"status": status}
    else:
        flt = {}
    cur = db.reports.find(flt).sort("created_at", -1).limit(max(1, min(limit, 100)))
    docs = [d async for d in cur]
    ids = list({d["reporter_id"] for d in docs} | {d["reported_id"] for d in docs})
    users = {u["_id"]: u async for u in db.users.find({"_id": {"$in": ids}})}
    against, filed = {}, {}
    for d in docs:
        if d["reported_id"] not in against:
            against[d["reported_id"]] = await db.reports.count_documents({"reported_id": d["reported_id"]})
        if d["reporter_id"] not in filed:
            filed[d["reporter_id"]] = await db.reports.count_documents({"reporter_id": d["reporter_id"]})
    out = []
    for d in docs:
        reporter = users.get(d["reporter_id"])
        target = users.get(d["reported_id"])
        out.append({
            "id": str(d["_id"]),
            "created_at": iso(d["created_at"]),
            "status": d.get("status", "open"),
            "reporter": reporter["username"] if reporter else d.get("reporter_name", "(deleted)"),
            "reported": target["username"] if target else d.get("reported_name", "(deleted)"),
            "game": d.get("game", ""),
            "reason": d.get("reason", ""),
            "against": against[d["reported_id"]],
            "filed": filed[d["reporter_id"]],
            "ban": ban_out(target) if target else None,
            "handled_by": d.get("handled_by", ""),
            "handled_at": iso(d["handled_at"]) if d.get("handled_at") else None,
            "note": d.get("note", ""),
            "transcript": [
                {"from": m.get("from", ""), "text": m.get("text", ""),
                 "ts": iso(m["ts"]) if m.get("ts") else None}
                for m in d.get("transcript", [])
            ],
        })
    return out


class NoteIn(BaseModel):
    note: str = Field(default="", max_length=300)


@app.post("/admin/reports/{report_id}/dismiss")
async def admin_dismiss(report_id: str, body: NoteIn, request: Request, authorization: str = Header(default="")):
    admin = await require_admin(request, authorization)
    db = request.app.state.db
    rid = to_oid(report_id)
    r = await db.reports.find_one({"_id": rid}) if rid else None
    if not r:
        raise HTTPException(404, "Report not found.")
    note = body.note.strip()
    await db.reports.update_one({"_id": rid}, {"$set": {
        "status": "dismissed", "handled_by": admin["username"], "handled_at": now(), "note": note}})
    await log_admin(db, admin, "dismissed a report", r.get("reported_name", ""), note)
    return {"ok": True}


class BanIn(BaseModel):
    duration: str
    reason: str = Field(default="", max_length=200)


@app.post("/admin/users/{username}/ban")
async def admin_ban(username: str, body: BanIn, request: Request, authorization: str = Header(default="")):
    admin = await require_admin(request, authorization)
    db = request.app.state.db
    target = await db.users.find_one({"username_lower": username.strip().lower()})
    if not target:
        raise HTTPException(404, "User not found.")
    if target["username_lower"] in ADMINS:
        raise HTTPException(400, "You cannot ban an admin.")
    if body.duration not in BAN_DAYS:
        raise HTTPException(400, "Pick how long the ban lasts.")
    days = BAN_DAYS[body.duration]
    reason = re.sub(r"\s+", " ", body.reason).strip() or "Breaking the community rules"
    ban = {
        "until": None if days is None else now() + timedelta(days=days),
        "reason": reason, "at": now(), "by": admin["username"],
    }
    await db.users.update_one({"_id": target["_id"]}, {"$set": {"ban": ban}})
    await db.sessions.delete_many({"user_id": target["_id"]})  # signs them out everywhere
    await hub.kick(str(target["_id"]))                         # and closes any chat they are in
    flt = dict(OPEN_REPORT)
    flt["reported_id"] = target["_id"]
    await db.reports.update_many(flt, {"$set": {
        "status": "actioned", "handled_by": admin["username"], "handled_at": now(), "note": "Banned: " + reason}})
    length = "permanent" if days is None else "%d day(s)" % days
    await log_admin(db, admin, "banned", target["username"], "%s. %s" % (length, reason))
    return {"ok": True, "ban": ban_out({"ban": ban})}


@app.post("/admin/users/{username}/unban")
async def admin_unban(username: str, request: Request, authorization: str = Header(default="")):
    admin = await require_admin(request, authorization)
    db = request.app.state.db
    target = await db.users.find_one({"username_lower": username.strip().lower()})
    if not target:
        raise HTTPException(404, "User not found.")
    await db.users.update_one({"_id": target["_id"]}, {"$unset": {"ban": ""}})
    await log_admin(db, admin, "unbanned", target["username"])
    return {"ok": True}


@app.get("/admin/users")
async def admin_users(request: Request, q: str = "", banned: bool = False, authorization: str = Header(default="")):
    await require_admin(request, authorization)
    db = request.app.state.db
    flt = {}
    q = q.strip().lower()[:30]
    if q:
        flt["username_lower"] = {"$regex": re.escape(q)}
    if banned:
        flt["ban"] = {"$exists": True}
    docs = [u async for u in db.users.find(flt).sort("created_at", -1).limit(60)]
    out = []
    for u in docs:
        b = ban_out(u)
        if banned and not b:
            continue
        out.append({
            "username": u["username"],
            "created_at": iso(u["created_at"]),
            "last_seen": iso(u["last_seen"]) if u.get("last_seen") else None,
            "online": hub.is_online(str(u["_id"])),
            "admin": u["username_lower"] in ADMINS,
            "ban": b,
            "against": await db.reports.count_documents({"reported_id": u["_id"]}),
            "filed": await db.reports.count_documents({"reporter_id": u["_id"]}),
        })
    return out


@app.get("/admin/log")
async def admin_log_list(request: Request, limit: int = 100, authorization: str = Header(default="")):
    await require_admin(request, authorization)
    cur = request.app.state.db.admin_log.find({}).sort("at", -1).limit(max(1, min(limit, 200)))
    return [{"admin": d["admin"], "action": d["action"], "target": d.get("target", ""),
             "detail": d.get("detail", ""), "at": iso(d["at"])} async for d in cur]


# ---------- live connection: random chat, friend requests and friend messages ----------

async def ws_error(ws, detail):
    await hub.send(ws, {"type": "error", "detail": detail})


async def on_search(db, ws, user, msg, avoid=None, game=None):
    uid = str(user["_id"])
    if not allow("search:" + uid, 30, 60):
        return await ws_error(ws, "Slow down a little.")
    if game is None:
        gid = to_oid(msg.get("game")) if isinstance(msg.get("game"), str) else None
        if gid is None or not await db.user_games.find_one({"user_id": user["_id"], "game_id": gid}):
            return await ws_error(ws, "Add this game to your list first.")
        game = await db.games.find_one({"_id": gid})
        if not game:
            return await ws_error(ws, "Game not found.")
    await hub.search(db, ws, uid, user["username"], game, avoid)


async def on_next(db, ws, user):
    sess = hub.sessions.get(ws)
    if not sess:
        return await ws_error(ws, "You are not in a chat.")
    partner_uid = sess.other(ws).uid
    game = await db.games.find_one({"_id": ObjectId(sess.game_id)})
    await hub.end_session(ws)
    if game:
        await on_search(db, ws, user, {}, avoid=partner_uid, game=game)


async def on_random_message(ws, user, msg):
    sess = hub.sessions.get(ws)
    if not sess:
        return await ws_error(ws, "You are not in a chat.")
    text = clean_text(msg.get("text")) if isinstance(msg.get("text"), str) else ""
    if not text:
        return
    uid = str(user["_id"])
    if not allow("chat:" + uid, 6, 5):
        return await ws_error(ws, "You are sending messages too fast.")
    ts = now()
    sess.log.append({"uid": uid, "text": text, "ts": ts})
    other = sess.other(ws)
    await hub.send(ws, {"type": "rmsg", "mine": True, "text": text, "ts": iso(ts)})
    await hub.send(other.ws, {"type": "rmsg", "mine": False, "text": text, "ts": iso(ts)})


# ---------- AI bot: keeps someone company while they wait for a real player ----------

_bot_use = {"day": "", "total": 0, "users": defaultdict(int)}


def bot_budget(uid: str) -> bool:
    """Count one bot reply against the per-person and site-wide daily caps."""
    day = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    if _bot_use["day"] != day:
        _bot_use.update(day=day, total=0, users=defaultdict(int))
    if _bot_use["total"] >= BOT_GLOBAL_DAILY or _bot_use["users"][uid] >= BOT_USER_DAILY:
        return False
    _bot_use["total"] += 1
    _bot_use["users"][uid] += 1
    return True


def bot_system_prompt(game: str) -> str:
    return (
        "You are Convene Bot, an AI chat companion on Convene, a site where gamers make friends. "
        "The person is waiting for a real player to be matched. You are NOT a human and never pretend "
        "to be one; if asked, say you are an AI. Chat casually about video games (they were looking "
        "for a %s player) and anything friendly. Keep replies to 1-2 short sentences, relaxed gamer "
        "tone, at most one question. Never ask for or share personal details, links, or contact "
        "info. Nothing sexual or romantic. If someone seems upset or in danger, be kind and "
        "suggest talking to someone they trust. Decline anything harmful briefly and change the "
        "subject. Mention a real player will replace you as soon as one joins, but only if it fits."
    ) % json.dumps(game[:60])[1:-1]


def groq_reply(game: str, history) -> str | None:
    payload = {
        "model": GROQ_MODEL,
        "messages": [{"role": "system", "content": bot_system_prompt(game)}] + list(history),
        "max_completion_tokens": 120,
        "temperature": 0.8,
    }
    if GROQ_MODEL.startswith("openai/gpt-oss"):
        # reasoning model: keep thinking short and hidden, and leave room so the answer is not cut off
        payload.update(reasoning_effort="low", include_reasoning=False, max_completion_tokens=500)
    body = json.dumps(payload).encode()
    req = urllib.request.Request(
        "https://api.groq.com/openai/v1/chat/completions", data=body, method="POST",
        headers={"Authorization": "Bearer " + GROQ_KEY, "Content-Type": "application/json",
                 "User-Agent": "Convene/1.0"})
    try:
        with urllib.request.urlopen(req, timeout=15) as r:
            data = json.loads(r.read())
        text = data["choices"][0]["message"]["content"]
        return text.strip()[:400] or None
    except Exception as e:
        print("Groq error:", type(e).__name__, e)
        return None


async def on_bot_start(ws, user):
    if not GROQ_KEY:
        return await ws_error(ws, "The AI bot is not available right now.")
    entry = hub.queued.get(ws)
    if not entry:
        return await ws_error(ws, "Start searching first.")
    hub.bots[ws] = {"hist": deque(maxlen=8), "busy": False, "game": entry["game_name"]}
    await hub.send(ws, {"type": "bot_on"})


async def on_bot_message(ws, user, msg):
    bot = hub.bots.get(ws)
    if not bot:
        return await ws_error(ws, "The bot chat has ended.")
    text = clean_text(msg.get("text")) if isinstance(msg.get("text"), str) else ""
    if not text or bot["busy"]:
        return
    uid = str(user["_id"])
    if not allow("bot:" + uid, 6, 60):
        return await ws_error(ws, "You are sending messages too fast.")
    if not bot_budget(uid):
        return await ws_error(ws, "The bot is resting for today. A real player may join soon!")
    await hub.send(ws, {"type": "bmsg", "mine": True, "text": text, "ts": iso(now())})
    bot["hist"].append({"role": "user", "content": text})
    bot["busy"] = True
    try:
        reply = await run_in_threadpool(groq_reply, bot["game"], list(bot["hist"]))
    finally:
        bot["busy"] = False
    if hub.bots.get(ws) is not bot:
        return  # a real player was found (or they left) while the bot was thinking
    if not reply:
        reply = "Sorry, I lagged for a second. Say that again?"
    else:
        bot["hist"].append({"role": "assistant", "content": reply})
    await hub.send(ws, {"type": "bmsg", "mine": False, "text": reply, "ts": iso(now())})


async def on_report(db, ws, user, msg):
    sess = hub.sessions.get(ws)
    if not sess:
        return await ws_error(ws, "You are not in a chat.")
    uid = str(user["_id"])
    if not allow("report:" + uid, 10, 3600):
        return await ws_error(ws, "Too many reports. Try again later.")
    other = sess.other(ws)
    reason = msg.get("reason") if isinstance(msg.get("reason"), str) else ""
    await db.reports.insert_one({
        "reporter_id": user["_id"], "reporter_name": user["username"], "status": "open",
        "reported_id": ObjectId(other.uid), "reported_name": other.name,
        "game": sess.game_name, "reason": reason[:200], "created_at": now(),
        "transcript": [{"from": "reporter" if m["uid"] == uid else "reported", "text": m["text"], "ts": m["ts"]}
                       for m in sess.log],
    })
    await db.blocks.update_one(
        {"user_id": user["_id"], "blocked_id": ObjectId(other.uid)},
        {"$setOnInsert": {"created_at": now()}}, upsert=True)
    await hub.end_session(ws)
    await hub.send(ws, {"type": "reported"})


async def on_friend_req(db, ws, user):
    sess = hub.sessions.get(ws)
    if not sess:
        return await ws_error(ws, "You are not in a chat.")
    uid = str(user["_id"])
    if not allow("freq:" + uid, 15, 3600):
        return await ws_error(ws, "You have sent a lot of friend requests. Try again later.")
    other = sess.other(ws)
    result, rid = await friend_request(db, uid, other.uid, sess.game_name)
    if result == "friends":
        await announce_friends(db, ObjectId(uid), ObjectId(other.uid), in_session=True)
    elif result == "offered":
        await hub.send(other.ws, {"type": "friend_offer", "id": rid})
        await hub.send(ws, {"type": "friend_sent"})
    elif result == "sent":
        await hub.send(ws, {"type": "friend_sent"})
    else:
        await ws_error(ws, "You are already friends.")


async def on_dm(db, ws, user, msg):
    to = msg.get("to") if isinstance(msg.get("to"), str) else ""
    text = clean_text(msg.get("text")) if isinstance(msg.get("text"), str) else ""
    if not to or not text:
        return
    uid = str(user["_id"])
    if not allow("dm:" + uid, 8, 5):
        return await ws_error(ws, "You are sending messages too fast.")
    try:
        other = await friend_user(db, user["_id"], to)
    except HTTPException:
        return await ws_error(ws, "You can only message friends.")
    ts = now()
    res = await db.dms.insert_one({
        "pair": pair_key(user["_id"], other["_id"]), "from_id": user["_id"],
        "from_name": user["username"], "text": text, "ts": ts,
    })
    payload = {"type": "dm", "id": str(res.inserted_id), "from": user["username"],
               "to": other["username"], "text": text, "ts": iso(ts)}
    await hub.notify(uid, payload)
    await hub.notify(str(other["_id"]), payload)


@app.websocket("/ws")
async def ws_endpoint(ws: WebSocket):
    """First message must be {"token": "..."}; everything after is a JSON command."""
    await ws.accept()
    db = ws.app.state.db
    uid = None
    try:
        try:
            first = await asyncio.wait_for(ws.receive_text(), timeout=10)
            token = json.loads(first).get("token", "")
        except (asyncio.TimeoutError, ValueError, AttributeError):
            await ws.close(code=4401)
            return
        user = await user_from_token(db, token if isinstance(token, str) else "")
        if not user:
            await ws.close(code=4401)
            return
        uid = str(user["_id"])
        if len(hub.conns.get(uid, {})) >= MAX_CONNECTIONS_PER_USER:
            uid = None
            await ws.close(code=4409)
            return
        first_conn = hub.add_conn(uid, ws, user["username"])
        await ws.send_json({"type": "ready", "username": user["username"], "bot": bool(GROQ_KEY)})
        if first_conn:
            await tell_friends_presence(db, uid, user["username"], True)

        while True:
            raw = await ws.receive_text()
            if len(raw) > 2000:
                continue
            try:
                msg = json.loads(raw)
            except ValueError:
                continue
            if not isinstance(msg, dict):
                continue
            kind = msg.get("type")
            try:
                if kind == "search":
                    await on_search(db, ws, user, msg)
                elif kind == "next":
                    await on_next(db, ws, user)
                elif kind == "cancel":
                    await hub.leave_queue(ws)
                elif kind == "leave":
                    await hub.end_session(ws)
                elif kind == "rmsg":
                    await on_random_message(ws, user, msg)
                elif kind == "bot_start":
                    await on_bot_start(ws, user)
                elif kind == "bot_stop":
                    hub.bots.pop(ws, None)
                elif kind == "bmsg":
                    await on_bot_message(ws, user, msg)
                elif kind == "report":
                    await on_report(db, ws, user, msg)
                elif kind == "friend_req":
                    await on_friend_req(db, ws, user)
                elif kind == "dm":
                    await on_dm(db, ws, user, msg)
            except (WebSocketDisconnect, RuntimeError):
                raise
            except Exception:
                traceback.print_exc()
                await ws_error(ws, "Something went wrong. Please try again.")
    except (WebSocketDisconnect, RuntimeError):
        pass
    finally:
        await hub.leave_queue(ws)
        await hub.end_session(ws)
        if uid:
            if hub.remove_conn(uid, ws):
                try:
                    await tell_friends_presence(db, uid, user["username"], False)
                except Exception:
                    pass