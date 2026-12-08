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
from fastapi.responses import JSONResponse
from pydantic import BaseModel, Field
from pymongo import AsyncMongoClient
from pymongo.errors import DuplicateKeyError

load_dotenv()

MONGO_URL = os.getenv("MONGO_URL", "").strip()
DB_NAME = os.getenv("DB_NAME", "convene")
ORIGINS = [o.strip() for o in os.getenv("ALLOWED_ORIGINS", "*").split(",") if o.strip()]
SESSION_DAYS = 30
MAX_GAMES_PER_USER = 30
MAX_MESSAGE_LEN = 500
MAX_CONNECTIONS_PER_USER = 5
AVOID_SECONDS = 15  # after pressing "Next", don't re-match the same person for this long
BANNER_COUNT = 12   # profile banners the page offers (stored as a number)
COLOR_COUNT = 10    # avatar colours the page offers (stored as a number)
MAX_BIO = 160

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
        self.lock = asyncio.Lock()

    def is_online(self, uid: str) -> bool:
        return uid in self.conns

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
    await seed_games(db)
    app.state.db = db
    print("Connected to MongoDB database '%s'" % DB_NAME)
    yield
    await client.close()


app = FastAPI(title="Convene", lifespan=lifespan)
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
    if not allow("ip:" + ip, limit, window):
        raise HTTPException(429, "Too many attempts. Wait a minute and try again.")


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
    return await db.users.find_one({"_id": sess["user_id"]})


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


@app.get("/")
async def root():
    return {"app": "Convene", "status": "ok"}


@app.post("/register", status_code=201)
async def register(body: Creds, request: Request):
    rate_limit(request)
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
    return profile_out(user)


class ProfileIn(BaseModel):
    bio: str = Field(default="", max_length=600)
    banner: int = 0
    color: int | None = None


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
    await request.app.state.db.users.update_one({"_id": user["_id"]}, {"$set": fields})
    user.update(fields)
    return profile_out(user)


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
    return [{"id": str(r["_id"]), "game": r.get("game", ""), "created_at": iso(r["created_at"])} async for r in cur]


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
    await announce_friends(db, r["from_id"], user["_id"])
    other = await db.users.find_one({"_id": r["from_id"]})
    return {"friend": other["username"] if other else ""}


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
        "reporter_id": user["_id"], "reported_id": ObjectId(other.uid), "reported_name": other.name,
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
        await ws.send_json({"type": "ready", "username": user["username"]})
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