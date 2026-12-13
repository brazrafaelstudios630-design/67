import crypto from 'node:crypto';
import http from 'node:http';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import express from 'express';
import { WebSocketServer, WebSocket } from 'ws';
import {
  DEFAULT_APPEARANCE,
  ENEMY_ARCHETYPES,
  ENEMY_SPAWNS,
  FRUITS,
  FRUIT_SHOP_INTERVAL_MS,
  ISLANDS,
  MAX_LEVEL,
  getTerrainHeight,
  type BoatType,
  type FruitFormType,
  type FruitId,
  type FruitShopState,
  type GameMode,
  type NetEnemyState,
  type NetPlayerState,
  type PlayerAppearance,
  type RaceId,
  type RoomInfo,
} from './src/game/worldData.ts';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const PORT = Number(process.env.PORT || 3000);
const VALID_FRUIT_IDS = new Set<string>(FRUITS.map((f) => f.id));

function sanitizeFruitId(raw: unknown): FruitId {
  const s = String(raw || '');
  return VALID_FRUIT_IDS.has(s) ? (s as FruitId) : 'pedra';
}

function sanitizeRoomCode(raw: unknown): string {
  return String(raw || '')
    .trim()
    .toUpperCase()
    .replace(/[^A-Z0-9_-]/g, '')
    .slice(0, 24);
}

// --- Server-Side Admin Authentication (scrypt + timingSafeEqual + Bearer token) ---
interface StoredAdminCredential {
  salt: string;
  hash: string;
}

let claimedAdminCred: StoredAdminCredential | null = null;
const adminSessions = new Map<string, { createdAt: number }>();

function hashPasscode(passcode: string, salt?: string): StoredAdminCredential {
  const useSalt = salt || crypto.randomBytes(16).toString('hex');
  const derived = crypto.scryptSync(passcode, useSalt, 64).toString('hex');
  return { salt: useSalt, hash: derived };
}

function verifyPasscodeAgainst(passcode: string, cred: StoredAdminCredential): boolean {
  const candidate = crypto.scryptSync(passcode, cred.salt, 64);
  const expected = Buffer.from(cred.hash, 'hex');
  if (candidate.length !== expected.length) return false;
  return crypto.timingSafeEqual(candidate, expected);
}

function getEnvAdminPasscode(): string {
  return (process.env.ADMIN_PASSCODE || '').trim();
}

function isAdminPasscodeValid(passcode: string): boolean {
  const envPass = getEnvAdminPasscode();
  if (envPass.length > 0) {
    const a = Buffer.from(passcode);
    const b = Buffer.from(envPass);
    if (a.length !== b.length) return false;
    return crypto.timingSafeEqual(a, b);
  }
  if (!claimedAdminCred) return false;
  return verifyPasscodeAgainst(passcode, claimedAdminCred);
}

function isValidAdminToken(token: string | undefined | null): boolean {
  if (!token) return false;
  return adminSessions.has(token);
}

function extractBearerToken(authHeader: string | undefined): string | null {
  if (!authHeader || !authHeader.startsWith('Bearer ')) return null;
  return authHeader.slice(7).trim() || null;
}

// --- Room & Enemy State ---
interface ServerEnemy extends NetEnemyState {
  spawnX: number;
  spawnZ: number;
  respawnAt: number;
  paralyzedUntil: number;
  frozenUntil: number;
  levitateUntil: number;
  bleedTicks: number;
  bleedDamage: number;
  bleedOwnerId: string;
  nextBleedAt: number;
  attackCounter: number;
  damageMap: Map<string, number>;
}

interface RoomState {
  id: string;
  mode: GameMode;
  name: string;
  hostId: string;
  enemies: Map<string, ServerEnemy>;
  createdAt: number;
}

interface ClientSession {
  ws: WebSocket;
  roomId: string;
  player: NetPlayerState;
  spawnProtectUntil: number;
  isAdminVerified: boolean;
  godMode: boolean;
}

const rooms = new Map<string, RoomState>();
const clients = new Map<string, ClientSession>();

function createRoomEnemies(): Map<string, ServerEnemy> {
  const map = new Map<string, ServerEnemy>();
  for (const sp of ENEMY_SPAWNS) {
    const arch = ENEMY_ARCHETYPES[sp.archetypeId];
    if (!arch) continue;
    const y = getTerrainHeight(sp.x, sp.z);
    map.set(sp.id, {
      id: sp.id,
      archetypeId: sp.archetypeId,
      islandId: sp.islandId,
      spawnX: sp.x,
      spawnZ: sp.z,
      x: sp.x,
      y,
      z: sp.z,
      ry: Math.random() * Math.PI * 2,
      hp: arch.maxHp,
      maxHp: arch.maxHp,
      alive: true,
      chasing: false,
      paralyzed: false,
      frozen: false,
      paralyzedUntil: 0,
      frozenUntil: 0,
      levitateUntil: 0,
      bleedTicks: 0,
      bleedDamage: 0,
      bleedOwnerId: '',
      nextBleedAt: 0,
      phase: 1,
      lastAttackAt: 0,
      respawnAt: 0,
      attackCounter: 0,
      damageMap: new Map(),
    });
  }
  return map;
}

function getOrCreateRoom(
  requestedId: string,
  requestedMode: GameMode,
  hostId = '',
): RoomState {
  const cleanId = sanitizeRoomCode(requestedId) || 'GLOBAL';
  if (cleanId === 'GLOBAL' || cleanId === 'PUBLIC') {
    let r = rooms.get('global');
    if (!r) {
      r = {
        id: 'global',
        mode: 'multiplayer',
        name: 'Oceano Aberto (Multiplayer)',
        hostId: '',
        enemies: createRoomEnemies(),
        createdAt: Date.now(),
      };
      rooms.set('global', r);
    }
    return r;
  }

  if (cleanId === 'PVP-ARENA' || cleanId === 'PVP') {
    let r = rooms.get('pvp-arena');
    if (!r) {
      r = {
        id: 'pvp-arena',
        mode: 'pvp',
        name: 'Arena PvP Livre',
        hostId: '',
        enemies: createRoomEnemies(),
        createdAt: Date.now(),
      };
      rooms.set('pvp-arena', r);
    }
    return r;
  }

  const existing = rooms.get(cleanId);
  if (existing) return existing;

  const mode: GameMode = requestedMode === 'pvp' ? 'pvp' : 'coop';
  const created: RoomState = {
    id: cleanId,
    mode,
    name: mode === 'coop' ? `Co-op · ${cleanId}` : `PvP Privado · ${cleanId}`,
    hostId,
    enemies: createRoomEnemies(),
    createdAt: Date.now(),
  };
  rooms.set(cleanId, created);
  return created;
}

// Initialize permanent public rooms
getOrCreateRoom('GLOBAL', 'multiplayer');
getOrCreateRoom('PVP-ARENA', 'pvp');

function generateFruitShopStock(): FruitId[] {
  const commons = FRUITS.filter((f) => f.rarity === 'Comum');
  const rares = FRUITS.filter((f) => f.rarity === 'Rara');
  const legendaries = FRUITS.filter((f) => f.rarity === 'Lendária');
  const mythics = FRUITS.filter((f) => f.rarity === 'Mítica');

  const pick = <T,>(arr: T[]): T => arr[Math.floor(Math.random() * arr.length)];
  const picks = new Set<FruitId>();
  picks.add(pick(commons).id);
  picks.add(pick(commons).id);
  picks.add(pick(rares).id);
  picks.add(pick(rares).id);
  picks.add(pick(legendaries).id);
  if (Math.random() < 0.65) {
    picks.add(pick(mythics).id);
  }
  return Array.from(picks);
}

let fruitShop: FruitShopState = {
  stockIds: generateFruitShopStock(),
  nextRefreshAt: Date.now() + FRUIT_SHOP_INTERVAL_MS,
};

function getRoomSessions(roomId: string): ClientSession[] {
  const list: ClientSession[] = [];
  for (const s of clients.values()) {
    if (s.roomId === roomId) list.push(s);
  }
  return list;
}

function serializeRoomInfo(room: RoomState): RoomInfo {
  return {
    roomId: room.id,
    mode: room.mode,
    name: room.name,
    hostId: room.hostId,
    playerCount: getRoomSessions(room.id).length,
  };
}

function broadcastToRoom(roomId: string, payload: unknown, exceptId?: string) {
  const raw = JSON.stringify(payload);
  for (const [id, session] of clients.entries()) {
    if (session.roomId !== roomId) continue;
    if (exceptId && id === exceptId) continue;
    if (session.ws.readyState === WebSocket.OPEN) {
      session.ws.send(raw);
    }
  }
}

function broadcastAll(payload: unknown) {
  const raw = JSON.stringify(payload);
  for (const session of clients.values()) {
    if (session.ws.readyState === WebSocket.OPEN) {
      session.ws.send(raw);
    }
  }
}

function sendTo(playerId: string, payload: unknown) {
  const session = clients.get(playerId);
  if (session && session.ws.readyState === WebSocket.OPEN) {
    session.ws.send(JSON.stringify(payload));
  }
}

function serializePlayersInRoom(roomId: string): NetPlayerState[] {
  const list: NetPlayerState[] = [];
  for (const c of clients.values()) {
    if (c.roomId === roomId) {
      list.push(c.player);
    }
  }
  return list;
}

function serializeEnemiesFor(
  room: RoomState,
  px: number,
  pz: number,
  now: number,
): NetEnemyState[] {
  const list: NetEnemyState[] = [];
  for (const e of room.enemies.values()) {
    if (Math.abs(e.x - px) > 380 || Math.abs(e.z - pz) > 380) continue;
    list.push({
      id: e.id,
      archetypeId: e.archetypeId,
      islandId: e.islandId,
      x: Number(e.x.toFixed(2)),
      y: Number(e.y.toFixed(2)),
      z: Number(e.z.toFixed(2)),
      ry: Number(e.ry.toFixed(2)),
      hp: e.hp,
      maxHp: e.maxHp,
      alive: e.alive,
      chasing: e.chasing,
      paralyzed: e.paralyzedUntil > now,
      frozen: e.frozenUntil > now,
      levitating: e.levitateUntil > now,
      bleeding: e.bleedTicks > 0,
      phase: e.phase,
      lastAttackAt: e.lastAttackAt,
    });
  }
  return list;
}

function cleanupRoomIfEmpty(roomId: string) {
  if (roomId === 'global' || roomId === 'pvp-arena') return;
  if (getRoomSessions(roomId).length === 0) {
    rooms.delete(roomId);
  }
}

function applyDamageToEnemy(
  room: RoomState,
  enemy: ServerEnemy,
  arch: (typeof ENEMY_ARCHETYPES)[string],
  attackerId: string,
  dmg: number,
  now: number,
) {
  if (!enemy.alive) return;
  const clamped = Math.max(1, Math.min(250000, Math.round(dmg)));
  enemy.hp = Math.max(0, enemy.hp - clamped);
  if (attackerId) {
    enemy.damageMap.set(attackerId, (enemy.damageMap.get(attackerId) || 0) + clamped);
  }

  broadcastToRoom(room.id, {
    type: 'combat:hit',
    enemyId: enemy.id,
    attackerId,
    damage: clamped,
    hp: enemy.hp,
    maxHp: enemy.maxHp,
    x: enemy.x,
    y: enemy.y,
    z: enemy.z,
  });

  if (enemy.hp <= 0) {
    if (arch.isBoss && enemy.phase === 1) {
      enemy.phase = 2;
      enemy.maxHp = Math.round(arch.maxHp * 1.45);
      enemy.hp = enemy.maxHp;
      enemy.paralyzedUntil = 0;
      enemy.frozenUntil = 0;
      enemy.paralyzed = false;
      enemy.frozen = false;
      enemy.levitateUntil = 0;
      enemy.bleedTicks = 0;
      enemy.attackCounter = 0;

      broadcastToRoom(room.id, {
        type: 'boss:phase2',
        enemyId: enemy.id,
        enemyName: arch.name,
        auraColor: arch.bossPhase2AuraColor || '#ef4444',
        x: enemy.x,
        y: enemy.y,
        z: enemy.z,
        hp: enemy.hp,
        maxHp: enemy.maxHp,
      });
    } else {
      enemy.alive = false;
      enemy.paralyzedUntil = 0;
      enemy.frozenUntil = 0;
      enemy.paralyzed = false;
      enemy.frozen = false;
      enemy.levitateUntil = 0;
      enemy.bleedTicks = 0;
      enemy.respawnAt = now + arch.respawnMs;

      const recipients = new Set<string>(enemy.damageMap.keys());
      // Co-op mode: nearby party friends in the same room also get shared quest/kill credit + 20% bonus!
      if (room.mode === 'coop') {
        for (const s of getRoomSessions(room.id)) {
          if (Math.hypot(s.player.x - enemy.x, s.player.z - enemy.z) <= 65) {
            recipients.add(s.player.id);
          }
        }
      }

      const coopBonus = room.mode === 'coop' && getRoomSessions(room.id).length > 1 ? 1.2 : 1;

      for (const recipientId of recipients) {
        sendTo(recipientId, {
          type: 'enemy:killed',
          enemyId: enemy.id,
          archetypeId: enemy.archetypeId,
          enemyName: arch.name,
          xp: Math.round(arch.xpReward * coopBonus),
          beli: Math.round(arch.beliReward * coopBonus),
          coopBonus: coopBonus > 1,
        });
      }
    }
  }
}

let lastTickMs = Date.now();
setInterval(() => {
  const now = Date.now();
  const dt = Math.min(0.2, (now - lastTickMs) / 1000);
  lastTickMs = now;

  // Check 5-minute Fruit Shop rotation
  if (now >= fruitShop.nextRefreshAt) {
    fruitShop = {
      stockIds: generateFruitShopStock(),
      nextRefreshAt: now + FRUIT_SHOP_INTERVAL_MS,
    };
    broadcastAll({ type: 'fruitShop:update', fruitShop });
  }

  for (const room of rooms.values()) {
    const roomSessions = getRoomSessions(room.id);
    if (roomSessions.length === 0) continue;

    for (const enemy of room.enemies.values()) {
      const arch = ENEMY_ARCHETYPES[enemy.archetypeId];
      if (!arch) continue;

      if (!enemy.alive) {
        if (now >= enemy.respawnAt) {
          enemy.alive = true;
          enemy.phase = 1;
          enemy.maxHp = arch.maxHp;
          enemy.hp = arch.maxHp;
          enemy.x = enemy.spawnX;
          enemy.z = enemy.spawnZ;
          enemy.y = getTerrainHeight(enemy.x, enemy.z);
          enemy.chasing = false;
          enemy.paralyzedUntil = 0;
          enemy.frozenUntil = 0;
          enemy.paralyzed = false;
          enemy.frozen = false;
          enemy.levitateUntil = 0;
          enemy.bleedTicks = 0;
          enemy.attackCounter = 0;
          enemy.damageMap.clear();
        }
        continue;
      }

      if (enemy.bleedTicks > 0 && now >= enemy.nextBleedAt) {
        enemy.bleedTicks -= 1;
        enemy.nextBleedAt = now + 900;
        applyDamageToEnemy(room, enemy, arch, enemy.bleedOwnerId, enemy.bleedDamage, now);
        if (!enemy.alive) continue;
      }

      const groundY = getTerrainHeight(enemy.x, enemy.z);
      if (enemy.levitateUntil > now) {
        enemy.y = groundY + 2.8;
        enemy.chasing = false;
        continue;
      } else if (enemy.y > groundY + 0.15) {
        enemy.y = Math.max(groundY, enemy.y - 12 * dt);
      }

      enemy.frozen = enemy.frozenUntil > now;
      if (enemy.paralyzedUntil > now || enemy.frozen) {
        enemy.paralyzed = true;
        enemy.chasing = false;
        continue;
      }
      enemy.paralyzed = false;

      const island = ISLANDS.find((i) => i.id === enemy.islandId);
      let nearestSession: ClientSession | null = null;
      let nearestDist = arch.isBoss ? 24 : 18;

      for (const session of roomSessions) {
        const p = session.player;
        if (p.hp <= 0 || p.inBoat) continue;
        if (island) {
          const distIsland = Math.hypot(p.x - island.center.x, p.z - island.center.z);
          if (distIsland > island.radius + 3) continue;
        }
        const d = Math.hypot(p.x - enemy.x, p.z - enemy.z);
        if (d < nearestDist) {
          nearestDist = d;
          nearestSession = session;
        }
      }

      const distFromSpawn = Math.hypot(enemy.x - enemy.spawnX, enemy.z - enemy.spawnZ);
      const leash = arch.isBoss ? 38 : 28;
      const isPhase2 = enemy.phase === 2;
      const effSpeed = isPhase2 ? arch.speed * 1.32 : arch.speed;
      const attackInterval = isPhase2 ? 1050 : 1450;
      const effDamage = isPhase2 ? Math.round(arch.damage * 1.65) : arch.damage;
      const attackReach = arch.isBoss ? 3.1 : 2.3;

      if (nearestSession && distFromSpawn < leash) {
        enemy.chasing = true;
        const target = nearestSession.player;
        const dx = target.x - enemy.x;
        const dz = target.z - enemy.z;
        const dist = Math.hypot(dx, dz);

        if (dist > 0.05) {
          enemy.ry = Math.atan2(dx, dz);
        }

        if (dist > attackReach) {
          const step = Math.min(dist - (attackReach - 0.2), effSpeed * dt);
          const nx = enemy.x + (dx / dist) * step;
          const nz = enemy.z + (dz / dist) * step;
          const ny = getTerrainHeight(nx, nz);
          if (ny > 0.25) {
            enemy.x = nx;
            enemy.z = nz;
            enemy.y = ny;
          }
        } else if (now - enemy.lastAttackAt > attackInterval) {
          enemy.lastAttackAt = now;
          enemy.attackCounter += 1;
          if (isPhase2 && enemy.attackCounter % 3 === 0) {
            const aoeDmg = Math.round(effDamage * 1.25);
            broadcastToRoom(room.id, {
              type: 'boss:skillFx',
              enemyId: enemy.id,
              auraColor: arch.bossPhase2AuraColor || '#ef4444',
              x: enemy.x,
              y: enemy.y,
              z: enemy.z,
            });
            for (const s of roomSessions) {
              const sp = s.player;
              if (sp.hp <= 0 || sp.inBoat || s.godMode) continue;
              if (Math.hypot(sp.x - enemy.x, sp.z - enemy.z) <= 9.5) {
                sendTo(sp.id, {
                  type: 'enemy:hitPlayer',
                  enemyId: enemy.id,
                  damage: aoeDmg,
                });
              }
            }
          } else if (!nearestSession.godMode) {
            sendTo(target.id, {
              type: 'enemy:hitPlayer',
              enemyId: enemy.id,
              damage: effDamage,
            });
          }
        }
      } else {
        enemy.chasing = false;
        if (distFromSpawn > 1.2) {
          const dx = enemy.spawnX - enemy.x;
          const dz = enemy.spawnZ - enemy.z;
          const dist = Math.hypot(dx, dz);
          enemy.ry = Math.atan2(dx, dz);
          const step = Math.min(dist, effSpeed * 0.75 * dt);
          enemy.x += (dx / dist) * step;
          enemy.z += (dz / dist) * step;
          enemy.y = getTerrainHeight(enemy.x, enemy.z);
        }
      }
    }

    const players = serializePlayersInRoom(room.id);
    const roomInfo = serializeRoomInfo(room);
    for (const session of roomSessions) {
      if (session.ws.readyState === WebSocket.OPEN) {
        session.ws.send(
          JSON.stringify({
            type: 'world:tick',
            roomInfo,
            players,
            enemies: serializeEnemiesFor(room, session.player.x, session.player.z, now),
          }),
        );
      }
    }
  }
}, 100);

async function startServer() {
  const app = express();
  app.use(express.json());

  app.get('/api/health', (_req, res) => {
    const publicRooms = Array.from(rooms.values())
      .filter((r) => r.id === 'global' || r.id === 'pvp-arena')
      .map(serializeRoomInfo);
    res.json({
      ok: true,
      players: clients.size,
      rooms: publicRooms,
      fruitShop,
    });
  });

  // --- Admin Auth Endpoints ---
  app.get('/api/admin/status', (req, res) => {
    const token = extractBearerToken(req.headers.authorization);
    const configuredByEnv = getEnvAdminPasscode().length > 0;
    res.json({
      configuredByEnv,
      claimed: configuredByEnv || claimedAdminCred !== null,
      authenticated: isValidAdminToken(token),
    });
  });

  // First-run setup/claim route when ADMIN_PASSCODE is unset
  app.post('/api/admin/bootstrap', (req, res) => {
    if (getEnvAdminPasscode().length > 0 || claimedAdminCred !== null) {
      res.status(409).json({ error: 'Senha de administrador já configurada.' });
      return;
    }
    const passcode = typeof req.body?.passcode === 'string' ? req.body.passcode.trim() : '';
    if (passcode.length < 4 || passcode.length > 64) {
      res.status(400).json({ error: 'A senha deve ter entre 4 e 64 caracteres.' });
      return;
    }
    claimedAdminCred = hashPasscode(passcode);
    const token = crypto.randomBytes(32).toString('hex');
    adminSessions.set(token, { createdAt: Date.now() });
    res.json({ token });
  });

  app.post('/api/admin/login', (req, res) => {
    const configuredByEnv = getEnvAdminPasscode().length > 0;
    if (!configuredByEnv && claimedAdminCred === null) {
      res.status(409).json({ error: 'Nenhuma senha configurada ainda.' });
      return;
    }
    const passcode = typeof req.body?.passcode === 'string' ? req.body.passcode.trim() : '';
    if (!passcode || !isAdminPasscodeValid(passcode)) {
      res.status(401).json({ error: 'Senha de administrador incorreta.' });
      return;
    }
    const token = crypto.randomBytes(32).toString('hex');
    adminSessions.set(token, { createdAt: Date.now() });
    res.json({ token });
  });

  app.post('/api/admin/logout', (req, res) => {
    const token = extractBearerToken(req.headers.authorization);
    if (token) adminSessions.delete(token);
    res.json({ ok: true });
  });

  const server = http.createServer(app);
  const wss = new WebSocketServer({ server, path: '/ws' });

  wss.on('connection', (ws) => {
    let playerId = '';

    ws.on('message', (raw) => {
      try {
        const msg = JSON.parse(raw.toString()) as Record<string, unknown>;
        const type = String(msg.type || '');

        if (type === 'player:join') {
          const requestedId = String(msg.id || '').slice(0, 48);
          if (!requestedId) return;
          playerId = requestedId;

          const reqRoomId = String(msg.roomId || 'global');
          const reqMode: GameMode =
            msg.mode === 'pvp' ? 'pvp' : msg.mode === 'coop' ? 'coop' : 'multiplayer';
          const room = getOrCreateRoom(reqRoomId, reqMode, playerId);

          const adminToken = typeof msg.adminToken === 'string' ? msg.adminToken : null;
          const isAdminVerified = isValidAdminToken(adminToken);

          const appInput = (msg.appearance || {}) as Partial<PlayerAppearance>;
          const appearance: PlayerAppearance = {
            name: String(appInput.name || 'Pirata').slice(0, 18),
            skinColor: String(appInput.skinColor || DEFAULT_APPEARANCE.skinColor),
            shirtColor: String(appInput.shirtColor || DEFAULT_APPEARANCE.shirtColor),
            pantsColor: String(appInput.pantsColor || DEFAULT_APPEARANCE.pantsColor),
            hatStyle: (appInput.hatStyle as PlayerAppearance['hatStyle']) || DEFAULT_APPEARANCE.hatStyle,
            hatColor: String(appInput.hatColor || DEFAULT_APPEARANCE.hatColor),
            swordStyle: (appInput.swordStyle as PlayerAppearance['swordStyle']) || DEFAULT_APPEARANCE.swordStyle,
          };

          const player: NetPlayerState = {
            id: playerId,
            name: appearance.name,
            level: Math.max(1, Math.min(MAX_LEVEL, Number(msg.level) || 1)),
            x: Number(msg.x) || 0,
            y: Number(msg.y) || 2.1,
            z: Number(msg.z) || 22,
            ry: Number(msg.ry) || 0,
            hp: Math.max(1, Number(msg.hp) || 120),
            maxHp: Math.max(1, Number(msg.maxHp) || 120),
            anim: 'idle',
            inBoat: null,
            appearance,
            fruitId: sanitizeFruitId(msg.fruitId),
            fruitForm: 'none',
            race: (msg.race as RaceId) || 'humano',
            raceActive: false,
            giantStacks: 0,
            islandId: typeof msg.islandId === 'string' ? msg.islandId : ISLANDS[0].id,
            pvpEnabled: room.mode === 'pvp' ? true : room.mode === 'coop' ? false : Boolean(msg.pvpEnabled),
            pvpKills: 0,
            isAdmin: isAdminVerified,
            godMode: isAdminVerified && Boolean(msg.godMode),
            lastSkill: null,
          };

          clients.set(playerId, {
            ws,
            roomId: room.id,
            player,
            spawnProtectUntil: Date.now() + 3000,
            isAdminVerified,
            godMode: Boolean(player.godMode),
          });

          sendTo(playerId, {
            type: 'world:init',
            selfId: playerId,
            roomInfo: serializeRoomInfo(room),
            players: serializePlayersInRoom(room.id),
            enemies: serializeEnemiesFor(room, player.x, player.z, Date.now()),
            fruitShop,
          });

          broadcastToRoom(room.id, { type: 'player:joined', player }, playerId);
          return;
        }

        if (!playerId || !clients.has(playerId)) return;
        const session = clients.get(playerId)!;
        const room = rooms.get(session.roomId) ?? getOrCreateRoom('global', 'multiplayer');

        if (type === 'room:switch') {
          const oldRoomId = session.roomId;
          const nextReqId = String(msg.roomId || 'global');
          const nextReqMode: GameMode =
            msg.mode === 'pvp' ? 'pvp' : msg.mode === 'coop' ? 'coop' : 'multiplayer';
          const nextRoom = getOrCreateRoom(nextReqId, nextReqMode, playerId);

          if (oldRoomId !== nextRoom.id) {
            broadcastToRoom(oldRoomId, { type: 'player:left', playerId }, playerId);
            session.roomId = nextRoom.id;
            cleanupRoomIfEmpty(oldRoomId);
          }

          session.player.pvpEnabled =
            nextRoom.mode === 'pvp'
              ? true
              : nextRoom.mode === 'coop'
                ? false
                : Boolean(msg.pvpEnabled);
          session.spawnProtectUntil = Date.now() + 3000;

          sendTo(playerId, {
            type: 'world:init',
            selfId: playerId,
            roomInfo: serializeRoomInfo(nextRoom),
            players: serializePlayersInRoom(nextRoom.id),
            enemies: serializeEnemiesFor(nextRoom, session.player.x, session.player.z, Date.now()),
            fruitShop,
          });

          broadcastToRoom(nextRoom.id, { type: 'player:joined', player: session.player }, playerId);
          return;
        }

        if (type === 'player:authAdmin') {
          const adminToken = typeof msg.adminToken === 'string' ? msg.adminToken : null;
          session.isAdminVerified = isValidAdminToken(adminToken);
          session.player.isAdmin = session.isAdminVerified;
          if (!session.isAdminVerified) {
            session.godMode = false;
            session.player.godMode = false;
          } else if (typeof msg.godMode === 'boolean') {
            session.godMode = msg.godMode;
            session.player.godMode = msg.godMode;
          }
          return;
        }

        if (type === 'player:update') {
          const p = session.player;
          if (typeof msg.x === 'number') p.x = Math.max(-1100, Math.min(1100, msg.x));
          if (typeof msg.y === 'number') p.y = Math.max(-20, Math.min(120, msg.y));
          if (typeof msg.z === 'number') p.z = Math.max(-1100, Math.min(1100, msg.z));
          if (typeof msg.ry === 'number') p.ry = msg.ry;
          if (typeof msg.hp === 'number') p.hp = Math.max(0, msg.hp);
          if (typeof msg.maxHp === 'number') p.maxHp = Math.max(1, msg.maxHp);
          if (typeof msg.level === 'number') p.level = Math.max(1, Math.min(MAX_LEVEL, msg.level));
          if (typeof msg.anim === 'string') {
            p.anim = msg.anim as NetPlayerState['anim'];
          }
          if (msg.inBoat === null || typeof msg.inBoat === 'string') {
            p.inBoat = msg.inBoat as BoatType | null;
          }
          if (typeof msg.fruitId === 'string') {
            p.fruitId = sanitizeFruitId(msg.fruitId);
          }
          if (msg.fruitForm === 'none' || msg.fruitForm === 'buddha' || msg.fruitForm === 'dragon') {
            p.fruitForm = msg.fruitForm as FruitFormType;
          }
          if (typeof msg.race === 'string') {
            p.race = msg.race as RaceId;
          }
          if (typeof msg.raceActive === 'boolean') {
            p.raceActive = msg.raceActive;
          }
          if (typeof msg.giantStacks === 'number') {
            p.giantStacks = Math.max(0, Math.min(3, msg.giantStacks));
          }
          if (typeof msg.islandId === 'string') {
            p.islandId = msg.islandId;
          }
          if (typeof msg.pvpEnabled === 'boolean') {
            p.pvpEnabled =
              room.mode === 'pvp' ? true : room.mode === 'coop' ? false : msg.pvpEnabled;
          }
          if (typeof msg.godMode === 'boolean') {
            session.godMode = session.isAdminVerified && msg.godMode;
            p.godMode = session.godMode;
          }
          if (msg.appearance && typeof msg.appearance === 'object') {
            const a = msg.appearance as Partial<PlayerAppearance>;
            p.appearance = {
              ...p.appearance,
              ...a,
              name: String(a.name || p.appearance.name).slice(0, 18),
            };
            p.name = p.appearance.name;
          }
          return;
        }

        if (type === 'player:skill') {
          const kind = msg.kind as 'sword' | 'fruit' | 'gun' | 'style';
          session.player.lastSkill = { kind, at: Date.now() };
          broadcastToRoom(
            room.id,
            {
              type: 'player:skillFx',
              playerId,
              kind,
              styleId: typeof msg.styleId === 'string' ? msg.styleId : 'punho_ferro',
              skillSlot: typeof msg.skillSlot === 'number' ? Math.max(0, Math.min(3, msg.skillSlot)) : 0,
              fruitId: typeof msg.fruitId === 'string' ? sanitizeFruitId(msg.fruitId) : session.player.fruitId,
              x: session.player.x,
              y: session.player.y,
              z: session.player.z,
              ry: session.player.ry,
            },
            playerId,
          );
          return;
        }

        if (type === 'player:paralyze') {
          const radius = Math.min(28, Math.max(6, Number(msg.radius) || 18));
          const durationMs = Math.min(6000, Math.max(1500, Number(msg.durationMs) || 4500));
          const now = Date.now();
          for (const enemy of room.enemies.values()) {
            if (!enemy.alive) continue;
            const d = Math.hypot(
              enemy.x - session.player.x,
              enemy.z - session.player.z,
            );
            if (d <= radius) {
              enemy.paralyzedUntil = now + durationMs;
              enemy.paralyzed = true;
            }
          }
          broadcastToRoom(room.id, {
            type: 'player:raceFx',
            playerId,
            race: session.player.race,
            x: session.player.x,
            y: session.player.y,
            z: session.player.z,
          });
          return;
        }

        if (type === 'player:raceActivate') {
          broadcastToRoom(
            room.id,
            {
              type: 'player:raceFx',
              playerId,
              race: session.player.race,
              x: session.player.x,
              y: session.player.y,
              z: session.player.z,
            },
            playerId,
          );
          return;
        }

        if (type === 'player:styleStatus') {
          const action = String(msg.action || '');
          const radius = Math.min(26, Math.max(4, Number(msg.radius) || 11));
          const durationMs = Math.min(6000, Math.max(1200, Number(msg.durationMs) || 3500));
          const originX = typeof msg.x === 'number' ? msg.x : session.player.x;
          const originZ = typeof msg.z === 'number' ? msg.z : session.player.z;
          const now = Date.now();

          if (action === 'paralyze') {
            for (const enemy of room.enemies.values()) {
              if (!enemy.alive) continue;
              if (Math.hypot(enemy.x - originX, enemy.z - originZ) <= radius) {
                enemy.paralyzedUntil = now + durationMs;
                enemy.paralyzed = true;
              }
            }
          } else if (action === 'freeze') {
            for (const enemy of room.enemies.values()) {
              if (!enemy.alive) continue;
              if (Math.hypot(enemy.x - originX, enemy.z - originZ) <= radius) {
                enemy.frozenUntil = now + durationMs;
                enemy.frozen = true;
                enemy.paralyzedUntil = Math.max(enemy.paralyzedUntil, now + durationMs);
                enemy.paralyzed = true;
              }
            }
          } else if (action === 'levitate') {
            for (const enemy of room.enemies.values()) {
              if (!enemy.alive) continue;
              if (Math.hypot(enemy.x - originX, enemy.z - originZ) <= radius) {
                enemy.levitateUntil = now + durationMs;
                enemy.paralyzedUntil = Math.max(enemy.paralyzedUntil, now + durationMs);
              }
            }
          } else if (action === 'pull') {
            for (const enemy of room.enemies.values()) {
              if (!enemy.alive) continue;
              const dx = originX - enemy.x;
              const dz = originZ - enemy.z;
              const d = Math.hypot(dx, dz);
              if (d <= radius && d > 1.2) {
                const nx = enemy.x + dx * 0.65;
                const nz = enemy.z + dz * 0.65;
                const ny = getTerrainHeight(nx, nz);
                if (ny > 0.2) {
                  enemy.x = nx;
                  enemy.z = nz;
                  enemy.y = ny;
                }
                enemy.paralyzedUntil = Math.max(enemy.paralyzedUntil, now + 1800);
              }
            }
          } else if (action === 'bleed' || action === 'burn') {
            const ids = Array.isArray(msg.enemyIds) ? msg.enemyIds.map(String) : [];
            const bleedDmg = Math.max(4, Math.min(25000, Math.round(Number(msg.bleedDamage) || 12)));
            const ticks = action === 'burn' ? 5 : 4;
            for (const id of ids) {
              const enemy = room.enemies.get(id);
              if (!enemy || !enemy.alive) continue;
              if (Math.hypot(enemy.x - session.player.x, enemy.z - session.player.z) > 45) continue;
              enemy.bleedTicks = ticks;
              enemy.bleedDamage = bleedDmg;
              enemy.bleedOwnerId = playerId;
              enemy.nextBleedAt = now + 750;
            }
          }
          return;
        }

        if (type === 'player:attack') {
          const hits = Array.isArray(msg.hits) ? msg.hits : [];
          const now = Date.now();
          for (const rawHit of hits) {
            const hit = rawHit as { enemyId?: string; damage?: number };
            const enemy = room.enemies.get(String(hit.enemyId || ''));
            if (!enemy || !enemy.alive) continue;

            const arch = ENEMY_ARCHETYPES[enemy.archetypeId];
            if (!arch) continue;

            const dist = Math.hypot(
              enemy.x - session.player.x,
              enemy.z - session.player.z,
            );
            if (dist > 48) continue;

            applyDamageToEnemy(
              room,
              enemy,
              arch,
              playerId,
              Number(hit.damage) || 10,
              now,
            );
          }
          return;
        }

        // --- Server-Authoritative PvP Combat ---
        if (type === 'pvp:attack') {
          // Friendly fire is strictly blocked in Co-op mode
          if (room.mode === 'coop') return;
          if (room.mode === 'multiplayer' && !session.player.pvpEnabled) return;

          const hits = Array.isArray(msg.hits) ? msg.hits : [];
          const status = typeof msg.status === 'string' ? msg.status : undefined;
          const now = Date.now();

          for (const rawHit of hits) {
            const hit = rawHit as { targetId?: string; damage?: number };
            const targetId = String(hit.targetId || '');
            if (!targetId || targetId === playerId) continue;

            const targetSession = clients.get(targetId);
            if (!targetSession || targetSession.roomId !== room.id) continue;
            if (room.mode === 'multiplayer' && !targetSession.player.pvpEnabled) continue;
            if (targetSession.godMode || now < targetSession.spawnProtectUntil) continue;
            if (targetSession.player.hp <= 0) continue;

            const dist = Math.hypot(
              targetSession.player.x - session.player.x,
              targetSession.player.z - session.player.z,
            );
            if (dist > 48) continue;

            // Balanced PvP scaling so high-level fights last longer & stay fun
            const rawDmg = Math.max(1, Math.min(250000, Number(hit.damage) || 12));
            const pvpDmg = Math.max(4, Math.round(rawDmg * 0.45));
            targetSession.player.hp = Math.max(0, targetSession.player.hp - pvpDmg);

            broadcastToRoom(room.id, {
              type: 'pvp:hit',
              attackerId: playerId,
              targetId,
              damage: pvpDmg,
              x: targetSession.player.x,
              y: targetSession.player.y,
              z: targetSession.player.z,
            });

            sendTo(targetId, {
              type: 'pvp:damaged',
              attackerId: playerId,
              attackerName: session.player.name,
              damage: pvpDmg,
              hp: targetSession.player.hp,
              status: status === 'freeze' || status === 'paralyze' ? status : undefined,
              durationMs: 2200,
            });

            if (targetSession.player.hp <= 0) {
              session.player.pvpKills = (session.player.pvpKills || 0) + 1;
              targetSession.player.hp = targetSession.player.maxHp;
              targetSession.spawnProtectUntil = now + 3500;

              const xpBounty = Math.round(120 + targetSession.player.level * 18);
              const beliBounty = Math.round(250 + targetSession.player.level * 22);

              sendTo(playerId, {
                type: 'pvp:reward',
                victimName: targetSession.player.name,
                xp: xpBounty,
                beli: beliBounty,
                pvpKills: session.player.pvpKills,
              });

              sendTo(targetId, {
                type: 'pvp:respawn',
                killerName: session.player.name,
              });

              broadcastToRoom(room.id, {
                type: 'pvp:kill',
                attackerId: playerId,
                attackerName: session.player.name,
                targetId,
                targetName: targetSession.player.name,
              });
            }
          }
          return;
        }

        // --- Co-op Party Healing ---
        if (type === 'coop:healAlly' && room.mode === 'coop') {
          const healAmount = Math.max(10, Math.min(10000, Math.round(Number(msg.amount) || 50)));
          for (const ally of getRoomSessions(room.id)) {
            if (ally.player.id === playerId) continue;
            if (Math.hypot(ally.player.x - session.player.x, ally.player.z - session.player.z) <= 20) {
              sendTo(ally.player.id, {
                type: 'coop:healed',
                fromName: session.player.name,
                amount: healAmount,
              });
            }
          }
        }
      } catch {
        // Ignore malformed messages
      }
    });

    ws.on('close', () => {
      if (playerId && clients.has(playerId)) {
        const prevRoomId = clients.get(playerId)!.roomId;
        clients.delete(playerId);
        broadcastToRoom(prevRoomId, { type: 'player:left', playerId });
        cleanupRoomIfEmpty(prevRoomId);
      }
    });
  });

  if (process.env.NODE_ENV !== 'production') {
    const { createServer: createViteServer } = await import('vite');
    const vite = await createViteServer({
      server: { middlewareMode: true },
      appType: 'spa',
    });
    app.use(vite.middlewares);
  } else {
    const distPath = path.resolve(__dirname, 'dist');
    app.use(express.static(distPath));
    app.get('*', (_req, res) => {
      res.sendFile(path.join(distPath, 'index.html'));
    });
  }

  server.listen(PORT, '0.0.0.0', () => {
    console.log(`Server running on http://0.0.0.0:${PORT}`);
  });
}

startServer();
