const http = require('http'), fs = require('fs'), path = require('path');
const { WebSocketServer } = require('ws');
const PORT = process.env.PORT || 3000, PUB = path.join(__dirname, 'public');
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript', '.json': 'application/json', '.glb': 'model/gltf-binary', '.png': 'image/png', '.jpg': 'image/jpeg', '.css': 'text/css' };

const srv = http.createServer((req, res) => {
  let u = decodeURIComponent(req.url.split('?')[0]);
  if (u === '/') u = '/index.html';
  const f = path.normalize(path.join(PUB, u));
  if (!f.startsWith(PUB)) { res.writeHead(403); return res.end(); }
  fs.readFile(f, (e, d) => {
    if (e) { res.writeHead(404); return res.end('Not found'); }
    res.writeHead(200, { 'Content-Type': MIME[path.extname(f)] || 'application/octet-stream', 'Cache-Control': f.endsWith('.glb') ? 'public,max-age=86400' : 'no-cache' });
    res.end(d);
  });
});

// ---- Arena and physics constants (meters, seconds) ----
const HL = 40, HW = 26, HH = 22, GW = 6, GH = 6.5, GD = 7, BR = 1.8, G = 16, GY = .55, MAXP = 6, MATCH = 300;
const PADS = [[0, 0, 0], [-21, -14, 0], [21, -14, 0], [-21, 14, 0], [21, 14, 0], [0, -30, 0], [0, 30, 0], [-23, 0, 1], [23, 0, 1]];
const cl = (v, a, b) => Math.max(a, Math.min(b, v));
const rooms = new Map();

function stepCar(p, dt, frozen) {
  const i = frozen ? { th: 0, st: 0, j: 0, b: 0 } : p.in;
  const sy = Math.sin(p.yaw), cy = Math.cos(p.yaw), onG = p.y <= GY + .02;
  const jp = i.j && !p.jh; p.jh = i.j;
  if (onG) {
    let vf = p.vx * sy + p.vz * cy, vl = p.vx * cy - p.vz * sy;
    const bo = i.b && p.boost > 0;
    const lim = bo ? 38 : 24;
    let acc = 0;
    if (i.th) acc = i.th * (i.th * vf < 0 ? 52 : 28); else vf *= Math.max(0, 1 - 1.4 * dt);
    if (bo) { acc += 45; p.boost = Math.max(0, p.boost - 33 * dt); }
    if (acc > 0) { if (vf < lim) vf = Math.min(lim, vf + acc * dt); } else vf += acc * dt;
    if (vf > lim) vf = Math.max(lim, vf - 40 * dt);
    vf = Math.max(-14, vf);
    vl *= Math.max(0, 1 - 12 * dt);
    p.yaw -= i.st * 2.5 * (.3 + .7 * Math.min(1, Math.abs(vf) / 10)) * (vf < -.5 ? -1 : 1) * dt;
    const s2 = Math.sin(p.yaw), c2 = Math.cos(p.yaw);
    p.vx = vf * s2 + vl * c2; p.vz = vf * c2 - vl * s2; p.vy = 0;
    p.pitch *= Math.max(0, 1 - 12 * dt);
    if (jp) { p.vy = 9; p.jt = 1.4; p.can = 1; }
  } else {
    p.pitch = cl(p.pitch - i.th * 2.2 * dt, -1.4, 1.4);
    p.yaw -= i.st * 2 * dt;
    p.vy -= G * dt;
    if (i.b && p.boost > 0) {
      const cp = Math.cos(p.pitch), a = 34 * dt;
      p.vx += Math.sin(p.yaw) * cp * a; p.vy += Math.sin(p.pitch) * a; p.vz += Math.cos(p.yaw) * cp * a;
      p.boost = Math.max(0, p.boost - 33 * dt);
    }
    p.jt -= dt;
    if (jp && p.can && p.jt > 0) {
      p.can = 0;
      if (i.th || i.st) { p.vx += (i.th * sy - i.st * cy) * 13; p.vz += (i.th * cy + i.st * sy) * 13; p.vy += 2; }
      else p.vy = 7;
      p.fl = .5; p.fd = [i.th, i.st];
    }
    const sp = Math.hypot(p.vx, p.vy, p.vz);
    if (sp > 45) { const k = 45 / sp; p.vx *= k; p.vy *= k; p.vz *= k; }
  }
  p.fl = Math.max(0, p.fl - dt);
  p.x += p.vx * dt; p.y += p.vy * dt; p.z += p.vz * dt;
  if (p.y <= GY) { p.y = GY; if (p.vy < 0) p.vy = 0; p.pitch *= .3; }
  if (p.y > HH - 1) { p.y = HH - 1; p.vy = -Math.abs(p.vy) * .3; }
  if (Math.abs(p.x) > HW - 1.3) { p.x = Math.sign(p.x) * (HW - 1.3); p.vx *= -.2; }
  if (Math.abs(p.z) > HL - 1.8) { p.z = Math.sign(p.z) * (HL - 1.8); p.vz *= -.2; }
}

function stepBall(b, dt) {
  b.vy -= G * .85 * dt;
  const sp = Math.hypot(b.vx, b.vy, b.vz);
  if (sp > 50) { const k = 50 / sp; b.vx *= k; b.vy *= k; b.vz *= k; }
  b.x += b.vx * dt; b.y += b.vy * dt; b.z += b.vz * dt;
  const dr = Math.max(0, 1 - .12 * dt); b.vx *= dr; b.vz *= dr;
  if (b.y < BR) { b.y = BR; b.vy = b.vy < -2 ? -b.vy * .65 : 0; const f = Math.max(0, 1 - .5 * dt); b.vx *= f; b.vz *= f; }
  if (b.y > HH - BR) { b.y = HH - BR; b.vy = -Math.abs(b.vy) * .65; }
  const az = Math.abs(b.z), sg = Math.sign(b.z) || 1;
  if (az < HL + .3) {
    if (Math.abs(b.x) > HW - BR) { b.vx = -Math.sign(b.x) * Math.abs(b.vx) * .7; b.x = Math.sign(b.x) * (HW - BR); }
    if (az > HL - BR && !(Math.abs(b.x) < GW - BR * .4 && b.y < GH - BR * .4)) { b.z = sg * (HL - BR); b.vz = -sg * Math.abs(b.vz) * .7; }
  } else {
    if (Math.abs(b.x) > GW - BR) { b.x = Math.sign(b.x) * (GW - BR); b.vx *= -.6; }
    if (b.y > GH - BR) { b.y = GH - BR; b.vy = -Math.abs(b.vy) * .6; }
    if (az > HL + GD - BR) { b.z = sg * (HL + GD - BR); b.vz = -sg * Math.abs(b.vz) * .6; }
  }
}

class Room {
  constructor(code) {
    this.code = code; this.pl = new Map(); this.nid = 1; this.tk = 0; this.empty = 0; this.last = null;
    this.pads = PADS.map(p => ({ x: p[0], z: p[1], big: p[2], t: 0 }));
    this.score = [0, 0]; this.time = MATCH; this.ot = false; this.over = false; this.cd = 0; this.gt = 0; this.et = 0;
    this.kick();
  }
  spawn(p, i) {
    p.x = [0, -7, 7, -14, 14][i % 5]; p.z = (p.team ? 1 : -1) * 24; p.y = GY;
    p.vx = p.vy = p.vz = 0; p.yaw = p.team ? Math.PI : 0; p.pitch = 0; p.boost = 33; p.fl = 0; p.jt = 0; p.can = 0; p.jh = 0; p.fd = null;
  }
  kick() {
    this.state = 'count'; this.cd = 3.5;
    this.ball = { x: 0, y: BR + .2, z: 0, vx: 0, vy: 0, vz: 0 };
    const n = [0, 0];
    for (const p of this.pl.values()) this.spawn(p, n[p.team]++);
  }
  add(ws, name, car) {
    const t = [0, 0]; for (const p of this.pl.values()) t[p.team]++;
    const p = { id: this.nid++, ws, name: String(name || 'لاعب').slice(0, 10), car: car === 1 ? 1 : 0, team: t[0] <= t[1] ? 0 : 1, in: { th: 0, st: 0, j: 0, b: 0 } };
    this.spawn(p, t[p.team]); this.pl.set(p.id, p);
    if (this.pl.size === 1) { this.score = [0, 0]; this.time = MATCH; this.ot = false; this.kick(); }
    return p;
  }
  roster() { return [...this.pl.values()].map(p => ({ id: p.id, n: p.name, t: p.team, c: p.car })); }
  bc(o) { const s = JSON.stringify(o); for (const p of this.pl.values()) if (p.ws.readyState === 1) p.ws.send(s); }
  hit(p) {
    const b = this.ball, cp = Math.cos(p.pitch), sp = Math.sin(p.pitch), fx = Math.sin(p.yaw) * cp, fz = Math.cos(p.yaw) * cp;
    for (const o of [-1.5, 0, 1.5]) {
      const cx = p.x + fx * o, cy = p.y + sp * o + .2, cz = p.z + fz * o;
      const dx = b.x - cx, dy = b.y - cy, dz = b.z - cz, d = Math.hypot(dx, dy, dz), m = BR + 1.1;
      if (d < m && d > 1e-3) {
        const nx = dx / d, ny = dy / d, nz = dz / d;
        b.x = cx + nx * m; b.y = cy + ny * m; b.z = cz + nz * m;
        const rv = (b.vx - p.vx) * nx + (b.vy - p.vy) * ny + (b.vz - p.vz) * nz;
        if (rv < 0) { const j = -rv * 1.5; b.vx += nx * j + p.vx * .25; b.vy += ny * j + p.vy * .25 + (ny > -.3 ? 2 : 0); b.vz += nz * j + p.vz * .25; this.last = p; }
      }
    }
  }
  goal(t) { this.score[t]++; this.state = 'goal'; this.gt = 3; this.over = this.ot; this.bc({ t: 'ev', e: 'goal', team: t, n: this.last ? this.last.name : '' }); }
  end() { this.state = 'end'; this.et = 8; this.bc({ t: 'ev', e: 'end', w: this.score[0] === this.score[1] ? -1 : (this.score[0] > this.score[1] ? 0 : 1) }); }
  tick() {
    const dt = 1 / 60; this.tk++;
    if (!this.pl.size) { this.empty += dt; if (this.empty > 60) rooms.delete(this.code); return; }
    this.empty = 0;
    for (const pd of this.pads) pd.t -= dt;
    const ps = [...this.pl.values()];
    const frozen = this.state === 'count' || this.state === 'end';
    for (const p of ps) stepCar(p, dt, frozen);
    for (let i = 0; i < ps.length; i++) for (let j = i + 1; j < ps.length; j++) {
      const a = ps[i], b = ps[j], dx = b.x - a.x, dz = b.z - a.z, d = Math.hypot(dx, dz);
      if (d < 2.4 && d > .01 && Math.abs(a.y - b.y) < 1.5) { const k = (2.4 - d) / 2 / d; a.x -= dx * k; a.z -= dz * k; b.x += dx * k; b.z += dz * k; }
    }
    for (const p of ps) for (const pd of this.pads)
      if (pd.t <= 0 && p.y < GY + .6 && p.boost < 100 && Math.hypot(p.x - pd.x, p.z - pd.z) < 2.4) { p.boost = Math.min(100, p.boost + (pd.big ? 100 : 25)); pd.t = pd.big ? 6 : 3; }
    if (this.state === 'count') { this.cd -= dt; if (this.cd <= 0) this.state = 'play'; }
    else if (this.state === 'play' || this.state === 'goal') {
      stepBall(this.ball, dt); for (const p of ps) this.hit(p);
      if (this.state === 'play') {
        if (!this.ot) { this.time -= dt; if (this.time <= 0) { if (this.score[0] === this.score[1]) this.ot = true; else this.end(); } }
        if (this.state === 'play' && Math.abs(this.ball.z) > HL + .3) this.goal(this.ball.z > 0 ? 0 : 1);
      } else { this.gt -= dt; if (this.gt <= 0) { if (this.over) this.end(); else this.kick(); } }
    } else if (this.state === 'end') {
      this.et -= dt; if (this.et <= 0) { this.score = [0, 0]; this.time = MATCH; this.ot = false; this.kick(); }
    }
    if (this.tk % 2 === 0) this.snap();
  }
  snap() {
    const b = this.ball, r = n => Math.round(n * 100) / 100;
    const mask = this.pads.reduce((m, p, i) => m | (p.t <= 0 ? 1 << i : 0), 0);
    this.bc({
      t: 's', st: this.state, tm: this.ot ? -1 : Math.ceil(Math.max(0, this.time)), cd: Math.ceil(Math.max(0, this.cd)), sc: this.score,
      b: [r(b.x), r(b.y), r(b.z)], pd: mask,
      p: [...this.pl.values()].map(p => [p.id, r(p.x), r(p.y), r(p.z), r(p.yaw), r(p.pitch), Math.round(p.boost), r(p.fl), p.fd ? p.fd[0] : 0, p.fd ? p.fd[1] : 0, Math.round(Math.hypot(p.vx, p.vz)), p.in.b && p.boost > 0 ? 1 : 0])
    });
  }
}

const wss = new WebSocketServer({ server: srv, maxPayload: 2048 });
wss.on('connection', ws => {
  let room = null, me = null;
  ws.on('message', raw => {
    let m; try { m = JSON.parse(raw); } catch (e) { return; }
    if (m.t === 'join' && !room) {
      const code = String(m.room || 'MAIN').toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 8) || 'MAIN';
      let r = rooms.get(code); if (!r) { r = new Room(code); rooms.set(code, r); }
      if (r.pl.size >= MAXP) return ws.send(JSON.stringify({ t: 'err', m: 'الغرفة ممتلئة، جرّب كود ثاني' }));
      room = r; me = r.add(ws, m.name, m.car);
      ws.send(JSON.stringify({ t: 'w', id: me.id, team: me.team, room: code }));
      r.bc({ t: 'r', l: r.roster() });
    } else if (m.t === 'i' && me) {
      me.in.th = cl(+m.th || 0, -1, 1); me.in.st = cl(+m.st || 0, -1, 1); me.in.j = m.j ? 1 : 0; me.in.b = m.b ? 1 : 0;
    } else if (m.t === 'ping') ws.send(JSON.stringify({ t: 'pong', c: m.c }));
  });
  ws.on('close', () => { if (room && me) { room.pl.delete(me.id); room.bc({ t: 'r', l: room.roster() }); } });
});

if (require.main === module) {
  setInterval(() => rooms.forEach(r => r.tick()), 1000 / 60);
  srv.listen(PORT, () => console.log('Rocket League Online: http://localhost:' + PORT));
}
module.exports = { Room, rooms };
