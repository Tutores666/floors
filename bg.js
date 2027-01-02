import OBR, { buildPath, buildWall, buildLight, buildCurve, buildImage, buildLabel, Command } from "https://cdn.jsdelivr.net/npm/@owlbear-rodeo/sdk@3.1.0/+esm";
import { NS, inPoly, findHouses, houseById, houseAt, houseOfToken, houseId, setFloor, outdated, onFloor, connected, covers, maskFailed, landing, openAt } from "./house.js";
import { sightArea, cutRoof, warmRoof, loadError, cropMap, plate } from "./roof.js";

const VERSION = "3.86";
const meta = i => i.metadata[NS] || {};
let lastSig = "", maskWarned = false, running = false, again = false;
let level = 1, snapOn = true, mainId = null, wallTop = 0;   // mainId = โทเคนที่ผู้เล่นกำลังคุม
let frame = null, changes = 0;   // ข้อมูลฉากที่เก็บไว้ใช้ระหว่างลาก
const roofMemo = new Map(); let roofTimer = null;
let drawn = null, shownButtons = null;   // รายการของบนเครื่องที่เราวาดไว้ ใช้ระหว่างลากแทนการดึงรูปทั้งหมดกลับมา
let walk = null;          // โทเคนที่กำลังลากด้วย "โหมดเดิน" { id, pos }
let hits = [];            // ตำแหน่งปุ่มบนจอ ใช้รับคลิกในโหมดเดิน
const remotes = new Map(); let sentAt = 0;   // โทเคนที่คนอื่นกำลังลาก (หลายคน/หลายตัวพร้อมกันได้)
let lastError = "";
const TWEEN = 90;   // ms เลื่อนต่อระหว่างตำแหน่งที่คนอื่นส่งมา (ส่งทุกราว 80 ms)
let tweening = false;
const eased = r => { const k = Math.min(1, (performance.now() - r.at) / TWEEN);
  return { x: r.from.x + (r.pos.x - r.from.x) * k, y: r.from.y + (r.pos.y - r.from.y) * k }; };
let still = null, houseMemo = null, ftMemo = null, cost = 0;   // ของคงที่ระหว่างลาก / สเกลกริด / เวลาที่ render รอบก่อนใช้
const DRAG = NS + "/drag", LOCKED = NS + "/locked";
const share = d => OBR.broadcast.sendMessage(DRAG, d).catch(console.warn);
const walked = new Set(); // ย้ายด้วยโหมดเดิน (ตรวจกำแพงระหว่างลากแล้ว)
let roofError = "";
let baseSize = 0;         // ปิด: รูปที่ส่วนเสริมตัดเอง (data URL) ขึ้น Image Unavailable ใน Owlbear
let cutSize = 0;          // ปิดการเจาะหลังคา ใช้รูปหลังคาเต็มจาก Owlbear (เหตุผลเดียวกัน)
const floorSeen = new Map();   // ชั้นล่าสุดของแต่ละโทเคน
const seen = new Map();   // ตำแหน่งล่าสุดของโทเคน ใช้จับ "เดินเข้า" หลุม และกันเดินทะลุตอนหลังคาปิด
let inClosed = () => false;   // จุดนี้อยู่ในบ้านที่หลังคาปิดอยู่ไหม
let softWalls = { lv: 1, list: [] };   // กันเดินแต่ไม่บังสายตา (หน้าต่าง/ปิดเส้นบังสายตา) Owlbear กันให้ไม่ได้
let doorsWere = false, lastDebug = "", lastPick = "", lastPlayer = "";
let hiddenWalls = [];     // กำแพงที่เอาออกจากหมอกเพราะหลังคาปิด (ยังต้องกันเดิน)

// ───────── เรขาคณิต ─────────
function points(it) {
  let p = [], closed = true;
  const w = it.width, h = it.height;
  if (it.type === "SHAPE") p = it.shapeType === "RECTANGLE" ? [[0,0],[w,0],[w,h],[0,h]]
    : it.shapeType === "CIRCLE" ? [...Array(16)].map((_, i) => [Math.cos(i*Math.PI/8)*w/2, Math.sin(i*Math.PI/8)*h/2])
    : [[0,0],[w/2,h],[-w/2,h]];
  else if (it.type === "LINE") { p = [it.startPosition, it.endPosition].map(v => [v.x, v.y]); closed = false; }
  else if (it.type === "CURVE") { p = it.points.map(v => [v.x, v.y]); closed = !!it.style?.closed; }
  const r = it.rotation * Math.PI / 180, c = Math.cos(r), s = Math.sin(r);
  const out = p.map(([x, y]) => { x *= it.scale.x; y *= it.scale.y; return { x: it.position.x + x*c - y*s, y: it.position.y + x*s + y*c }; });
  if (closed && out.length > 2) out.push(out[0]);
  return out;
}
const edges = p => p.slice(1).map((b, i) => [p[i], b]);
function segDist(p, [a, b]) {
  const dx = b.x-a.x, dy = b.y-a.y;
  const t = Math.max(0, Math.min(1, ((p.x-a.x)*dx + (p.y-a.y)*dy) / (dx*dx + dy*dy || 1)));
  return Math.hypot(p.x - a.x - t*dx, p.y - a.y - t*dy);
}
const onSeg = (p, [a, b]) => {
  const dx = b.x-a.x, dy = b.y-a.y, t = Math.max(0, Math.min(1, ((p.x-a.x)*dx + (p.y-a.y)*dy) / (dx*dx + dy*dy || 1)));
  return { x: a.x + t*dx, y: a.y + t*dy };
};
// เส้นทาง a→b ตัดผ่านกำแพงเส้น s ไหม
function crosses(a, b, [c, d]) {
  const side = (p, q, r) => Math.sign((q.x-p.x)*(r.y-p.y) - (q.y-p.y)*(r.x-p.x));
  return side(a, b, c) * side(a, b, d) < 0 && side(c, d, a) * side(c, d, b) < 0;
}
// มีทางเดินอ้อมจาก a ไป b โดยไม่ข้ามกำแพงไหม (การย้ายปกติรู้แค่จุดเริ่มกับจุดปล่อย)
function reachable(a, b, walls, dpi) {
  const step = dpi / 4, pad = dpi * 10, key = (i, j) => i + "," + j;
  const x0 = Math.min(a.x, b.x) - pad, x1 = Math.max(a.x, b.x) + pad, y0 = Math.min(a.y, b.y) - pad, y1 = Math.max(a.y, b.y) + pad;
  const near = walls.filter(([p, q]) => Math.max(p.x, q.x) >= x0 && Math.min(p.x, q.x) <= x1 && Math.max(p.y, q.y) >= y0 && Math.min(p.y, q.y) <= y1);
  const open = [{ i: 0, j: 0, p: a, h: 0 }], done = new Set([key(0, 0)]);
  for (let n = 0; open.length && n < 6000; n++) {
    let best = 0;
    for (let k = 1; k < open.length; k++) if (open[k].h < open[best].h) best = k;
    const c = open.splice(best, 1)[0];
    if (Math.hypot(b.x - c.p.x, b.y - c.p.y) <= step * 1.5 && !near.some(s => crosses(c.p, b, s))) return true;
    for (const [di, dj] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
      const i = c.i + di, j = c.j + dj, p = { x: a.x + i * step, y: a.y + j * step };
      if (done.has(key(i, j)) || p.x < x0 || p.x > x1 || p.y < y0 || p.y > y1) continue;
      if (near.some(s => segDist(p, s) < dpi * 0.03 || crosses(c.p, p, s))) continue;
      done.add(key(i, j)); open.push({ i, j, p, h: Math.hypot(b.x - p.x, b.y - p.y) });
    }
  }
  return false;
}
// ขนาดโทเคน (จำนวนช่อง)
const cellsOf = t => Math.max(1, Math.max(t.image.width * Math.abs(t.scale.x), t.image.height * Math.abs(t.scale.y)) / t.grid.dpi);
const isToken = i => i && i.layer === "CHARACTER" && i.type === "IMAGE";
// ระยะจากตา e ถึงจุด q: สี่เหลี่ยมตามช่อง (D&D ทแยง = 5ft) หรือวงกลม
const reachDist = (e, q) => e.square ? Math.max(Math.abs(q.x - e.p.x), Math.abs(q.y - e.p.y)) : Math.hypot(q.x - e.p.x, q.y - e.p.y);
const reachSeg = (e, [a, b]) => Math.min(...[...Array(17)].map((_, i) => reachDist(e, { x: a.x + (b.x - a.x) * i / 16, y: a.y + (b.y - a.y) * i / 16 })));
// เส้นขอบรวมของสี่เหลี่ยมระยะมองทุกตัว ใช้เป็นกำแพงตัดแสงวงกลมให้เป็นสี่เหลี่ยม
function squareOutline(eyes) {
  const boxes = eyes.map(e => ({ id: e.id, x0: e.p.x - e.r, x1: e.p.x + e.r, y0: e.p.y - e.r, y1: e.p.y + e.r })), out = [];
  for (const a of boxes) for (const [axis, side] of [["x", 0], ["x", 1], ["y", 0], ["y", 1]]) {
    const other = axis === "x" ? "y" : "x", v = a[axis + side];
    let parts = [[a[other + 0], a[other + 1]]];
    for (const b of boxes) {
      if (b === a || !(side ? b[axis + 0] <= v && v < b[axis + 1] : b[axis + 0] < v && v <= b[axis + 1])) continue;
      parts = parts.flatMap(([s, t]) => [[s, Math.min(t, b[other + 0])], [Math.max(s, b[other + 1]), t]].filter(([m, n]) => n - m > 0.5));
    }
    for (const [s, t] of parts) { const seg = [{ [axis]: v, [other]: s }, { [axis]: v, [other]: t }]; seg.owner = a.id; out.push(seg); }
  }
  return out;
}
const along = (a, b, t) => ({ x: a.x + (b.x-a.x)*t, y: a.y + (b.y-a.y)*t });
// ตัดช่องหน้าต่าง/ประตูออกจากผนัง
function cutGaps([a, b], gaps, tol) {
  const dx = b.x-a.x, dy = b.y-a.y, len = dx*dx + dy*dy || 1;
  const at = t => ({ x: a.x + t*dx, y: a.y + t*dy });
  const long = [{ x: a.x-dx*9, y: a.y-dy*9 }, { x: b.x+dx*9, y: b.y+dy*9 }];
  const holes = gaps.filter(g => g.every(p => segDist(p, long) < tol))
    .map(g => g.map(p => ((p.x-a.x)*dx + (p.y-a.y)*dy) / len).sort((x, y) => x - y)).sort((x, y) => x[0] - y[0]);
  const out = []; let t = 0;
  for (const [s, e] of holes) { if (s > t && t < 1) out.push([at(t), at(Math.min(s, 1))]); t = Math.max(t, e); }
  if (t < 1) out.push([at(t), b]);
  return out;
}
const trace = pts => pts.length < 3 ? [] : [...pts.map((p, i) => [i ? Command.LINE : Command.MOVE, Math.round(p.x), Math.round(p.y)]), [Command.CLOSE]];
// กำแพง/ประตูของชั้นนั้น = บังสายตาและกันเดิน (editing = ตัดช่องประตูด้วยเพื่อแสดงบนจอ DM)
// กรอบบ้าน (ถ้าวาดไว้) = บังสายตาอย่างเดียว ไม่กันเดิน
const gapsOf = (here, editing) => here.filter(i => ["window", "gap"].includes(meta(i).wall) || meta(i).win || (meta(i).wall === "door" && (meta(i).open || editing)))
  .map(i => Object.assign(points(i), { id: i.id }));
// แต่ละเส้นพกค่าที่ตั้งจากเมนูไว้ใน .f (noSight, win, pass, one)
const tag = (segs, f) => segs.map(s => Object.assign(s, { f }));
const cutAll = (list, gaps, dpi) => list.flatMap(i => edges(points(i)).flatMap(s => tag(cutGaps(s, gaps.filter(g => g.id !== i.id), dpi * 0.2), meta(i))));
function behindPoints(h, gap, walls = []) {
  // ใช้มุมกำแพงของบ้านก่อน ไม่ได้วาดกำแพงค่อยใช้กรอบรูปชั้น/หลังคา
  let pts = walls.length ? walls.slice() : h.parts.filter(n => !meta(n.item).roof).flatMap(n => n.areas ? n.areas.flat() : n.pts ?? [])
    ;
  if (pts.length < 3) pts = h.parts.flatMap(n => n.pts ?? []);
  pts.sort((a, b) => a.x - b.x || a.y - b.y);
  if (pts.length < 3) return [];
  const turn = (o, a, b) => (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x);
  const half = list => list.reduce((s, p) => { while (s.length > 1 && turn(s.at(-2), s.at(-1), p) <= 0) s.pop(); s.push(p); return s; }, []).slice(0, -1);
  const hull = [...half(pts), ...half([...pts].reverse())];
  const c = { x: hull.reduce((n, p) => n + p.x, 0) / hull.length, y: hull.reduce((n, p) => n + p.y, 0) / hull.length };
  return hull.map(p => {
    const len = Math.hypot(p.x - c.x, p.y - c.y) || 1, out = { x: (p.x - c.x) / len, y: (p.y - c.y) / len };
    return { q: { x: p.x + out.x * gap, y: p.y + out.y * gap }, out };
  });
}
// พื้นที่ใต้หลังคาของบ้าน แบ่งเป็นช่องย่อย (ใช้ความโปร่งใสของรูป หลังคารูปตัว L จึงไม่กินที่ว่าง)
function footprint(h, step) {
  const roofs = h.parts.filter(n => meta(n.item).roof), pts = roofs.flatMap(n => n.areas ? n.areas.flat() : n.pts);
  if (!pts.length) return null;
  const x0 = Math.min(...pts.map(p => p.x)), y0 = Math.min(...pts.map(p => p.y));
  const nx = Math.ceil((Math.max(...pts.map(p => p.x)) - x0) / step), ny = Math.ceil((Math.max(...pts.map(p => p.y)) - y0) / step);
  const cells = [], verts = new Map();
  for (let j = 0; j < ny; j++) for (let i = 0; i < nx; i++) {
    const p = { x: x0 + (i + 0.5) * step, y: y0 + (j + 0.5) * step };
    if (!roofs.some(n => covers(n, p))) continue;
    cells.push({ i, j, p });
    for (const [a, b] of [[i, j], [i + 1, j], [i, j + 1], [i + 1, j + 1]]) verts.set(a + "," + b, { x: x0 + a * step, y: y0 + b * step });
  }
  return { x0, y0, step, cells, verts: [...verts.values()] };
}
// เส้นรอบกลุ่มช่อง รวมช่องที่ต่อกันเป็นเส้นยาวเส้นเดียว
function outlineOf({ x0, y0, step }, cells) {
  const has = new Set(cells.map(c => c.i + "," + c.j)), rows = new Map(), cols = new Map();
  const put = (m, k, v) => (m.get(k) || m.set(k, []).get(k)).push(v);
  for (const { i, j } of cells) {
    if (!has.has(i + "," + (j - 1))) put(rows, j, i);
    if (!has.has(i + "," + (j + 1))) put(rows, j + 1, i);
    if (!has.has((i - 1) + "," + j)) put(cols, i, j);
    if (!has.has((i + 1) + "," + j)) put(cols, i + 1, j);
  }
  const out = [], runs = (m, seg) => { for (const [k, list] of m) {
    list.sort((a, b) => a - b);
    for (let s = 0, e = 1; e <= list.length; e++) if (list[e] !== list[e - 1] + 1) { out.push(seg(k, list[s], list[e - 1] + 1)); s = e; }
  } };
  runs(rows, (k, a, b) => [{ x: x0 + a * step, y: y0 + k * step }, { x: x0 + b * step, y: y0 + k * step }]);
  runs(cols, (k, a, b) => [{ x: x0 + k * step, y: y0 + a * step }, { x: x0 + k * step, y: y0 + b * step }]);
  return out;
}
const seeBlock = segs => segs.filter(s => !s.f?.noSight && !s.f?.win);   // เส้นที่บังสายตา
const walkBlock = segs => segs.filter(s => !s.f?.pass);                  // เส้นที่กันเดิน
// ความสูงกำแพง: level = ชั้นที่วาด, top = ชั้นสูงสุดที่กำแพงสูงถึง (ไม่ตั้ง = สูงชั้นเดียว)
// โทเคนที่อยู่ชั้นไม่เกิน top ถูกบัง/กันเดิน โทเคนที่สูงกว่า (ชั้นบนกว่า) มองข้ามและข้ามได้
const topOf = i => Math.max(meta(i).level ?? 1, meta(i).top ?? 0);
const reachesLv = (i, lv) => meta(i).level === lv || (meta(i).wall === "wall" && !meta(i).win && meta(i).level < lv && lv <= topOf(i));
const topNow = (lvl, kind) => kind === "wall" && wallTop > lvl ? { top: wallTop } : {};
function wallSegs(marks, lv, dpi, editing) {
  const here = marks.filter(i => reachesLv(i, lv));
  return [...cutAll(here.filter(i => meta(i).wall === "wall"), gapsOf(here, editing), dpi),
    // หน้าต่าง: มองทะลุได้ แต่เดินทะลุไม่ได้ (ตั้ง "เดินผ่านได้" รายบานได้)
    ...here.filter(i => !editing && meta(i).wall === "window").flatMap(i => tag(edges(points(i)), { ...meta(i), win: true })),
    ...here.filter(i => !editing && meta(i).wall === "door" && !meta(i).open).flatMap(i => tag(edges(points(i)), meta(i)))];
}
const shellSegs = (marks, lv, dpi) => cutAll(marks.filter(i => meta(i).wall === "house"), gapsOf(marks.filter(i => meta(i).level === lv)), dpi);

// ───────── prop ตามชั้น ─────────
const PROPS = ["PROP", "MOUNT", "ATTACHMENT"], spots = new Map();
let primed = false;
const isProp = i => PROPS.includes(meta(i).z0?.layer ?? i.layer) && !["floor", "roof", "wall", "to"].some(k => meta(i)[k] !== undefined);
// ชั้นเก็บใน .fl ตัวจริงของชั้นอื่นถูกซ่อน (จำการมองเห็นเดิมไว้ใน .fv)
function putProp(i, lv) {
  const { fl, fv, ...rest } = meta(i);
  if (lv === 1) { if (fl !== undefined) i.visible = fv; i.metadata[NS] = rest; }
  else { i.metadata[NS] = { ...rest, fl: lv, fv: fl === undefined ? i.visible : fv }; i.visible = false; }
}
async function syncProps(items, houses, me) {
  const todo = new Map();
  for (const i of items.filter(isProp)) {
    const at = `${Math.round(i.position.x)},${Math.round(i.position.y)}`, before = spots.get(i.id);
    spots.set(i.id, at);
    const parent = i.attachedTo && items.find(p => p.id === i.attachedTo);
    let lv = null;
    if (parent) lv = parent.layer === "CHARACTER" ? meta(parent).up?.level ?? 1 : meta(parent).fl ?? 1;
    else if (primed && before !== at && i.lastModifiedUserId === me) lv = level !== 1 && onFloor(houses, level, i.position) ? level : 1;
    if (lv !== null && lv !== (meta(i).fl ?? 1)) todo.set(i.id, lv);
  }
  primed = true;
  if (!todo.size) return false;
  await OBR.scene.items.updateItems([...todo.keys()], l => l.forEach(i => putProp(i, todo.get(i.id))));
  return true;
}

// ย้ายลงชั้น MAP ให้อยู่ใต้แมพหลัก (จำที่เดิมไว้ใน .z0) / คืนที่เดิมเมื่อ DM ต้องแก้
async function tuckSources(items, level, show) {
  const source = i => meta(i).floor !== undefined || meta(i).roof;
  const base = items.filter(i => i.layer === "MAP" && !source(i) && !meta(i).z0 && i.visible !== false);
  if (!base.length) return false;
  const low = Math.min(...base.map(i => i.zIndex)) - 1000;
  const change = items.filter(i => {
    const tuck = !show && (source(i) || (meta(i).fl !== undefined && meta(i).fl !== level));
    return tuck ? !meta(i).z0 || i.layer !== "MAP" || i.zIndex > low + 999 : !!meta(i).z0;
  });
  if (!change.length) return false;
  await OBR.scene.items.updateItems(change.map(i => i.id), l => l.forEach(i => {
    const tuck = !show && (source(i) || (meta(i).fl !== undefined && meta(i).fl !== level));
    const { z0, ...rest } = meta(i);
    if (tuck) {
      i.metadata[NS] = { ...rest, z0: z0 || { layer: i.layer, zIndex: i.zIndex, auto: !!i.disableAutoZIndex } };
      i.layer = "MAP"; i.zIndex = low; i.disableAutoZIndex = true;
    } else {
      i.layer = z0.layer; i.zIndex = z0.zIndex; i.disableAutoZIndex = z0.auto; i.metadata[NS] = rest;
    }
  }));
  return true;
}

// ───────── ของบนเครื่องที่ต้องเลื่อนตามโทเคนระหว่างลาก ─────────
// ตัวจับ (โทเคนชั้นอื่นที่เห็นบนจอ) สำเนา และแสง ขยับทันทีตามเมาส์ ไม่รอคำนวณทั้งฉาก
const rides = (m, id) => m.grip === id || m.lamp === id || !!m.key?.startsWith(`ghost-${id}-`) || !!m.key?.startsWith(`same-${id}-`)
  || (!!m.key?.startsWith("eave-") && m.key.includes(`-${id}-`));
const held = new Map();   // ของที่กำลังเลื่อน เก็บตัวเต็มไว้ จะได้ไม่ต้องถาม Owlbear ซ้ำทุกเฟรม
let carrying = null, carryNext = null;
function carry(moves) {
  carryNext = moves;
  return carrying ||= (async () => {
    await null;
    try {
      while (carryNext) {
        const now = carryNext; carryNext = null;
        const to = new Map();
        for (const i of drawn || []) for (const [id, pos] of now) if (rides(meta(i), id) && !stuck.has(i.id)) to.set(i.id, pos);
        const missing = [...to.keys()].filter(id => !held.has(id));
        if (missing.length) for (const i of await OBR.scene.local.getItems(missing)) held.set(i.id, i);
        const list = [...to.keys()].map(id => held.get(id)).filter(Boolean)
          .filter(i => Math.hypot(i.position.x - to.get(i.id).x, i.position.y - to.get(i.id).y) > 0.1);
        if (!list.length) continue;
        const moved = i => {
          const position = { ...to.get(i.id) }, m = meta(i);
          // ตัวจับต้องจำตำแหน่งใหม่ด้วย ไม่งั้นจะถูกนับว่าผู้ใช้ลากตัวจับเอง
          return { position, metadata: m.grip ? { ...i.metadata, [NS]: { ...m, home: position } } : i.metadata };
        };
        const next = new Map(list.map(i => [i.id, moved(i)]));
        await OBR.scene.local.updateItems(list, l => l.forEach(i => Object.assign(i, next.get(i.id))));
        for (const i of list) held.set(i.id, { ...i, ...next.get(i.id) });
      }
    } catch (e) { held.clear(); console.warn(e); }
    finally { carrying = null; }
  })();
}

// ลากโทเคนชั้นอื่น: ผูกตัวจับกับแสงไว้กับโทเคนจริงชั่วคราว Owlbear จะเลื่อนให้เองเหมือนย้ายปกติ
const stuck = new Map();   // id ของบนเครื่อง -> { token, parent เดิม }
let releasing = null;
async function stick(ids) {
  for (const i of drawn || []) {
    const m = meta(i), token = m.grip;   // แสงไม่ผูกตรงนี้ ดู unhook
    if (!ids.includes(token) || !drawn.some(g => meta(g).grip === token)) continue;
    stuck.set(i.id, { token, parent: m.lamp ? drawn.find(g => meta(g).grip === token).id : undefined });
  }
  if (!stuck.size) return;
  await OBR.scene.local.updateItems([...stuck.keys()], l => l.forEach(i => {
    i.attachedTo = stuck.get(i.id).token;
    i.disableAttachmentBehavior = ["ROTATION", "SCALE", "VISIBLE", "LOCKED", "COPY"];
  }));
}
// ปลดแสงของตัวที่ลากออกจากโทเคน ไม่งั้นแสงโดนเลื่อนสองทาง (Owlbear เลื่อนตาม + เราเลื่อนเอง)
async function unhook(ids) {
  const lamps = await OBR.scene.local.getItems(i => ids.includes(meta(i).lamp));
  if (lamps.length) await OBR.scene.local.updateItems(lamps.map(l => l.id), list => list.forEach(l => { l.attachedTo = undefined; }));
  held.clear();
}
function release() {
  if (!stuck.size) return releasing;
  return releasing = (async () => {
    const tokens = await OBR.scene.items.getItems([...new Set([...stuck.values()].map(v => v.token))]);
    const at = new Map(tokens.map(t => [t.id, t.position]));
    await OBR.scene.local.updateItems([...stuck.keys()], l => l.forEach(i => {
      const v = stuck.get(i.id), p = at.get(v.token), m = meta(i);
      i.attachedTo = v.parent;
      if (p) i.position = { ...p };
      if (m.grip && p) i.metadata[NS] = { ...m, home: { ...p } };
    }));
  })().catch(console.warn).finally(() => { stuck.clear(); held.clear(); });
}

// ───────── วาดผลบนเครื่องของแต่ละคน ─────────
let editing = false;   // DM ถือเครื่องมือวาดบ้านอยู่: ต้องเห็นเส้นกำแพง
async function render() {
  if (!(await OBR.scene.isReady())) return;
  // ระหว่างลาก ข้อมูลฉากไม่เปลี่ยน ใช้ชุดเดิมได้ ไม่ต้องถาม Owlbear ใหม่ทุกเฟรม
  const dragging = !!(walk?.pos || remotes.size);
  if (!dragging || !frame) {
    const stamp = changes;
    const got = await Promise.all([OBR.scene.items.getItems(), OBR.player.getRole(), OBR.player.getId(), OBR.player.getMetadata(),
      OBR.scene.getMetadata(), OBR.scene.grid.getDpi(), OBR.party.getPlayers(), OBR.player.getSelection()]);
    frame = stamp === changes ? got : null;
    var fresh = got;
  }
  let [items, role, me, pm, sm, dpi, party, selection] = fresh || frame;
  const raw = items;   // ชุดเดิมตลอดการลาก ใช้เป็นกุญแจแคช
  const local = dragging && drawn ? drawn : await OBR.scene.local.getItems(i => meta(i).ours);
  const lines = pm[NS]?.lines || "full", allDoors = !!pm[NS]?.doors, look = !!pm[NS]?.look, smoke = !!sm[NS]?.smoke, preview = role === "GM" ? pm[NS]?.preview : null;
  const rest = new Map(items.map(i => [i.id, `${Math.round(i.position.x)},${Math.round(i.position.y)}`]));   // ตำแหน่งที่บันทึกจริง (ไม่รวมระหว่างลาก)
  // โหมดช่อง D&D ไม่เลื่อนต่อ เพราะต้องสร้างกำแพงกรอบใหม่ทุกตำแหน่ง
  const smooth = sm[NS]?.shape !== "square";
  tweening = smooth && [...remotes.values()].some(r => performance.now() - r.at < TWEEN);
  const moves = new Map([...remotes].map(([id, r]) => [id, smooth ? eased(r) : r.pos]));   // ตำแหน่งระหว่างลาก
  if (walk?.pos) for (const m of walk.group) moves.set(m.id, { x: m.start.x + walk.pos.x - walk.start.x, y: m.start.y + walk.pos.y - walk.start.y });
  const live = moves.size > 0;
  if (live) items = items.map(i => moves.has(i.id) ? { ...i, position: moves.get(i.id) } : i);
  const team = party.filter(p => p.role === "PLAYER").map(p => p.id);
  const picked = selection || [];
  const sig = JSON.stringify([editing, team, me, level, role, dpi, sm[NS], pm[NS], items.map(i => [i.id, i.lastModified, i.position.x, i.position.y]), [...moves], picked]);
  if (sig === lastSig) return;
  // บ้าน/กำแพงไม่ขยับระหว่างลากโทเคน คำนวณครั้งเดียวต่อข้อมูลฉากหนึ่งชุด
  if (still?.src !== raw) {
    // หาตัวบ้านใหม่เฉพาะเมื่อกำแพง/รูปชั้น/หลังคาเปลี่ยน ขยับโทเคนอย่างเดียวใช้ของเดิม
    const hkey = dpi + JSON.stringify(items.filter(i => meta(i).wall || meta(i).roof || meta(i).floor !== undefined).map(i => [i.id, i.lastModified, i.position.x, i.position.y]));
    const houses = houseMemo?.key === hkey ? houseMemo.houses : await findHouses(OBR, items);
    houseMemo = { key: hkey, houses };
    still = { src: raw, houses, inB: new Map(), sight: new Map(), walls: new Map() };
  }
  const S = still, houses = S.houses;
  const tokens = items.filter(i => i.layer === "CHARACTER" && i.type === "IMAGE");
  const mine = tokens.filter(t => preview ? t.id === preview : (meta(t).owner || t.createdUserId) === me);
  const gm = role === "GM" && !(preview && mine.length);
  const main = mine.find(t => t.id === walk?.id) || mine.find(t => moves.has(t.id)) || mine.find(t => picked.includes(t.id) || local.some(i => meta(i).grip === t.id && picked.includes(i.id))) || mine.find(t => t.id === mainId) || mine[0];
  mainId = main?.id ?? null;
  // แชร์สายตา: เห็นจากโทเคนของตัวเอง + ของผู้เล่นคนอื่นที่อยู่ในห้อง (ไม่รวมโทเคนของ DM)
  const viewers = sm[NS]?.shared ? [...mine, ...tokens.filter(t => t.visible !== false && !mine.includes(t) && team.includes(meta(t).owner || t.createdUserId))] : mine;
  if (!live && role === "GM") {
    const legacy = items.filter(i => (meta(i).wall || meta(i).to) && i.type !== "CURVE");
    if (legacy.length) {
      try {
        const made = legacy.map(i => {
          const closed = i.type === "SHAPE", p = points(i), kind = meta(i).wall;
          const c = buildCurve().points(closed && p.length > 1 ? p.slice(0, -1) : p).tension(0).closed(closed).fillOpacity(0)
            .strokeColor(COLORS[kind] || "#ab4aba").strokeWidth(8).layer("DRAWING").locked(true)
            .metadata({ [NS]: { ...meta(i), ...(meta(i).to ? { at: { x: i.position.x, y: i.position.y } } : {}) } }).build();
          c.visible = false;
          return c;
        });
        made.forEach((c, k) => { c.id = legacy[k].id; });
        await OBR.scene.items.deleteItems(legacy.map(i => i.id));
        try { await OBR.scene.items.addItems(made); }
        catch (e) { await OBR.scene.items.addItems(legacy); throw e; }
        OBR.notification.show(`แปลงของเก่า ${legacy.length} ชิ้นเป็นรูปแบบใหม่แล้ว`);
      } catch (e) { console.error(e); OBR.notification.show("แปลงของเก่าไม่สำเร็จ: " + (e.message || JSON.stringify(e)), "ERROR"); }
      lastSig = ""; again = true; return;
    }
  }
  // โทเคนที่ค้างชั้นอื่นจากรุ่นก่อน: เปลี่ยนเป็นรูปใสแบบใหม่ที่กดได้
  const old = tokens.filter(t => outdated(t) && (role === "GM" || mine.some(m => m.id === t.id)));
  if (!live && old.length) {
    await OBR.scene.items.updateItems(old.map(t => t.id), l => l.forEach(i => setFloor(i, meta(i).up.house, meta(i).up.level)));
    lastSig = ""; again = true; return;
  }
  // ปล่อยโทเคนตรงที่ไม่มีพื้นของชั้นนั้น = ตกไปชั้นที่อยู่ข้างใต้
  const fallers = live ? [] : tokens.filter(t => meta(t).up && (role === "GM" || mine.some(m => m.id === t.id)))
    .map(t => ({ t, to: landing(houses, t.position, meta(t).up.level, meta(t).up.house, dpi * 0.25) }))
    .filter(f => f.to.level !== meta(f.t).up.level || f.to.house !== meta(f.t).up.house);
  if (!live && fallers.length) {
    const to = new Map(fallers.map(f => [f.t.id, f.to]));
    const fell = fallers.filter(f => f.to.level !== meta(f.t).up.level);
    await OBR.scene.items.updateItems([...to.keys()], l => l.forEach(i => setFloor(i, to.get(i.id).house, to.get(i.id).level)));
    if (fell.length) OBR.notification.show(fell.length > 1 ? `${fell.length} โทเคนตกลงมา` : `โทเคนตกลงมา${levelName(fell[0].to.level)}`);
    lastSig = ""; again = true; return;
  }
  // โทเคนที่เราเพิ่งขยับ: กันเดินทะลุบ้านที่หลังคาปิด และหลุม/วาร์ปอัตโนมัติ
  for (const t of live ? [] : tokens) {
    const now = { x: t.position.x, y: t.position.y, lv: meta(t).up?.level ?? 1 }, prev = seen.get(t.id);
    seen.set(t.id, now);
    if (!prev || (prev.x === now.x && prev.y === now.y) || t.lastModifiedUserId !== me) continue;
    const stops = [...(now.lv === 1 && inClosed(now) && !inClosed(prev) ? hiddenWalls : []), ...(now.lv === softWalls.lv ? softWalls.list : [])];
    if (!walked.delete(t.id) && (!gm || sm[NS]?.blockGM) && sm[NS]?.block !== false && now.lv === prev.lv
      && stops.some(s => crosses(prev, now, s)) && !reachable(prev, now, stops, dpi)) {
      seen.set(t.id, prev);
      OBR.notification.show("ติดกำแพง/หน้าต่าง จึงย้ายกลับ", "WARNING");
      await OBR.scene.items.updateItems([t.id], l => l.forEach(i => { i.position = { x: prev.x, y: prev.y }; }));
      continue;
    }
    const inside = (p, s) => Math.hypot(p.x - stairAt(s).x, p.y - stairAt(s).y) < dpi * 0.5;
    const trap = items.find(s => meta(s).auto && meta(s).level === now.lv && inside(now, s) && !(prev.lv === now.lv && inside(prev, s)));
    if (!trap) continue;
    const to = meta(trap).to;
    seen.set(t.id, { x: to.x, y: to.y, lv: to.level });
    await OBR.scene.items.updateItems([t.id], l => l.forEach(i => { setFloor(i, to.house, to.level); i.position = { x: to.x, y: to.y }; }));
    OBR.notification.show(to.level < now.lv ? `ร่วงลงไป${levelName(to.level)}!` : to.level > now.lv ? `ถูกส่งขึ้น${levelName(to.level)}!` : "ถูกวาร์ป!");
    lastSig = ""; again = true; return;
  }
  if (!live && role === "GM" && await syncProps(items, houses, me)) { lastSig = ""; again = true; return; }
  const dmView = role === "GM" && !preview;
  let follow = null;
  if (!live) for (const t of tokens) {
    const lv = meta(t).up?.level ?? 1;
    if (floorSeen.has(t.id) && floorSeen.get(t.id) !== lv && t.lastModifiedUserId === me) follow = lv;
    floorSeen.set(t.id, lv);
  }
  if (role === "GM" && !preview && follow !== null && follow !== level) {
    level = follow; lastSig = ""; again = true;
    await OBR.player.setMetadata({ [NS + "/level"]: follow }); return;
  }
  if (!live && role === "GM" && await tuckSources(items, level, !!sm[NS]?.showSources)) { lastSig = ""; again = true; return; }
  const gmDoors = role === "GM" && allDoors;
  if (role === "GM" && maskFailed && !maskWarned) { maskWarned = true; OBR.notification.show("อ่านส่วนใสของรูปชั้นไม่ได้ ใช้กรอบรูปแทน (วาด \"พื้นที่ชั้น\" ได้)", "WARNING"); }

  const out = [];
  const copy = (key, src, extra) => ({ ...src, ...extra, id: `hf-${crypto.randomUUID()}`, locked: true, disableHit: true, metadata: { [NS]: { ours: true, key } } });
  // โทเคนชั้นอื่นตัวจริงเกือบใส Move ปกติจับไม่โดน ตัวที่เราคุมได้จึงวาดเป็น "ตัวจับ" (grip) ที่ลากได้ ปล่อยแล้วย้ายตัวจริงตาม
  const canMove = t => role === "GM" || ((meta(t).owner || t.createdUserId) === me && !t.locked);
  const grips = new Map();   // id โทเคนจริง -> id ตัวจับ
  const ghost = t => {
    const u = meta(t).up, look = { image: u.image, text: u.text, grid: u.grid || t.grid };
    if (!canMove(t)) return out.push(copy(`ghost-${t.id}-${u.image.url}-${rest.get(t.id)}`, t, { ...look, layer: "NOTE", attachedTo: t.id }));
    if (grips.has(t.id)) return;
    const key = `ghost-${t.id}-grip-${u.image.url}-${t.scale.x},${t.scale.y},${t.rotation}-${u.text?.plainText || ""}`;
    const item = copy(key, t, { ...look, layer: "ATTACHMENT", zIndex: 1000, disableAutoZIndex: true, attachedTo: undefined, visible: true });
    item.locked = false; item.disableHit = false;   // copy() ตั้งล็อกไว้ ตัวจับต้องจับได้
    item.metadata[NS] = { ours: true, key, grip: t.id, home: { ...t.position } };
    grips.set(t.id, local.find(i => meta(i).key === key)?.id ?? item.id);
    out.push(item);
  };
  const up = gm ? undefined : meta(main || { metadata: {} }).up;
  const home = up ? houseOfToken(houses, main) : null;
  const floorAt = l => up ? connected(houses, l, home, main.position, dpi * 0.25) : [];
  const isFloor = n => meta(n.item).floor !== undefined;

  // ของบนหลังคาต้องอยู่เหนือรูปหลังคา (หลังคาใช้ลำดับ 10 ขึ้นไป)
  const propZ = p => (meta(p).fl ?? 1) > 1 && openAt(houses, meta(p).fl, p.position) ? 100 : 4;
  const propCopy = p => out.push(copy(`prop-${p.id}-${p.lastModified}-${propZ(p)}`, p, { layer: p.attachedTo ? "NOTE" : "ATTACHMENT", zIndex: p.attachedTo ? meta(p).z0?.zIndex ?? p.zIndex : propZ(p), disableAutoZIndex: true, visible: meta(p).fv !== false, disableAttachmentBehavior: ["VISIBLE"] }));
  // ลำดับซ้อนระหว่างหลังคาหลายผืน: ใช้ลำดับเดิมของรูป แต่เป็นเลขเล็กๆ จะได้ไม่ทับโทเคนที่ยืนบนหลังคา
  const roofOrder = houses.flatMap(h => h.roofs).sort((a, b) => (meta(a).z0?.zIndex ?? a.zIndex) - (meta(b).z0?.zIndex ?? b.zIndex)).map(r => r.id);
  const roofZ = r => 10 + roofOrder.indexOf(r.id);
  const roofLv = (h, r) => h.parts.find(n => n.item.id === r.id)?.lv ?? 2;   // แผ่นทึบไม่อยู่ใน parts
  // จอ DM: หลังคาของชั้นที่กำลังดู (โทเคนบนหลังคาจะได้เห็นว่ายืนอยู่บนอะไร)
  const dmRoofs = h => { for (const r of h.roofs) if (roofLv(h, r) === level) out.push(copy(`dmroof-${r.id}`, r, { layer: "ATTACHMENT", zIndex: roofZ(r), disableAutoZIndex: true, visible: true })); };
  const boxOf = h => { const x = h.parts.flatMap(n => [n.b.x0, n.b.x1]), y = h.parts.flatMap(n => [n.b.y0, n.b.y1]);
    return { x0: Math.min(...x), y0: Math.min(...y), x1: Math.max(...x), y1: Math.max(...y) }; };
  const maps = items.filter(i => i.layer === "MAP" && i.image && i.grid && meta(i).floor === undefined && !meta(i).roof && meta(i).fl === undefined && !meta(i).z0 && i.visible !== false);
  const ground = async h => {   // รูปชั้น 1 ที่ตัดจากแมพหลัก
    const c = baseSize ? await cropMap(maps, boxOf(h), dpi, baseSize) : null;
    return c && { src: { ...maps[0], image: c.image, grid: c.grid, position: c.position, scale: { x: 1, y: 1 }, rotation: 0 }, key: c.key };
  };
  if (role === "GM" && !preview && pm[NS]?.focus !== false) {
    const bases = new Map();
    if (level === 1 && !editing) for (const h of houses) if (h.levels.length > 1 && !h.floors(1).length && h.parts.some(n => meta(n.item).floor !== undefined)) {
      const g = await ground(h); if (g) bases.set(h, g);
    }
    const shown = houses.filter(h => h.levels.length > 1 && (bases.has(h) || h.floors(level).length || h.roofs.some(r => roofLv(h, r) === level)));
    const within = i => shown.some(h => h.has(i.position));
    for (const h of shown) {
      // แผ่นมืดรองใต้ชั้นที่เลือก คลุมกรอบรวมของทุกชั้น
      const x = h.parts.flatMap(n => [n.b.x0, n.b.x1]), y = h.parts.flatMap(n => [n.b.y0, n.b.y1]);
      const c = [[Math.min(...x), Math.min(...y)], [Math.max(...x), Math.min(...y)], [Math.max(...x), Math.max(...y)], [Math.min(...x), Math.max(...y)]].map(([x, y]) => ({ x, y }));
      out.push(buildPath().commands(trace(c)).fillColor("#000000").fillOpacity(editing ? 0.8 : 1).strokeOpacity(0).strokeWidth(0).layer("ATTACHMENT").zIndex(1).disableAutoZIndex(true).locked(true).disableHit(true)
        .metadata({ [NS]: { ours: true, key: "back" + editing + JSON.stringify(c) } }).build());
      for (const f of h.floors(level)) out.push(copy(`dm-${f.id}`, f, { layer: "ATTACHMENT", zIndex: 2, disableAutoZIndex: true, visible: true }));
      const g = bases.get(h);
      if (g) out.push(copy(`dm-${g.key}`, g.src, { layer: "ATTACHMENT", zIndex: 2, disableAutoZIndex: true, visible: true, attachedTo: undefined }));
      dmRoofs(h);
    }
    for (const p of items.filter(isProp)) if ((meta(p).fl ?? 1) === level && within(p)) propCopy(p);
    for (const t of tokens) {
      const lv = meta(t).up?.level ?? 1;
      if (lv !== level) continue;   // ชั้นอื่นไม่วาด
      if (meta(t).up) ghost(t);
      else if (within(t)) out.push(copy(`same-${t.id}-${t.image.url}-${rest.get(t.id)}`, t, { layer: "NOTE", attachedTo: t.id }));
    }
  } else if (gm) {
    if (role === "GM" && !preview && !sm[NS]?.showSources) houses.forEach(dmRoofs);
    tokens.filter(t => meta(t).up).forEach(ghost);
  }
  else if (up) {
    const here = floorAt(up.level);
    const holes = items.filter(i => meta(i).wall === "hole" && meta(i).level === up.level)
      .map(i => points(i).slice(0, -1)).filter(p => home?.has(p[0]) || here.some(n => covers(n, p[0])));
    const belowLevel = up.level - 1 === 0 ? -1 : up.level - 1;
    const below = look && holes.length && up.level !== 1 ? floorAt(belowLevel) : [];
    for (const n of below.filter(isFloor)) out.push(copy(`floor-${n.item.id}-under`, n.item, { layer: "ATTACHMENT", zIndex: 1, visible: true }));
    for (const n of here.filter(isFloor)) out.push(copy(`floor-${n.item.id}`, n.item, { layer: "ATTACHMENT", zIndex: 2, visible: true }));
    for (const p of items.filter(isProp)) if (meta(p).fl === up.level && meta(p).fv !== false && (home?.has(p.position) || here.some(n => covers(n, p.position)))) propCopy(p);
    for (const t of tokens) {
      const u = meta(t).up;
      if (!u || !(houseOfToken(houses, t) === home || here.some(n => covers(n, t.position)))) continue;
      if (u.level === up.level || (below.length && u.level === belowLevel && holes.some(h => inPoly(t.position, h)))) ghost(t);
    }
    if (!look) for (const p of holes) out.push(buildPath().commands(trace(p)).fillColor("#111111").fillOpacity(1)
      .strokeOpacity(0).strokeWidth(0).layer("ATTACHMENT").zIndex(3).locked(true).disableHit(true)
      .metadata({ [NS]: { ours: true, key: "hole" + JSON.stringify(p) } }).build());
  }

  if (!gm) for (const t of mine) if (meta(t).up && !out.some(i => meta(i).key.startsWith(`ghost-${t.id}-`))) ghost(t);

  // คนที่ยืนกลางแจ้งบนที่สูง: คนอื่นเห็นได้ถ้าอยู่ในระยะมองและไม่มีกำแพงของชั้นนั้นบัง
  if (!gm) for (const t of tokens) {
    const u = meta(t).up;
    if (!u || t.visible === false || mine.includes(t) || out.some(i => meta(i).key.startsWith(`ghost-${t.id}-`)) || !openAt(houses, u.level, t.position, dpi * 0.25)) continue;
    if (viewers.some(v => reachDist({ p: v.position, square }, t.position) <= reachOf(v, ownRange(v))
      && !sightOn(u.level).some(s => crosses(v.position, t.position, s)))) ghost(t);
  }

  // กางทุกชั้น: สำเนาแต่ละชั้นเรียงทางขวาของบ้าน (ดูอย่างเดียว)
  const spread = role === "GM" && !preview && pm[NS]?.spread && houses.find(h => h.ids.has(pm[NS].spread));
  if (spread) {
    const xs = spread.parts.flatMap(n => [n.b.x0, n.b.x1]), ys = spread.parts.flatMap(n => [n.b.y0, n.b.y1]);
    const x0 = Math.min(...xs), x1 = Math.max(...xs), y0 = Math.min(...ys), y1 = Math.max(...ys);
    const g = spread.floors(1).length ? null : await ground(spread);
    [...spread.levels].reverse().forEach((lv, k) => {
      const dx = (k + 1) * (x1 - x0 + dpi), at = p => ({ x: p.x + dx, y: p.y });
      const put = (key, src, extra) => out.push(copy(`sp-${key}-${lv}-${Math.round(src.position.x + dx)},${Math.round(src.position.y)}-${src.lastModified}`, src,
        { position: at(src.position), attachedTo: undefined, visible: true, disableAutoZIndex: true, ...extra }));
      const c = [[x0, y0], [x1, y0], [x1, y1], [x0, y1]].map(([x, y]) => at({ x, y }));
      out.push(buildPath().commands(trace(c)).fillColor("#14151c").fillOpacity(0.92).strokeColor("#eef0fa").strokeOpacity(0.6).strokeWidth(4)
        .layer("ATTACHMENT").zIndex(500).disableAutoZIndex(true).locked(true).disableHit(true)
        .metadata({ [NS]: { ours: true, key: "spback" + JSON.stringify(c) } }).build());
      if (lv === 1 && g) put(g.key, g.src, { layer: "ATTACHMENT", zIndex: 501 });
      for (const f of spread.floors(lv)) put(f.id, f, { layer: "ATTACHMENT", zIndex: 501 });
      for (const r of spread.roofs) if (roofLv(spread, r) === lv) put(r.id, r, { layer: "ATTACHMENT", zIndex: 501 });
      for (const p of items.filter(isProp)) if ((meta(p).fl ?? 1) === lv && meta(p).fv !== false && spread.has(p.position)) put(p.id, p, { layer: "ATTACHMENT", zIndex: 502 });
      const here = tokens.filter(t => (meta(t).up?.level ?? 1) === lv && (meta(t).up ? houseOfToken(houses, t) === spread : spread.has(t.position)));
      for (const t of here) { const u = meta(t).up; put(t.id, t, { layer: "NOTE", ...(u && { image: u.image, text: u.text, grid: u.grid || t.grid }) }); }
      const title = `${levelName(lv)} • ${here.length} ตัว${lv === 1 && !g && !spread.floors(1).length ? " • ดูบนแมพจริง" : ""}`;
      out.push(buildLabel().plainText(title).position({ x: (x0 + x1) / 2 + dx, y: y0 }).layer("TEXT").locked(true).disableHit(true)
        .metadata({ [NS]: { ours: true, key: `sptitle-${title}-${dx}-${y0}` } }).build());
    });
  }

  // กำแพงของชั้นผู้ดู + แสงเกาะโทเคน: Owlbear คำนวณเงาเองแบบเรียลไทม์
  const marked = items.filter(i => meta(i).wall || meta(i).to);
  const viewLevel = role === "GM" && !preview ? level : up?.level ?? 1;
  const block = sm[NS]?.block !== false && (!gm || !!sm[NS]?.blockGM);
  const viewer = gm ? null : viewers[0];
  const walls1 = marked.filter(i => meta(i).wall);
  // เส้นรอบห้อง (นับช่องเปิดด้วย) ใช้ดูว่าจุดหนึ่งอยู่ "ในบ้าน" หรือแค่ใต้ชายคา
  const buildings = houses.filter(h => !h.surface);
  const inBuildingRaw = i => { const pts = edges(points(i)).flatMap(([a, b]) => [a, along(a, b, 0.5), b]);
    return buildings.some(h => pts.every(p => h.has(p, dpi * 0.75))); };
  const inBuilding = i => S.inB.get(i.id) ?? S.inB.set(i.id, inBuildingRaw(i)).get(i.id);
  // ดูทีละเส้น: กำแพงยาวที่บางช่วงเลยขอบรูปหลังคา ช่วงที่อยู่ในบ้านยังนับ
  const edgeIn = ([a, b]) => buildings.some(h => h.has(along(a, b, 0.5), dpi * 0.75));
  const outline = S.outline ||= walls1.flatMap(i => meta(i).wall === "house" ? edges(points(i))
    : ["wall", "door", "window", "gap"].includes(meta(i).wall) && meta(i).level === 1 ? edges(points(i)).filter(edgeIn) : []);
  const indoors = (h, p) => {
    if (!h.has(p)) return false;
    // นับเฉพาะกำแพงของบ้านหลังนี้ ไม่งั้นยืนใต้ชายคาข้างตึกอื่นจะถูกนับว่าอยู่ในบ้าน
    const own = outline.filter(s => h.has(along(s[0], s[1], 0.5), dpi * 0.5));
    if (!own.length) return h.roofs.length > 0;   // มีหลังคาแต่ไม่ได้วาดกำแพง: เดินเข้าใต้หลังคา = เข้าบ้าน
    return [...Array(8)].filter((_, k) => { const q = { x: p.x + Math.cos(k*Math.PI/4 + 0.01)*dpi*100, y: p.y + Math.sin(k*Math.PI/4 + 0.01)*dpi*100 };
      return own.some(s => crosses(p, q, s)); }).length >= 7;
  };
  const ownRange = t => Number(meta(t).range) || 0;   // ระยะรายโทเคน (ช่อง) ยังไม่ตั้ง = เห็นแค่ช่องตัวเอง
  const ranges = new Map();   // ใช้ซ้ำหลายจุดในรอบเดียว (ไอคอนประตู/แสง/กรอบสี่เหลี่ยม)
  // โหมดกรอบบ้าน: อยู่นอกกรอบบ้าน = เห็นทั้งแมพ ไม่มีอะไรบัง / เข้ากรอบบ้าน = กำแพงบังและใช้ระยะโทเคน
  const simple = sm[NS]?.simple !== false;
  const simpleOut = simple && !gm && viewLevel === 1 && viewers.length > 0 && viewers.every(t => !meta(t).up && !houses.some(h => indoors(h, t.position)));
  const rangeOf = t => ranges.get(t.id) ?? ranges.set(t.id, simpleOut ? 1000 : meta(t).far && !meta(t).up && !houses.some(h => indoors(h, t.position)) ? 1000 : ownRange(t)).get(t.id);
  const square = sm[NS]?.shape === "square";
  // ระยะนับจากขอบช่องที่โทเคนยืน (ไม่ใช่จากกลางตัว)
  const reachOf = (t, r) => (cellsOf(t) / 2 + r) * dpi;
  const all1 = S.all1 ||= [...wallSegs(walls1, 1, dpi), ...shellSegs(walls1, 1, dpi)], sight = S.sight1 ||= seeBlock(all1);
  const eyes = gm ? [] : viewers.filter(t => !meta(t).up).map(t => ({ id: t.id, p: t.position, r: reachOf(t, ownRange(t)), square }));
  const sees = q => simpleOut || eyes.some(e => { const d = Math.hypot(q.x - e.p.x, q.y - e.p.y);
    if (reachDist(e, q) > e.r) return false;
    const end = along(e.p, q, Math.max(0, 1 - dpi * 0.1 / (d || 1)));   // หยุดก่อนถึงเป้าเล็กน้อย ประตูที่มองอยู่จึงไม่บังตัวเอง
    return !sight.some(s => crosses(e.p, end, s)); });
  // ไอคอนประตูขึ้นเมื่อโทเคนมองเห็นประตู: อยู่ในระยะมองและไม่มีกำแพงบัง (ประตูติดตัวเห็นเสมอ)
  const sightCache = S.sight;
  const sightOn = lv => sightCache.get(lv) || sightCache.set(lv, seeBlock([...wallSegs(walls1, lv, dpi), ...shellSegs(walls1, lv, dpi)])).get(lv);
  const doorSeen = (t, [a, b], least = 0) => {
    if (segDist(t.position, [a, b]) < dpi * 0.3) return true;   // ยืนคาช่องประตู
    const e = { p: t.position, r: Math.max(least, reachOf(t, rangeOf(t))), square }, blockers = sightOn(meta(t).up?.level ?? 1);
    return [0.5, 0.2, 0.8, 0.05, 0.95].some(k => {
      const q = along(a, b, k), d = Math.hypot(q.x - e.p.x, q.y - e.p.y);
      if (reachDist(e, q) > e.r) return false;
      const end = along(e.p, q, Math.max(0, 1 - dpi * 0.1 / (d || 1)));   // หยุดก่อนถึงประตู ตัวมันเองจึงไม่บัง
      return !blockers.some(s => crosses(e.p, end, s));
    });
  };
  const icons = await buttons(items, gm ? tokens.filter(t => (t.lastModifiedUserId === me || moves.has(t.id)) && (role !== "GM" || pm[NS]?.focus === false || (meta(t).up?.level ?? 1) === level)) : mine, dpi, role === "GM", gmDoors ? level : null, doorSeen);
  if (gmDoors && !doorsWere) {   // เพิ่งเปิดสวิตช์: บอกจำนวน และใช้โหมดเดินเพื่อให้คลิกซ้าย = เปิด/ปิด
    OBR.notification.show(`ไอคอนประตู ${icons} บาน (${levelName(level)})`);
  }
  doorsWere = gmDoors;
  const openings = S.openings ||= walls1.filter(i => meta(i).level === 1 && (["window", "gap"].includes(meta(i).wall) || meta(i).win || (meta(i).wall === "door" && meta(i).open))).flatMap(i => edges(points(i)));
  // หลังคาหายทั้งหลังเมื่อ: อยู่ในบ้าน / อยู่ชั้นบนของบ้านนั้น
  // อยู่ข้างนอก = หลังคาถูกเจาะเฉพาะส่วนที่มองลอดประตูเปิด/หน้าต่างเข้าไปเห็น
  // ทดลอง: ย้ายรูปหลังคาไปชั้นหมอก Owlbear จะเปิดให้เห็นเองตามวงมองและกำแพง
  // โหมดผสม: ยืนนอกบ้าน กำแพงบ้านไม่เข้าหมอก (ไม่มีเงาหลังบ้าน) หลังคา/แผ่นทึบปิดข้างในแทน แล้วเจาะตรงประตูเปิด/หน้าต่าง
  const cover = !simple && sm[NS]?.cover === true;
  const fogRoof = !simple && !cover && sm[NS]?.fogRoof !== false;
  const plates = new Map();
  if (cover && !gm) {
    const color = await OBR.scene.fog.getColor().catch(() => null) || "#222222";
    for (const h of houses) {
      if (h.roofs.length) continue;
      const polys = walls1.filter(i => meta(i).wall === "house" && h.ids.has(i.id)).map(i => points(i));
      const p = polys.length ? await plate(polys, dpi, color) : null;
      if (p) plates.set(h, { ...buildImage(p.image, p.grid).position(p.position).build(), id: "plate-" + houseId(h) });
    }
  }
  const roofsOf = h => plates.has(h) ? [plates.get(h)] : h.roofs;
  const onTop = !!up && openAt(houses, up.level, main.position, dpi * 0.25);
  const lifted = h => (up && !onTop && h === home) || mine.some(t => !meta(t).up && indoors(h, t.position));
  // หลังคาที่ยังต้องแสดงของบ้านนี้: เดินชั้นล่างในบ้าน = ไม่แสดง / อยู่ชั้นบน = ผืนที่อยู่ไม่สูงกว่าเรายังเห็น
  const standing = h => onTop && h === home;   // ตัวที่คุมอยู่ยืนบนหลังคา/พื้นกลางแจ้งของหลังนี้
  // มองเห็นช่องเปิดของบ้าน (ประตูเปิด/หน้าต่าง) จากข้างนอก = เอาหลังคาหลังนั้นออกทั้งผืน แล้วให้หมอกบังส่วนที่มองไม่ถึง
  const peek = h => !simple && !cover && !fogRoof && !up && openings.some(([a, b]) => { const m = along(a, b, 0.5); return h.has(m, dpi * 0.5) && sees(m); });
  const roofsOn = h => peek(h) ? [] : standing(h) || !lifted(h) ? roofsOf(h)
    : mine.some(t => !meta(t).up && indoors(h, t.position)) ? []
    : roofsOf(h).filter(r => roofLv(h, r) <= up.level);
  const roofed = gm ? [] : houses.filter(h => roofsOn(h).length);
  const roofView = roofed.length > 0;
  const behind = !cover && (fogRoof || !!sm[NS]?.behindBlock), roofLayer = behind ? "CONTROL" : "ATTACHMENT", topLayer = behind && !fogRoof ? "CONTROL" : "NOTE";
  inClosed = p => roofed.some(h => indoors(h, p));
  // "เห็นหลังบ้าน" และผู้ดูอยู่นอกกำแพง: กำแพงชั้น 1 ไม่บังสายตาเลย (มีหรือไม่มีหลังคาก็ตาม)
  const enclosed = p => [...Array(8)].filter((_, k) => { const q = { x: p.x + Math.cos(k*Math.PI/4 + 0.01)*dpi*100, y: p.y + Math.sin(k*Math.PI/4 + 0.01)*dpi*100 };
    return outline.some(s => crosses(p, q, s)); }).length >= 7;
  const open = !cover && !behind && !gm && viewers.length > 0 && viewers.every(t => !meta(t).up && !enclosed(t.position));
  // ชุดกำแพงเปลี่ยนเฉพาะเมื่อ หลังคาที่ปิด/ชั้นที่ดู เปลี่ยน ไม่ใช่ทุกเฟรม
  const peeked = gm ? [] : houses.filter(peek);   // บ้านที่กำลังมองลอดเข้าไป: กำแพงต้องบังตามจริง ไม่งั้นเห็นข้างในหมด
  const inPeek = i => peeked.some(h => edges(points(i)).some(([a, b]) => h.has(along(a, b, 0.5), dpi * 0.75)));
  const wallKey = `${open}|${viewLevel}|${roofed.map(h => houseId(h))}|${peeked.map(h => houseId(h))}`;
  let W = S.walls.get(wallKey);
  if (!W) {
    const wallMarks = marked.filter(i => meta(i).wall).filter(i => {
      if (open && !inPeek(i) && (meta(i).wall === "house" || (meta(i).level === 1 && inBuilding(i)))) return false;   // กำแพงนอกบ้านยังบังตามปกติ
      if (!roofView || behind) return true;
      if (meta(i).wall === "house") return !roofed.some(h => h.ids.has(i.id));
      if (meta(i).level !== 1) return true;
      // "เห็นหลังบ้าน": กำแพงที่อยู่ในพื้นที่หลังคาทั้งเส้นไม่เอาเข้าหมอก (เผื่อวาดเลยขอบรูปเล็กน้อย)
      const inRoof = edges(points(i)).flatMap(([a, b]) => [a, along(a, b, 0.5), b]);
      return !(["wall", "door", "window", "gap"].includes(meta(i).wall) && inRoof.every(p => roofed.some(h => h.has(p, dpi * 0.75))));
    });
    const segs = wallSegs(wallMarks, viewLevel, dpi);
    let hidden = [];
    if (roofView && !behind) {
      const kept = new Set([...wallSegs(wallMarks, 1, dpi), ...shellSegs(wallMarks, 1, dpi)].map(k => JSON.stringify(k)));
      hidden = walkBlock(all1).filter(s => !kept.has(JSON.stringify(s)));
    }
    S.walls.set(wallKey, W = { wallMarks, segs, hidden, shell: shellSegs(wallMarks, viewLevel, dpi) });
  }
  const { wallMarks, segs } = W;
  hiddenWalls = W.hidden;
  softWalls = { lv: viewLevel, list: [...walkBlock(segs).filter(s => simpleOut || s.f?.noSight || s.f?.win),
    ...(open ? walkBlock(wallSegs(marked.filter(i => meta(i).wall), 1, dpi)) : [])] };   // เอาออกจากหมอกแล้วยังต้องกันเดิน
  const step = dpi / 8, near = v => Math.round(v / step) * step;
  // หลังคาเป็นหมอก: โทเคนที่อยู่ต่ำกว่าผืนนั้นเปิดมันตามวงมอง ระดับเดียวกันหรือสูงกว่าไม่เปิด
  const levelNow = t => meta(t).up?.level ?? 1;
  const areaMemo = new Map();
  const areaOf = t => areaMemo.get(t.id) || areaMemo.set(t.id, (() => {
    const lv = levelNow(t), e = { id: t.id, p: live ? { x: near(t.position.x), y: near(t.position.y) } : t.position, square,
      r: reachOf(t, Math.min(rangeOf(t), 60)) };   // รัศมีเดียวกับแสง
    // ชั้น 1 ใช้กำแพงชุดเดียวกับที่ส่งเข้าหมอก (ปิดสวิตช์ = เจาะแค่ถึงกำแพงบ้าน) ชั้นอื่นใช้กำแพงของชั้นนั้น
    const walls = lv !== 1 ? sightOn(lv) : cover ? sight : !behind && sm[NS]?.roofRing !== false && viewLevel === 1 ? seeBlock([...segs, ...W.shell]) : sight;
    return sightArea(e, walls);
  })()).get(t.id);
  const areasUnder = top => roofView && cutSize ? viewers.filter(t => levelNow(t) < top).map(areaOf) : [];
  let roofCuts = 0;
  if (!gm) for (const h of houses) for (const r of h.roofs) if (r.image) warmRoof(r.image.url);   // โหลดรูปหลังคารอไว้
  if (roofView) for (const h of roofed) {
        for (const r of roofsOn(h)) {
      const memo = roofMemo.get(r.id);
      let cut;
      if (live && memo && Date.now() - memo.at < (walk?.pos ? 500 : 120)) {
        cut = memo.cut;
        // รอบสุดท้ายต้องตามให้ทัน แม้เมาส์หยุดนิ่งแล้ว
        roofTimer ??= setTimeout(() => { roofTimer = null; lastSig = ""; update(); }, 130);
      } else {
        cut = await cutRoof(r, areasUnder(roofLv(h, r)), dpi, live ? Math.min(256, cutSize) : cutSize).catch(e => { console.warn("เจาะหลังคาไม่ได้", e); return null; });
        roofMemo.set(r.id, { at: Date.now(), cut });
        if (loadError && roofError !== loadError) { roofError = loadError; OBR.notification.show("เจาะหลังคาไม่ได้: " + loadError.slice(0, 160), "WARNING"); }
      }
      if (cut) roofCuts++;
      // ยืนอยู่บนผืนนี้หรือสูงกว่า: ต้องอยู่ใต้โทเคนเสมอ (โหมด "บ้านบัง" ใช้ชั้นบนสุดซึ่งจะทับโทเคน)
      const layer = up && roofLv(h, r) <= up.level ? "ATTACHMENT" : fogRoof ? "FOG" : roofLayer, z = roofZ(r);
      out.push(copy(cut ? `roofcut-${layer}-${z}-${r.id}-${cut.key}` : `roof-${layer}-${z}-${r.id}`, r,
        { layer, zIndex: z, disableAutoZIndex: true, visible: true, ...(cut && { image: cut.image, grid: cut.grid }) }));
    }
  }
  // โหมดกรอบบ้าน: บ้านที่ไม่มีรูปหลังคา ปิดพื้นในกรอบด้วยแผ่นสีหมอก (ไม่ใช้กำแพง จึงไม่มีเงา)
  if (simple && !gm && viewLevel === 1) {
    const color = await OBR.scene.fog.getColor().catch(() => null) || "#222222";
    for (const h of houses) {
      if (h.roofs.length || viewers.some(t => indoors(h, t.position))) continue;
      for (const i of walls1) {
        if (meta(i).wall !== "house" || !h.ids.has(i.id)) continue;
        const pts = points(i);
        out.push(buildCurve().points(pts).tension(0).closed(true).fillColor(color).fillOpacity(1).strokeOpacity(0).strokeWidth(0)
          .layer("ATTACHMENT").zIndex(5).disableAutoZIndex(true).locked(true).disableHit(true)
          .metadata({ [NS]: { ours: true, key: "indoorfog" + color + JSON.stringify(pts) } }).build());
      }
    }
  }
  // ชายคาที่ยื่นออกมาต้องไม่ซ่อนของที่อยู่นอกกำแพง: วาดโทเคนและประตูที่มองเห็นทับบนหลังคา
  for (const h of roofed) {
    if (standing(h)) continue;   // มองจากบนหลังคา ไม่เห็นคนใต้ชายคา
    for (const t of tokens) if (!meta(t).up && t.visible !== false && h.has(t.position) && !indoors(h, t.position) && (viewers.some(m => m.id === t.id) || sees(t.position)))
      out.push(copy(`eave-${topLayer}-${t.id}-${t.image.url}-${rest.get(t.id)}`, t, { layer: topLayer, attachedTo: t.id }));
    for (const i of walls1) if (meta(i).wall === "door" && meta(i).level === 1) for (const [a, b] of edges(points(i)))
      if (h.has(along(a, b, 0.5), dpi * 0.5) && sees(along(a, b, 0.5)))
        out.push(buildCurve().points([a, b]).tension(0).closed(false).strokeColor(COLORS.door).strokeWidth(10).layer(topLayer).zIndex(1001).disableAutoZIndex(true).locked(true).disableHit(true)
          .metadata({ [NS]: { ours: true, key: "eavedoor" + topLayer + JSON.stringify([a, b]) } }).build());
  }
  const addWall = (p, q, blocking, one, owner) => {
    if (one === -1) [p, q] = [q, p];   // ด้านที่บังขึ้นกับลำดับจุด
    // กำแพงกรอบสี่เหลี่ยมของตัวที่เราลากอยู่เลื่อนตามโทเคนเอง จึงเทียบพิกัดแบบอ้างอิงตัวโทเคน ไม่ต้องลบ/สร้างใหม่ทุกเฟรม
    const o = owner && walk?.pos && walk.group.some(m => m.id === owner) ? moves.get(owner) : null;
    const id = o ? owner + JSON.stringify([p, q].map(v => [Math.round(v.x - o.x), Math.round(v.y - o.y)])) : JSON.stringify([p, q]);
    let b = buildWall().points([p, q]).doubleSided(!one).blocking(blocking)
      .metadata({ [NS]: { ours: true, key: `wall${blocking}${!one}` + id } });
    // ผูกกับโทเคน: ขณะลากวงระยะมองเลื่อนตามโทเคนแบบเรียลไทม์ (ไม่ต้องรอปล่อย)
    if (owner) b = b.attachedTo(owner).disableAttachmentBehavior(["SCALE", "ROTATION", "VISIBLE", "LOCKED", "COPY"]);
    out.push(b.build());
  };
  if (!simpleOut) for (const s of seeBlock(segs)) addWall(s[0], s[1], block && !s.f?.pass, s.f?.one);
  if (!simpleOut) for (const s of seeBlock(W.shell)) addWall(s[0], s[1], false, s.f?.one);
  if (!simpleOut && !cover && !open && !fogRoof && viewLevel === 1 && eyes.length) for (const [a, b] of openings)
    if (!eyes.some(e => reachSeg(e, [a, b]) <= e.r)) addWall(a, b, false, 0);
  if (!gm && !smoke) {
    const lit = viewers.filter(t => (meta(t).up?.level ?? 1) === viewLevel);
    for (const t of lit) {
      const reach = reachOf(t, rangeOf(t)), radius = square ? reach * 1.45 : reach;
      out.push(buildLight().position(t.position).attachedTo(grips.get(t.id) ?? t.id).disableAttachmentBehavior(["ROTATION", "VISIBLE", "LOCKED"])
        .sourceRadius(dpi * 0.15).attenuationRadius(radius).falloff(0.02).lightType("PRIMARY")
        .metadata({ [NS]: { ours: true, lamp: t.id, on: grips.get(t.id) ?? t.id, key: `light-${t.id}-${Math.round(radius)}-${grips.get(t.id) ?? ""}-${rest.get(t.id)}` } }).build());
    }
          // หลังคาหมอก + "เห็นหลังบ้าน": กำแพงยังบังข้างในตามจริง แล้วเติมจุดมองรอบด้านไกลของบ้าน
      // รัศมี = ระยะมอง - ระยะถึงจุดนั้น จึงไม่เห็นไกลเกินระยะมองเดิม
      // เห็นทั้งแมพ: แสงไปไกล แต่ชายคาและในบ้านต้องเปิดตามระยะของโทเคน จึงครอบหลังคาส่วนที่เกินระยะไว้
      const allMap = fogRoof && lit.some(t => rangeOf(t) >= 1000);
      const foot = h => { S.foot ||= new Map(); const id = houseId(h);
        return S.foot.get(id) ?? S.foot.set(id, footprint(h, dpi / 4)).get(id); };
      if (allMap) for (const h of roofed) {
        const f = !lifted(h) && foot(h);
        if (!f) continue;
        for (const [a, b] of outlineOf(f, f.cells.filter(c => !eyes.some(e => reachDist(e, c.p) <= e.r)))) addWall(a, b, false, 0);
      }
      if (fogRoof && !sm[NS]?.behindBlock) {
        // กำแพงของบ้านที่มีหลังคาไม่บังรอบบ้าน ส่วนกำแพงอื่น (กำแพงเมือง หน้าผา) ยังบังตามปกติ
        const others = sight.filter(s => !roofed.some(h => h.has(along(s[0], s[1], 0.5), dpi * 0.5)));
        const aux = new Map();   // จุดเดียวกันใช้ดวงเดียว เอารัศมีที่ไกลสุดของทุกโทเคน
        for (const t of lit) {
          if (houses.some(h => indoors(h, t.position))) continue;
          const r = reachOf(t, rangeOf(t)), far = rangeOf(t) >= 1000;
          // เห็นทั้งแมพ: จุดมองอยู่นอกขอบหลังคา จะได้ไม่โดนส่วนที่ครอบไว้บัง
          for (const h of roofed) behindPoints(h, dpi * 0.12, far ? foot(h)?.verts : outline.filter(s => h.has(along(s[0], s[1], 0.5), dpi * 0.5)).flat()).forEach(({ q }) => {
            // เห็นทั้งแมพ = รัศมีคงที่ ดวงแสงไม่ต้องสร้างใหม่ตอนลาก
            const radius = far ? r : Math.floor((r - Math.hypot(q.x - t.position.x, q.y - t.position.y)) / (dpi / 2)) * (dpi / 2);
            if (radius < dpi || indoors(h, q) || others.some(s => crosses(t.position, q, s))) return;
            const at = `${Math.round(q.x)},${Math.round(q.y)}`;
            if (!(aux.get(at)?.radius >= radius)) aux.set(at, { q, radius });
          });
        }
        for (const [at, { q, radius }] of aux) out.push(buildLight().position(q).sourceRadius(dpi * 0.05).attenuationRadius(radius).falloff(0.02).lightType("PRIMARY")
          .metadata({ [NS]: { ours: true, key: `behind-${at}-${Math.round(radius)}` } }).build());
      }
if (square) for (const seg of squareOutline(lit.map(t => ({ id: t.id, p: t.position, r: reachOf(t, rangeOf(t)) })))) addWall(seg[0], seg[1], false, 0, seg.owner);
  }

  // จอ DM: เส้นของชั้นที่กำลังแก้ (ตัดช่องประตู/หน้าต่างแล้ว) ชั้นอื่นซ่อน
  const fade = lines === "none" ? 0 : lines === "faint" ? 0.2 : 1;   // ความชัดของเส้นบนจอ DM
  if (role === "GM" && !preview) {
    const line = (p, q, color, dash, key) => fade && out.push(buildCurve().points([p, q]).tension(0).closed(false).strokeColor(color)
      .strokeOpacity(fade).strokeWidth(8).strokeDash(dash).layer("ATTACHMENT").zIndex(1000).disableAutoZIndex(true).locked(true).disableHit(true)
      .metadata({ [NS]: { ours: true, key: "l2" + key + fade + JSON.stringify([p, q]) } }).build());
    for (const s of wallSegs(marked.filter(i => meta(i).wall), level, dpi, true)) {
      const f = s.f || {};
      line(s[0], s[1], f.win ? COLORS.window : f.noSight ? "#888888" : COLORS.wall, f.pass ? [20, 20] : f.one ? [48, 12] : [], `edit${!!f.win}${!!f.noSight}${!!f.pass}${!!f.one}`);
    }
    for (const i of marked.filter(i => reachesLv(i, level))) {
      const kind = meta(i).wall;
      if (meta(i).to) fade && out.push(buildCurve().points(circlePts(stairAt(i), dpi * 0.3)).tension(0).closed(true).strokeOpacity(fade)
        .fillColor(meta(i).auto ? "#e5484d" : "#ab4aba").fillOpacity(0.4 * fade).strokeColor(meta(i).auto ? "#e5484d" : "#ab4aba").layer("ATTACHMENT").zIndex(1000).disableAutoZIndex(true).locked(true).disableHit(true)
        .metadata({ [NS]: { ours: true, key: "l2stair" + i.id + stairAt(i).x + fade } }).build());
      else if (kind === "hole") edges(points(i)).forEach(([p, q]) => line(p, q, COLORS.hole, [], "edit"));
      else if (kind !== "house" && kind !== "wall") edges(points(i)).forEach(([p, q]) =>
        line(p, q, kind === "gap" ? "#888888" : meta(i).win ? COLORS.window : COLORS[kind], kind === "gap" ? [4, 24] : meta(i).open ? [20, 20] : [], "edit" + kind + !!meta(i).open + !!meta(i).win));
    }
    const want = i => (meta(i).wall === "house" || reachesLv(i, level)) ? (meta(i).to ? 0.4 : 0.7) * fade : 0;
    const lockIt = i => ["house", "wall", "window", "door"].includes(meta(i).wall) ? !!pm[NS]?.lockLines : i.locked;
    const stale = marked.filter(i => i.locked !== lockIt(i) || i.visible !== false || Math.abs((meta(i).to ? i.style?.fillOpacity : i.style?.strokeOpacity) - want(i)) > 0.01);
    if (!live && stale.length) try {
      await OBR.scene.items.updateItems(stale.map(i => i.id), l => l.forEach(i => {
        i.visible = false;
        i.locked = lockIt(i);
        if (meta(i).to) { i.style.fillOpacity = want(i); i.style.strokeOpacity = want(i); }
        else { i.style.strokeOpacity = want(i); i.style.fillOpacity = 0; }
      }));
    } catch (e) { console.error(e); } // ไม่ให้หมอก/กำแพงล้มไปด้วย
  }

  const have = new Set(local.map(i => meta(i).key)), want = new Set(out.map(i => meta(i).key));
  const add = out.filter(i => !have.has(meta(i).key)), drop = local.filter(i => !want.has(meta(i).key)).map(i => i.id);
  const isBase = i => /^(dm|sp)-base/.test(meta(i).key);
  const isCut = i => meta(i).key.startsWith("roofcut-") || isBase(i);
  const plain = add.filter(i => !isCut(i));
  if (plain.length) await OBR.scene.local.addItems(plain);
  // ส่งรูปหลังคาทีละรูป รวมหลายรูปในคำสั่งเดียวอาจใหญ่เกินที่ Owlbear รับ
  for (const item of add.filter(isCut)) try { await OBR.scene.local.addItems([item]); }
  catch (e) {
    if (isBase(item)) {   // ไม่หยุดกลางทาง: ต้องลบรูปของชั้นก่อนหน้าต่อให้จบ แล้วรอบหน้าค่อยลองรูปที่เล็กลง
      console.warn("รูปชั้น 1 ใหญ่เกินไป", e);
      drawn = null; lastSig = ""; again = true;
      baseSize = baseSize > 512 ? 512 : baseSize > 256 ? 256 : 0;
      if (!baseSize) OBR.notification.show("แสดงรูปชั้น 1 จากแมพไม่ได้", "WARNING");
      continue;
    }
    drawn = null; console.error(e); lastSig = ""; again = true;
    roofError = `${e?.error?.message || e?.message || JSON.stringify(e)} (รูป ${cutSize}px ยาว ${item.image.url.length})`;
    cutSize = cutSize > 512 ? 512 : cutSize > 256 ? 256 : 0;
    if (!cutSize) OBR.notification.show("เจาะหลังคาไม่ได้: " + roofError.slice(0, 160), "WARNING");
    return;
  }
  // ย้ายแสง/สำเนาก่อน ไม่ให้ต้องรอรูปหลังคา
  if (live) await carry(moves); else held.clear();
  // รอให้รูปใหม่โหลดก่อนลบรูปเก่า หลังคาจะได้ไม่กะพริบ
  if (drop.length && add.some(i => meta(i).key.startsWith("roof"))) await new Promise(r => setTimeout(r, live ? 40 : 150));
  if (drop.length) await OBR.scene.local.deleteItems(drop);
  const behindGrip = local.filter(i => meta(i).grip && want.has(meta(i).key) && !moves.has(meta(i).grip) && !stuck.has(i.id)).filter(i => {
    const t = tokens.find(x => x.id === meta(i).grip), h = meta(i).home;
    return t && h && Math.hypot(t.position.x - h.x, t.position.y - h.y) > 0.5;
  });
  if (behindGrip.length) await OBR.scene.local.updateItems(behindGrip.map(i => i.id), l => l.forEach(i => {
    const t = tokens.find(x => x.id === meta(i).grip);
    i.position = { ...t.position }; i.metadata[NS] = { ...meta(i), home: { ...t.position } };
  }));
  drawn = [...local.filter(i => want.has(meta(i).key)), ...add].map(i => ({ id: i.id, metadata: i.metadata }));
  lastSig = sig;
  const lampOff = Math.max(0, ...local.filter(i => meta(i).lamp && i.position).map(i => { const t = tokens.find(x => x.id === meta(i).lamp);
    return t ? Math.hypot(t.position.x - i.position.x, t.position.y - i.position.y) / dpi : 0; }));
  const info = { role, roofError, lampOff: +lampOff.toFixed(2), gm, preview: !!preview, viewLevel, mine: mine.length,
    houses: houses.length, floors: houses.reduce((n, h) => n + h.levels.length - 1, 0), walls: out.filter(i => i.type === "WALL").length, lights: out.filter(i => i.type === "LIGHT").length, smoke, block, roofView,
    doors: allDoors, doorIcons: icons, roofImages: houses.reduce((n, h) => n + h.roofs.length, 0), roofedHouses: roofed.length, cutSize, roofCuts, viewers: viewers.map(t => ({ level: meta(t).up?.level ?? 1, range: Number(meta(t).range) || 0 })),
    tokenAt: mine[0] ? [Math.round(mine[0].position.x), Math.round(mine[0].position.y)] : null,
    nearestWallInSquares: mine[0] && segs.length ? +(Math.min(...segs.map(s => segDist(mine[0].position, s))) / dpi).toFixed(2) : null };
  const text = JSON.stringify(info);
  if (!live && text !== lastDebug) { lastDebug = text; await OBR.player.setMetadata({ [NS + "/debug"]: { at: new Date().toLocaleTimeString(), ...info } }); }
}

// ปุ่มประตู/บันได (เฉพาะเครื่องนี้): ประตู = อยู่กลางประตู, บันได = เกาะข้างโทเคน
const levelIcon = l => new URL(`./btn/${l >= -9 && l <= 30 ? "f" + l : "up"}.svg`, location.href).href;
async function buttons(items, mine, dpi, isGM, allLevel, doorSeen) {
  const want = new Map(), spots = [];
  const add = (key, url, size, offset, at, data, parent) => {
    let b = buildImage({ url, width: 100, height: 100, mime: "image/svg+xml" }, { dpi: 100 * dpi / size, offset })
      .position(at).layer("NOTE").zIndex(Date.now()).disableAutoZIndex(true).locked(false)
      .metadata({ [NS]: { button: data, key } });
    if (parent) b = b.attachedTo(parent).disableAttachmentBehavior(["ROTATION", "SCALE", "LOCKED", "COPY"]);
    want.set(key, b.build());
    spots.push({ x: at.x + (50 - offset.x) / 100 * size, y: at.y + (50 - offset.y) / 100 * size, r: size / 2, data });
  };
  const door = (i, seg, token, far) => {
    const name = isGM && meta(i).locked ? "lock" : (meta(i).open ? "close" : "open") + (far ? "-far" : "");
    const url = new URL(`./btn/${name}.svg?v=35`, location.href).href;
    const at = along(seg[0], seg[1], 0.5), size = Math.round(dpi * 0.55);
    add(`${i.id}-${meta(i).locked ? "L" : ""}${url}-${size}-${Math.round(at.x)},${Math.round(at.y)}`, url, size, { x: 50, y: 50 }, at, token ? { token, target: i.id, door: true } : { gm: true, main: true, act: meta(i).locked ? "lock" : undefined, target: i.id, door: true });
    if (token || meta(i).locked) return;   // ล็อกอยู่: ไอคอนประตูเป็นแม่กุญแจแล้ว กดเพื่อปลดล็อก
    const lockUrl = new URL(`./btn/${meta(i).locked ? "lock" : "unlock"}.svg`, location.href).href;
    add(`${i.id}-${lockUrl}-${size}-${Math.round(at.x)},${Math.round(at.y)}`, lockUrl, size, { x: -55, y: 50 }, at, { gm: true, act: "lock", target: i.id, door: true });
  };
  // DM เปิด "เห็นไอคอนประตูทั้งหมด"
  if (allLevel !== null) for (const i of items.filter(i => meta(i).wall === "door" && meta(i).level === allLevel))
    for (const seg of edges(points(i)).slice(0, 1)) door(i, seg);
  const ft = ftMemo ||= (await OBR.scene.grid.getScale()).parsed?.multiplier || 5;
  const found = new Map();   // ประตูละหนึ่งไอคอน ถ้ามีโทเคนอยู่ใกล้ให้ใช้ตัวนั้น
  for (const t of mine) {
    const lv = meta(t).up?.level ?? 1;
    for (const i of items.filter(i => meta(i).wall === "door" && meta(i).level === lv)) {
      // ในระยะ 5 ft และไม่มีกำแพงขวาง = ไอคอนเข้ม, เห็นได้แต่ไกลกว่านั้น = จาง
      const near = edges(points(i)).find(s => inReach(t, s, dpi, ft) && doorSeen(t, s, reachFor(t, dpi, ft)));
      const seg = near || edges(points(i)).find(s => doorSeen(t, s));
      if (!seg) continue;
      const far = !isGM && !near, old = found.get(i.id);
      if (!old || (old.far && !far)) found.set(i.id, { i, seg, token: t.id, far });
    }
    const stairs = items.filter(s => meta(s).to && !meta(s).auto && meta(s).level === lv && Math.hypot(t.position.x - stairAt(s).x, t.position.y - stairAt(s).y) < dpi * 0.6);
    if (!stairs.length) continue;
    // คิดขนาดจากตัวโทเคนเอง ไม่ต้องถาม Owlbear ทุกเฟรม
    const width = t.image.width * Math.abs(t.scale.x) / t.grid.dpi * dpi;
    const size = Math.round(width * 0.55), at = { x: t.position.x + width / 2 + size * 0.1, y: t.position.y };
    stairs.forEach((s, k) => {
      const url = levelIcon(meta(s).to.level);
      add(`${t.id}-${s.id}-${url}-${size}`, url, size, { x: -110 * k, y: 50 }, at, { token: t.id, target: s.id }, t.id);
    });
  }
  for (const d of found.values()) door(d.i, d.seg, d.token, d.far);
  hits = spots;
  const have = (walk?.pos || remotes.size) && shownButtons ? shownButtons : await OBR.scene.local.getItems(i => meta(i).button);
  const old = new Set(have.map(i => meta(i).key));
  const fresh = [...want.values()].filter(i => !old.has(meta(i).key)), drop = have.filter(i => !want.has(meta(i).key)).map(i => i.id);
  if (fresh.length) await OBR.scene.local.addItems(fresh);
  if (drop.length) await OBR.scene.local.deleteItems(drop);
  shownButtons = [...have.filter(i => want.has(meta(i).key)), ...fresh].map(i => ({ id: i.id, metadata: i.metadata }));
  return [...want.values()].filter(i => meta(i).button.gm && meta(i).button.main).length;
}

// เอื้อมถึง 5 ft นับจากขอบช่องที่โทเคนยืน
const reachFor = (t, dpi, ft) => (cellsOf(t) / 2 + 5 / ft) * dpi + 1;
const inReach = (t, seg, dpi, ft) => segDist(t.position, seg) <= reachFor(t, dpi, ft);
let pressed = 0;
async function press({ token, target, act }) {
  if (Date.now() - pressed < 500) return;   // กันกดซ้อนสองทาง
  pressed = Date.now();
  const [s] = await OBR.scene.items.getItems([target]);
  if (!s) return;
  if (act === "lock") return toggleLock(target);
  const to = meta(s).to;
  if (!to && (await OBR.player.getRole()) !== "GM") {
    const [t] = await OBR.scene.items.getItems([token]);
    const [dpi, scale] = await Promise.all([OBR.scene.grid.getDpi(), OBR.scene.grid.getScale()]);
    if (!t || !edges(points(s)).some(e => inReach(t, e, dpi, scale.parsed?.multiplier || 5))) return void OBR.notification.show("ต้องเดินเข้าไปใกล้ประตูก่อน", "WARNING");
  }
  if (to) {
    walked.add(token);   // วาร์ปด้วยปุ่มบันได ไม่ให้ตัวกันกำแพง/หน้าต่างดึงกลับ
    await OBR.scene.items.updateItems([token], l => l.forEach(i => { setFloor(i, to.house, to.level); i.position = { x: to.x, y: to.y }; }));
  } else await useDoor(s);
}
async function toggleLock(id) {
  let locked;
  await OBR.scene.items.updateItems([id], l => l.forEach(i => { locked = !meta(i).locked; i.metadata[NS] = { ...meta(i), locked, open: locked ? false : meta(i).open }; }));
  OBR.notification.show(locked ? "ล็อกประตูแล้ว" : "ปลดล็อกประตูแล้ว");
}
// ประตูล็อก: เปิดไม่ได้จนกว่า DM จะปลดล็อก
async function useDoor(door) {
  if (meta(door).locked) {
    const gm = (await OBR.player.getRole()) === "GM";
    OBR.notification.show(gm ? "ประตูล็อกอยู่ (คลิกขวาที่ไอคอน หรือ Shift+คลิก เพื่อปลดล็อก)" : "ประตูล็อกอยู่", "WARNING");
    if (!gm) OBR.broadcast.sendMessage(LOCKED, { name: await OBR.player.getName(), level: meta(door).level }).catch(console.warn);
    return null;
  }
  const open = !meta(door).open;
  await OBR.scene.items.updateItems([door.id], l => l.forEach(i => { i.metadata[NS] = { ...meta(i), open }; }));
  return open;
}
// ลากตัวจับเสร็จ -> ย้ายโทเคนตัวจริงไปที่เดียวกัน
async function dropGrips(locals) {
  const moved = locals.filter(i => !stuck.has(i.id) && meta(i).grip && meta(i).home && Math.hypot(i.position.x - meta(i).home.x, i.position.y - meta(i).home.y) > 0.5);
  if (!moved.length) return;
  const to = new Map(moved.map(i => [meta(i).grip, { ...i.position }]));
  await OBR.scene.items.updateItems([...to.keys()], l => l.forEach(i => { i.position = to.get(i.id); }));
  await OBR.scene.local.updateItems(moved.map(i => i.id), l => l.forEach(i => { i.metadata[NS] = { ...meta(i), home: { ...i.position } }; }));
}

// แตะปุ่มด้วยเครื่องมือย้าย = ปุ่มถูกเลือก -> ทำงานแล้วเลิกเลือก
async function pressSelected(selection) {
  if (!selection?.length) return;
  const [hit] = await OBR.scene.local.getItems(i => selection.includes(i.id) && !!meta(i).button);
  if (!hit) return;
  // โหมดเดินรับคลิกซ้ายเอง การเลือกปุ่มในโหมดนี้คือคลิกขวาเพื่อเปิดเมนู
  if ((await OBR.tool.getActiveToolMode()) === WALK + "/move") return;
  await OBR.player.deselect([hit.id]);
  await press(meta(hit).button);
}

// หลังโทเคนย้าย: สร้างแสงใหม่ตรงตำแหน่งจริง
// การเลื่อนแสงเดิมซ้อนกับการเกาะโทเคนของ Owlbear ทำให้ภาพวงแสงเยื้องได้ แม้ข้อมูลตำแหน่งจะถูก
let settleTimers = [];
const lampAt = new Map();   // id โทเคน -> ตำแหน่งที่สร้างแสงไว้ล่าสุด
function settleSoon() {
  settleTimers.forEach(clearTimeout);
  settleTimers = [150, 600].map(ms => setTimeout(() => settleLamps().catch(console.warn), ms));
}
async function settleLamps() {
  if (walk?.pos || remotes.size || !(await OBR.scene.isReady())) return;
  if (running || timer) return settleSoon();
  running = true;   // กันไม่ให้ render เพิ่ม/ลบแสงชนกัน
  try {
    const lamps = await OBR.scene.local.getItems(i => !!meta(i).lamp);
    if (!lamps.length) return;
    const tokens = new Map((await OBR.scene.items.getItems(lamps.map(l => meta(l).lamp))).map(t => [t.id, t.position]));
    const spot = p => `${Math.round(p.x)},${Math.round(p.y)}`;
    const off = l => { const p = tokens.get(meta(l).lamp); return Math.hypot(l.position.x - p.x, l.position.y - p.y) > 1; };
    const moved = l => lampAt.has(meta(l).lamp) && lampAt.get(meta(l).lamp) !== spot(tokens.get(meta(l).lamp));
    const known = lamps.filter(l => tokens.has(meta(l).lamp));
    // แสงที่อยู่ตรงโทเคนแล้ว (หลังลาก) แค่เกาะกลับ ไม่สร้างดวงซ้อน เงาจะได้ไม่กระตุก
    const loose = known.filter(l => !l.attachedTo && !off(l));
    const stale = known.filter(l => off(l) || (l.attachedTo && moved(l)));
    for (const l of known) if (!stale.includes(l)) lampAt.set(meta(l).lamp, spot(tokens.get(meta(l).lamp)));
    if (loose.length) await OBR.scene.local.updateItems(loose.map(l => l.id), list => list.forEach(l => { l.attachedTo = meta(l).on; }));
    if (!stale.length) return;
    // เพิ่มดวงใหม่ก่อนค่อยลบดวงเก่า จอจะได้ไม่มืดวาบ
    await OBR.scene.local.addItems(stale.map(l => ({ ...l, id: `hf-${crypto.randomUUID()}`, attachedTo: meta(l).on, position: { ...tokens.get(meta(l).lamp) } })));
    await OBR.scene.local.deleteItems(stale.map(l => l.id));
    for (const l of stale) lampAt.set(meta(l).lamp, spot(tokens.get(meta(l).lamp)));
    drawn = null; held.clear(); lastSig = ""; again = true;
  } finally { running = false; if (again) update(); }
}

let timer = null, lastRun = 0;
function update() {
  if (running) { again = true; return; }
  if (timer) return;
  // ระหว่างลาก คำนวณทั้งฉากให้ห่างขึ้น (แสงกับโทเคนเลื่อนแยกอยู่แล้ว) เครื่องช้ายิ่งเว้นนาน
  const gap = walk?.pos ? Math.min(600, Math.max(200, cost * 3)) : remotes.size ? 33 : 40;   // ระหว่างลากอัปเดตถี่ขึ้น
  // เครื่องช้า: เว้นช่วงตามเวลาที่ใช้จริง ให้มีจังหวะรับเมาส์และส่งตำแหน่งโทเคน
  timer = setTimeout(run, Math.max(0, lastRun + gap - Date.now()));
}
async function run() {
  timer = null; running = true; again = false;
  const t0 = performance.now();
  try { await render(); lastError = ""; }
  catch (e) {
    drawn = shownButtons = null; console.error(e); lastDebug = "";
    OBR.player.setMetadata({ [NS + "/debug"]: { error: String(e.message || JSON.stringify(e)) } });
    const text = e.message || JSON.stringify(e);
    if (text !== lastError) OBR.notification.show("House Floors: " + text, "ERROR");
    lastError = text;
  } finally { running = false; cost = performance.now() - t0; lastRun = Date.now(); if (again || (tweening && remotes.size)) update(); }
}

// ───────── เครื่องมือของ DM ─────────
// คลิกขวาที่เส้น/รูปที่วาดด้วย Owlbear -> แปลงเป็นกำแพง
async function convert(list) {
  const made = [], done = [];
  for (const i of list) {
    const p = ["SHAPE", "LINE", "CURVE"].includes(i.type) ? points(i) : [];
    if (p.length < 2) continue;
    const closed = i.type === "SHAPE" || !!i.style?.closed;
    const c = buildCurve().points(closed ? p.slice(0, -1) : p).tension(0).closed(closed).fillOpacity(0)
      .strokeColor(COLORS.wall).strokeWidth(8).layer("DRAWING").locked(false).metadata({ [NS]: { wall: "wall", level, ...topNow(level, "wall") } }).build();
    c.visible = false;
    made.push(c); done.push(i.id);
  }
  if (!made.length) return void OBR.notification.show("แปลงได้เฉพาะเส้นและรูปทรง (เส้นพู่กันยังไม่ได้)", "WARNING");
  await OBR.scene.items.addItems(made);
  await OBR.scene.items.deleteItems(done);
  await OBR.player.select(made.map(i => i.id));
  OBR.notification.show(`แปลงเป็นกำแพง ${made.length} ชิ้น (${levelName(level)})`);
}
// คลิกขวาที่ไอคอนประตู = เมนูล็อก/ปลดล็อก
const createLockMenu = () => OBR.contextMenu.create({ id: NS + "/button-lock",
  icons: [{ icon: icon("ctx-lock"), label: "ล็อก / ปลดล็อกประตู", filter: { roles: ["GM"], every: [{ key: ["metadata", NS, "button", "door"], value: true }] } }],
  onClick: c => (async () => { for (const id of new Set(c.items.map(i => meta(i).button.target))) await toggleLock(id); await OBR.player.deselect(c.items.map(i => i.id)); })().catch(console.error) });
const createMenu = () => OBR.contextMenu.create({ id: NS + "/convert",
  icons: [{ icon: icon("wall"), label: "แปลงเป็นกำแพง", filter: { roles: ["GM"], every: [{ key: "layer", value: "DRAWING" }, { key: ["metadata", NS], value: undefined }] } }],
  onClick: context => convert(context.items).catch(e => OBR.notification.show("แปลงไม่สำเร็จ: " + (e.message || JSON.stringify(e)), "ERROR")) });
const TOOL = NS + "/tool";
async function createLineMenus() {
  const f = (key, value, operator = "==") => ({ key: ["metadata", NS, key], value, operator });
  const lines = [f("wall", undefined, "!="), f("wall", "house", "!="), f("wall", "hole", "!="), f("wall", "area", "!="), f("wall", "gap", "!=")];
  const add = (id, svg, states, fn) => OBR.contextMenu.create({ id: `${NS}/line-${id}`,
    icons: states.map(([label, ...more]) => ({ icon: icon(svg), label, filter: { roles: ["GM"], every: [...lines, ...more] } })),
    onClick: c => OBR.scene.items.updateItems(c.items.map(i => i.id), l => l.forEach(i => {
      const d = { ...meta(i) };
      fn(d);
      for (const k of Object.keys(d)) if (!d[k] && k !== "level") delete d[k];
      i.metadata[NS] = d;
      i.style.strokeColor = COLORS[d.win ? "window" : d.wall] || i.style.strokeColor;
    })).catch(e => OBR.notification.show(e.message || JSON.stringify(e), "ERROR")) });
  const door = f("wall", "door");
  await add("one", "wall", [["เป็นบังด้านเดียว", f("one", undefined)], ["สลับด้านที่บัง", f("one", 1)], ["กลับเป็นบังสองด้าน", f("one", -1)]], d => { d.one = !d.one ? 1 : d.one === 1 ? -1 : 0; });
  await add("pass", "polywall", [["เดินผ่านได้", f("pass", true, "!=")], ["เดินผ่านไม่ได้", f("pass", true)]], d => { d.pass = !d.pass; });
  await add("win", "window", [["ทำเป็นหน้าต่าง", f("win", true, "!="), f("wall", "window", "!=")], ["เลิกเป็นหน้าต่าง"]], d => { d.win = !(d.win || d.wall === "window"); if (d.wall === "window") d.wall = "wall"; });
  await add("door", "door", [["ทำเป็นประตู", f("wall", "door", "!=")], ["เลิกเป็นประตู"]], d => { if (d.wall === "window") d.win = true; d.wall = d.wall === "door" ? "wall" : "door"; d.open = d.locked = false; });
  await add("sight", "erase", [["ปิดเส้นบังสายตา", f("noSight", true, "!=")], ["เปิดเส้นบังสายตา"]], d => { d.noSight = !d.noSight; });
  await add("open", "ctx-door", [["เปิดประตู", door, f("open", true, "!=")], ["ปิดประตู", door]], d => { d.open = !d.open; d.locked = false; });
  await add("lock", "ctx-lock", [["ล็อกประตู", door, f("locked", true, "!=")], ["ปลดล็อกประตู", door]], d => { d.locked = !d.locked; if (d.locked) d.open = false; });
  await OBR.contextMenu.create({ id: NS + "/prop-floor",
    icons: [{ icon: icon("stairs"), label: "ย้ายมาชั้นที่กำลังดู", filter: { roles: ["GM"], every: ["floor", "roof", "wall", "to"].map(k => f(k, undefined)), some: PROPS.map(value => ({ key: "layer", value, coordinator: "||" })) } }],
    onClick: c => OBR.scene.items.updateItems(c.items.map(i => i.id), l => l.forEach(i => putProp(i, level))) });
}
const COLORS = { house: "#e5484d", wall: "#f5a524", window: "#3b9eff", door: "#46a758", hole: "#ab4aba", area: "#12a594" };
const KIND_NAME = { house: "กรอบบ้าน", wall: "กำแพง", window: "หน้าต่าง", door: "ประตู", hole: "รูพื้น", area: "พื้นที่ชั้น" };
const levelName = l => l < 0 ? "ใต้ดิน " + -l : "ชั้น " + l;
const isRect = kind => kind === "house" || kind === "hole";
const icon = name => new URL(`./${name}.svg`, location.href).href;
const marks = () => OBR.scene.items.getItems(i => meta(i).wall);
const onThisFloor = i => meta(i).level === 0 || reachesLv(i, level);

// ดูดเข้ามุมช่องของกริดตามตำแหน่งกริดจริง (ปิดได้ที่แผง)
async function gridSnapper() {
  const [dpi, o] = await Promise.all([OBR.scene.grid.getDpi(), OBR.scene.grid.snapPosition({ x: 0, y: 0 }, 1, true, false)]);
  const axis = (v, base) => { const g = base + Math.round((v - base) / dpi) * dpi; return snapOn && Math.abs(v - g) < dpi * 0.15 ? g : v; };
  return p => ({ x: axis(p.x, o.x), y: axis(p.y, o.y) });
}
async function nearest(p, filter) {
  let best = null;
  for (const item of (await marks()).filter(filter))
    for (const seg of edges(points(item))) {
      const d = segDist(p, seg);
      if (!best || d < best.d) best = { item, seg, d };
    }
  return best;
}
// เกือบตรง (แนวนอน/ตั้ง/ทแยง 45°) = ดัดให้ตรง
function straighten(a, p) {
  if (!snapOn) return p;
  const dx = p.x - a.x, dy = p.y - a.y, ang = Math.atan2(dy, dx), to = Math.round(ang / (Math.PI / 4)) * (Math.PI / 4);
  if (Math.abs(ang - to) > 7 * Math.PI / 180) return p;
  const c = Math.round(Math.cos(to) * 1e6) / 1e6, s = Math.round(Math.sin(to) * 1e6) / 1e6;
  const len = (dx * c + dy * s) / (c * c + s * s);
  return { x: a.x + c * len, y: a.y + s * len };
}
// มุม/ปลายกำแพงเดิมที่อยู่ใกล้ ให้ต่อกันสนิท
const cornerAt = (p, segs, max) => { const q = segs.flat().filter(v => Math.hypot(p.x - v.x, p.y - v.y) < max)
  .sort((a, b) => Math.hypot(p.x - a.x, p.y - a.y) - Math.hypot(p.x - b.x, p.y - b.y))[0]; return q && { x: q.x, y: q.y }; };
const ptsFor = (kind, a, b) => isRect(kind) ? [{ ...a }, { x: b.x, y: a.y }, { ...b }, { x: a.x, y: b.y }] : [{ ...a }, { ...b }];
// ของที่ต้องแก้ไขภายหลังทั้งหมดใช้ชนิด CURVE เพราะ Owlbear ปฏิเสธการอัปเดตเส้น LINE
function shape(kind, a, b) {
  return buildCurve().points(ptsFor(kind, a, b)).tension(0).closed(isRect(kind)).fillOpacity(0)
    .strokeColor(COLORS[kind]).strokeWidth(8).layer("DRAWING").locked(false)
    .metadata({ [NS]: { wall: kind, level: kind === "house" ? 0 : level, ...topNow(level, kind) } }).build();
}
const stairAt = s => meta(s).at || s.position; // รุ่นเก่าเก็บจุดบันไดไว้ที่ position
const circlePts = (c, r) => [...Array(12)].map((_, i) => ({ x: c.x + Math.cos(i * Math.PI / 6) * r, y: c.y + Math.sin(i * Math.PI / 6) * r }));
async function toggleDoor(p) {
  const n = await nearest(p, i => meta(i).wall === "door" && meta(i).level === level);
  if (!n || n.d > (await OBR.scene.grid.getDpi()) * 0.5)
    return void OBR.notification.show(`ไม่เจอประตูตรงนี้ (กำลังแก้ ${levelName(level)})`, "WARNING");
  const open = await useDoor(n.item);
  if (open !== null) OBR.notification.show(open ? "เปิดประตู" : "ปิดประตู");
}
// แถบบอกชั้น/โหมดมุมจอ ขณะเปิดเครื่องมือ
async function hud() {
  if ((await OBR.tool.getActiveTool()) !== TOOL) return OBR.popover.close(NS + "/hud");
  await OBR.popover.open({ id: NS + "/hud", width: 460, height: 44, hidePaper: true, disableClickAway: true,
    anchorReference: "POSITION", anchorPosition: { left: Math.round((await OBR.viewport.getWidth()) / 2), top: 64 },
    anchorOrigin: { horizontal: "CENTER", vertical: "TOP" }, transformOrigin: { horizontal: "CENTER", vertical: "TOP" },
    url: new URL("./index.html?hud=1", location.href).href });
}


const WALK = NS + "/walk", MOVE = "rodeo.owlbear.tool/move";
// เดินเรียลไทม์เป็นค่าเริ่มต้นของเครื่องมือย้าย (Owlbear ให้รับตำแหน่งระหว่างลากได้ผ่านโหมดเท่านั้น)
async function createWalkTool() {
  const begin = async (d, e) => {
    if (e.transformer) return;
    if (!e.target) {   // ที่ว่างนอกรูป: เริ่มเลื่อนกล้องทันที ไม่ต้องรอข้อมูลทั้งฉาก
      const at = e.pointerPosition;
      const [view, scale, toks, dpi] = await Promise.all([OBR.viewport.getPosition(), OBR.viewport.getScale(), OBR.scene.items.getItems(isToken), OBR.scene.grid.getDpi()]);
      if (!toks.some(i => Math.hypot(at.x - i.position.x, at.y - i.position.y) < cellsOf(i) * dpi / 2)) {
        d.pan = { view, now: view, scale, screen: { x: at.x * scale + view.x, y: at.y * scale + view.y }, busy: false };
        return;
      }
    }
    let items, role, me, pm, sm, dpi, sel;
    if (frame) [items, role, me, pm, sm, dpi, , sel] = frame;
    else [items, role, me, dpi, sm, pm, sel] = await Promise.all([OBR.scene.items.getItems(), OBR.player.getRole(), OBR.player.getId(),
      OBR.scene.grid.getDpi(), OBR.scene.getMetadata(), OBR.player.getMetadata(), OBR.player.getSelection()]);
    const gripOf = id => drawn?.find(i => i.id === id)?.metadata[NS]?.grip;
    const hitId = e.target?.metadata?.[NS]?.grip || e.target?.id;
    const at = e.pointerPosition;
    const t = items.find(i => i.id === hitId && isToken(i))
      || items.filter(i => isToken(i) && Math.hypot(at.x - i.position.x, at.y - i.position.y) < cellsOf(i) * dpi / 2).sort((a, b) => b.zIndex - a.zIndex)[0];
    if (!t) {   // ลากที่ว่าง (ไม่มีรูปใต้เมาส์): Owlbear ส่งมาที่โหมดนี้ จึงต้องเลื่อนกล้องเอง
      const [view, scale] = await Promise.all([OBR.viewport.getPosition(), OBR.viewport.getScale()]);
      d.pan = { view, now: view, scale, screen: { x: at.x * scale + view.x, y: at.y * scale + view.y }, busy: false };
      return;
    }
    if (role !== "GM" && ((meta(t).owner || t.createdUserId) !== me || t.locked)) return;
    // ลากตัวที่อยู่ในกลุ่มที่เลือก = ย้ายทั้งกลุ่ม
    const picked = (sel || []).map(id => gripOf(id) || id);
    const group = picked.includes(t.id) ? [t, ...items.filter(i => i.id !== t.id && picked.includes(i.id) && isToken(i)
      && (role === "GM" || ((meta(i).owner || i.createdUserId) === me && !i.locked)))] : [t];
    Object.assign(d, { id: t.id, dpi, cells: cellsOf(t), start: { ...t.position }, from: at, pos: { ...t.position },
      group: group.map(i => ({ id: i.id, start: { ...i.position }, lv: meta(i).up?.level ?? 1, walls: [] })),
      traps: items.filter(s => meta(s).auto && meta(s).to) });
    // โหมดนี้ย้ายโทเคนเอง จึงต้องกันกำแพงเอง
    if ((role !== "GM" || sm[NS]?.blockGM) && sm[NS]?.block !== false) {
      const marks = items.filter(i => meta(i).wall);
      group.forEach((i, k) => { d.group[k].walls = walkBlock(wallSegs(marks, meta(i).up?.level ?? 1, dpi)); });
    }
    await releasing;
    await stick(group.map(i => i.id)).catch(console.warn);
    await unhook(group.map(i => i.id)).catch(console.warn);
    d.items = group;
    [d.update, d.stop] = await OBR.interaction.startItemInteraction(group);
    d.since = Date.now();
    if (walk === d) watchGrips(false);
  };
  // a, b = ตำแหน่งของตัวที่จับ ตัวอื่นในกลุ่มขยับเท่ากัน ติดกำแพงตัวเดียว = หยุดทั้งกลุ่ม
  const shift = (d, m, p) => ({ x: m.start.x + p.x - d.start.x, y: m.start.y + p.y - d.start.y });
  const free = (d, a, b) => d.group.every(m => !m.walls.some(s => crosses(shift(d, m, a), shift(d, m, b), s)
    || (segDist(shift(d, m, b), s) < d.dpi * 0.03 && segDist(shift(d, m, a), s) >= d.dpi * 0.03)));
  const place = (d, p) => list => list.forEach(i => { const m = d.group.find(g => g.id === i.id); if (m) i.position = shift(d, m, p); });
  // เส้นทางลากช่วงนี้โดนหลุม/วาร์ปไหม (ตัวที่ยืนบนหลุมอยู่แล้วไม่นับ)
  const sprung = (d, a, b) => {
    let best = null;
    for (const m of d.group) {
      const from = shift(d, m, a), to = shift(d, m, b);
      for (const s of d.traps) {
        const c = stairAt(s), dist = Math.hypot(from.x - c.x, from.y - c.y);
        if (meta(s).level !== m.lv || dist < d.dpi * 0.5 || segDist(c, [from, to]) >= d.dpi * 0.5) continue;
        if (!best || dist < best.dist) best = { m, s, c, dist };
      }
    }
    return best;
  };
  const spring = async (d, { m, s, c }) => {
    const at = { x: d.start.x + c.x - m.start.x, y: d.start.y + c.y - m.start.y }, dest = meta(s).to;
    d.update(place(d, at));
    d.pos = null;
    try {
      await OBR.scene.items.updateItems(d.group.map(g => g.id), list => list.forEach(i => {
        const g = d.group.find(x => x.id === i.id), fell = i.id === m.id;
        if (fell) { setFloor(i, dest.house, dest.level); i.position = { x: dest.x, y: dest.y }; }
        else i.position = shift(d, g, at);
        seen.set(i.id, { x: i.position.x, y: i.position.y, lv: fell ? dest.level : g.lv });
      }));
      OBR.notification.show(dest.level < m.lv ? `ร่วงลงไป${levelName(dest.level)}!` : dest.level > m.lv ? `ถูกส่งขึ้น${levelName(dest.level)}!` : "ถูกวาร์ป!");
    } finally { d.stop(); await release(); if (walk === d) walk = null; watchGrips(true); share({ end: d.group.map(g => g.id) }); lastSig = ""; update(); settleSoon(); }
  };
  // ดูดด้วยค่า snapping ของ Owlbear เอง (ไม่ส่งความไว = ใช้ค่าที่ผู้ใช้ตั้งไว้) เหมือนย้ายปกติ
  const snapped = (d, p) => {
    if (!snapOn) return p;
    const odd = Math.round(d.cells) % 2 === 1;
    return OBR.scene.grid.snapPosition(p, undefined, !odd, odd);
  };
  // ส่งตำแหน่งให้ Owlbear ไม่เกินราว 30 ครั้ง/วินาที ข้อความไม่กองจนหน่วง จุดล่าสุดถูกส่งเสมอ
  // Owlbear ไม่คำนวณหมอกใหม่ให้ดีเมื่อแค่เลื่อนแสงเดิม จึงสร้างดวงใหม่ทุกครึ่งช่อง (แบบเดียวกับตอนวาง)
  const relight = async (d, at) => {
    if (d.lighting || running) {
      d.retry ??= setTimeout(() => { d.retry = null; if (!d.dead && d.pos) relight(d, d.pos); }, 60);
      return;
    }
    if (d.litAt && Math.hypot(at.x - d.litAt.x, at.y - d.litAt.y) < d.dpi / 2) return;
    d.lighting = running = true;
    try {
      const ids = d.group.map(m => m.id);
      const old = await OBR.scene.local.getItems(i => ids.includes(meta(i).lamp));
      if (!old.length || d.dead) return;
      const next = old.map(l => ({ ...l, id: `hf-${crypto.randomUUID()}`, attachedTo: undefined,
        position: shift(d, d.group.find(m => m.id === meta(l).lamp), at) }));
      await OBR.scene.local.addItems(next);
      await OBR.scene.local.deleteItems(old.map(l => l.id));
      if (drawn) drawn = drawn.map(i => next[old.findIndex(o => o.id === i.id)] || i);
      held.clear(); d.litAt = { ...at };
    } catch (e) { console.warn(e); }
    finally { d.lighting = running = false; if (again) update(); }
  };
  const send = d => {
    if (d.timer) return;
    d.timer = setTimeout(() => {
      d.timer = null;
      if (d.dead || d.sprung || !d.pos) return;
      d.sent = Date.now();
      d.update(place(d, d.pos));
      carry(new Map(d.group.map(m => [m.id, shift(d, m, d.pos)]))).then(() => d.dead || !d.pos ? null : relight(d, d.pos));
    }, Math.max(0, 33 - (Date.now() - (d.sent || 0))));
  };
  const step = async (d, p) => {
    const raw = { x: d.start.x + p.x - d.from.x, y: d.start.y + p.y - d.from.y };
    const next = raw;   // ตามเมาส์ทันที ไม่รอถาม Owlbear ทุกจังหวะ
    if (d.dead) return;
    // ชนกำแพงให้ไถลไปตามแนว ไม่ค้างอยู่กับที่
    const to = [next, { x: next.x, y: d.pos.y }, { x: d.pos.x, y: next.y }].find(q => free(d, d.pos, q));
    if (!to) return;
    const trap = sprung(d, d.pos, to);
    if (trap) { d.sprung = true; spring(d, trap).catch(console.error); return; }
    if (Date.now() - d.since > 25000) {
      d.stop();
      [d.update, d.stop] = await OBR.interaction.startItemInteraction(d.items.map(i => ({ ...i, position: shift(d, d.group.find(m => m.id === i.id), d.pos) })));
      d.since = Date.now();
    }
    d.pos = to;
    send(d);
    if (Date.now() - sentAt > 80) { sentAt = Date.now(); share({ moves: d.group.map(m => ({ id: m.id, pos: shift(d, m, to) })) }); }
    const cell = `${Math.round(to.x * 2 / d.dpi)},${Math.round(to.y * 2 / d.dpi)}`;
    if (cell !== d.cell) { d.cell = cell; update(); }
    clearTimeout(d.idle); d.idle = setTimeout(update, 120);
  };
  // คำนวณทีละจุด ใช้ตำแหน่งเมาส์ล่าสุดเสมอ จะได้ไม่สลับลำดับกัน / คืน true = โดนหลุม การลากจบแล้ว
  const move = (d, p) => {
    d.next = p;
    return d.moving ||= (async () => {
      try {
        while (d.next && !d.sprung && !d.dead) { const q = d.next; d.next = null; await step(d, q); }
      } finally { d.moving = null; }
      return !!d.sprung;
    })();
  };
  // ส่งคำสั่งเลื่อนทีละครั้ง จะได้แปลงพิกัดด้วยตำแหน่งกล้องที่มีผลแล้ว ภาพไม่สั่น
  const pan = async (d, p) => {
    const g = d.pan;
    if (g.busy) return;
    g.busy = true;
    const next = { x: g.view.x + p.x * g.scale + g.now.x - g.screen.x, y: g.view.y + p.y * g.scale + g.now.y - g.screen.y };
    try { await OBR.viewport.setPosition(next); g.now = next; } finally { g.busy = false; }
  };
  await OBR.tool.createMode({ id: WALK + "/move", icons: [{ icon: icon("move"), label: "ย้าย (เรียลไทม์)", filter: { activeTools: [MOVE] } }],
    cursors: [{ cursor: "default" }],
    // ตรง filter = ลากแบบปกติของ Owlbear (ของที่ไม่ใช่โทเคนและไม่ใช่ตัวจับ)
    preventDrag: { target: [
      { key: "layer", value: "CHARACTER", operator: "!=", coordinator: "&&" }, { key: ["metadata", NS, "grip"], value: undefined, coordinator: "||" },
      { key: "type", value: "IMAGE", operator: "!=", coordinator: "&&" }, { key: ["metadata", NS, "grip"], value: undefined }] },
    onToolDragStart: (_, e) => { const d = walk = {}; watchGrips(true); held.clear(); d.ready = begin(d, e).then(() => { if (walk !== d || !d.last) return; if (d.pan) return pan(d, d.last); if (d.update) move(d, d.last); }).catch(console.error); },
    onToolDragMove: (_, e) => { if (!walk) return; walk.last = e.pointerPosition; if (walk.pan) return void pan(walk, walk.last).catch(console.warn); if (walk.update) move(walk, walk.last); },
    onToolDragEnd: async (_, e) => {
      const d = walk;
      if (!d) return;
      await d.ready;
      if (!d.update) { if (walk === d) walk = null; return; }
      if (await move(d, e.pointerPosition)) return;
      clearTimeout(d.timer);
      try {
        const near = await snapped(d, d.pos), end = free(d, d.pos, near) ? near : d.pos;   // ดูดเข้ากริดตอนปล่อย
        d.pos = end;
        d.update(place(d, end));
        await carry(new Map(d.group.map(m => [m.id, shift(d, m, end)])));
        if (end.x !== d.start.x || end.y !== d.start.y) d.group.forEach(m => walked.add(m.id));
        // บันทึกตำแหน่งก่อนจบการลาก โทเคนจะได้ไม่เด้งกลับที่เดิมชั่วขณะ
        try { await OBR.scene.items.updateItems(d.group.map(m => m.id), place(d, end)); }
        finally { d.stop(); }
      } finally { await release(); if (walk === d) walk = null; watchGrips(true); share({ end: d.group.map(m => m.id) }); lastSig = ""; update(); settleSoon(); }
    },
    onToolDragCancel: async () => { const d = walk; await d?.ready; if (d?.sprung) return; if (d) { d.dead = true; clearTimeout(d.timer); } d?.stop?.(); await release(); if (walk === d) walk = null; watchGrips(true); if (d?.group) share({ end: d.group.map(m => m.id) }); lastSig = ""; update(); settleSoon(); },
    onToolClick: (_, e) => {
      const p = e.pointerPosition, hit = hits.find(h => Math.hypot(p.x - h.x, p.y - h.y) <= h.r);
      if (!hit && e.target?.metadata?.[NS]?.grip) return true;   // คลิกตัวจับ = เลือกตามปกติ
      // โทเคนชั้นอื่นตัวจริงเกือบใส Owlbear อาจไม่นับว่าคลิกโดน จึงหาจากตำแหน่งแล้วเลือกให้เอง
      if (!hit && !isToken(e.target)) return pickHidden(p, e.shiftKey).then(found => {
        if (!found) clickDoor(p, e).catch(console.error);
        return !found;
      }).catch(err => { console.error(err); return true; });
      (async () => {
        const gm = (await OBR.player.getRole()) === "GM";
        if (hit) {
          await (gm && e.shiftKey && hit.data.door ? toggleLock(hit.data.target) : press(hit.data));
          if (e.target) await OBR.player.deselect([e.target.id]);
        }
      })().catch(console.error);
      return !hit;   // ไม่ใช่ปุ่ม = เลือกของตามปกติ
    },
  });
}

async function pickHidden(p, add) {
  const [items, role, me, dpi] = await Promise.all([OBR.scene.items.getItems(), OBR.player.getRole(), OBR.player.getId(), OBR.scene.grid.getDpi()]);
  const dist = t => Math.hypot(p.x - t.position.x, p.y - t.position.y);
  const [t] = items.filter(i => isToken(i) && meta(i).up && !i.locked && dist(i) <= cellsOf(i) * dpi / 2
    && (role === "GM" || (meta(i).owner || i.createdUserId) === me)).sort((a, b) => dist(a) - dist(b));
  if (t) await OBR.player.select([t.id], !add);
  return !!t;
}
// DM คลิกที่เส้นประตูได้เลย ไม่ต้องมีไอคอน
async function clickDoor(p, e) {
  if ((await OBR.player.getRole()) !== "GM") return;
  const n = await nearest(p, i => meta(i).wall === "door" && meta(i).level === level);
  if (n && n.d < (await OBR.scene.grid.getDpi()) * 0.3) await (e.shiftKey ? toggleLock(n.item.id) : useDoor(n.item));
}

// เรียลไทม์เปิด = ลงทะเบียนโหมดของเราในเครื่องมือย้าย / ปิด = ถอดโหมดออก Owlbear จึงกลับเป็นการย้ายปกติ
const REALTIME = NS + "/realtime-on";
const isMove = t => t === MOVE || /owlbear.*\/move$/.test(t || "");
let lastTool = "", liveMode = null, liveQueue = Promise.resolve();
async function useLiveMove(tool) {
  if (!liveMode || !isMove(tool ?? await OBR.tool.getActiveTool())) return;
  if ((await OBR.tool.getActiveToolMode()) !== WALK + "/move") await OBR.tool.activateMode(MOVE, WALK + "/move");
}
function setLive(on) {
  liveQueue = liveQueue.then(async () => {
    if (on === liveMode) return;
    const first = liveMode === null;
    if (on) await createWalkTool();
    else if (!first) { await OBR.tool.removeMode(WALK + "/move"); walk = null; }
    liveMode = on;
    if (on) await useLiveMove();
    else if (!first && isMove(await OBR.tool.getActiveTool())) await OBR.tool.activateTool(MOVE);
    if (!first) await OBR.notification.show(on ? "ย้ายแบบเรียลไทม์" : "ย้ายแบบปกติของ Owlbear");
    lastSig = ""; update();
  }).catch(console.error);
}

async function createTools() {
  const only = { activeTools: [TOOL] };
  await OBR.tool.create({ id: TOOL, icons: [{ icon: icon("icon"), label: "House Floors", filter: { roles: ["GM"] } }], defaultMode: TOOL + "/house" });

  for (const [kind, label] of [["house","กรอบบ้าน (คลิก 2 จุด)"],["wall","กำแพงใน (คลิก 2 จุด)"],["window","กระจก/หน้าต่าง (คลิก 2 จุด)"],["door","ประตู (คลิก 2 จุด / คลิกกลางประตูเดิม = เปิด/ปิด)"],["hole","รูพื้น (คลิก 2 มุม)"]]) {
    let pend = null, queue = Promise.resolve(), moving = false;   // pend = จุดแรกที่คลิกไว้
    const run = fn => (queue = queue.then(fn).catch(console.error));
    const reset = async () => { const d = pend; pend = null; if (d) await OBR.scene.local.deleteItems([d.preview]); };
    const begin = async raw => {
      const [dpi, all, gs] = await Promise.all([OBR.scene.grid.getDpi(), marks(), gridSnapper()]);
      const walls = all.filter(i => onThisFloor(i) && ["house", "wall"].includes(meta(i).wall)).flatMap(i => edges(points(i)));
      const closest = (p, max) => walls.filter(s => segDist(p, s) < max).sort((a, b) => segDist(p, a) - segDist(p, b))[0];
      const opening = kind === "window" || kind === "door";
      // ประตู/กระจก: ตามกำแพง = ดูดติดกำแพง / ที่อื่น = สร้างเป็นชิ้นเดี่ยว
      const host = opening ? closest(raw, dpi * 0.35) : null;
      const d = { dpi, aim: p => {
        if (opening) {
          const stick = !!host && segDist(p, host) < dpi * 0.5;
          d.free = !stick;
          d.start = stick ? onSeg(raw, host) : cornerAt(raw, walls, dpi * 0.2) || gs(raw);
          d.end = stick ? onSeg(p, host) : cornerAt(p, walls, dpi * 0.2) || straighten(d.start, gs(p));
          return;
        }
        if (isRect(kind)) { d.start = gs(raw); d.end = gs(p); return; }
        const fixed = q => { const g = gs(q), near = closest(g, dpi * 0.25); return cornerAt(q, walls, dpi * 0.2) || (near && onSeg(g, near)); };
        d.start = fixed(raw) || gs(raw);
        d.end = fixed(p) || straighten(d.start, gs(p));
      } };
      d.aim(raw);
      // เส้นตัวอย่างอยู่ชั้น CONTROL จึงไม่โดนหมอกบัง
      const c = shape(kind, d.start, d.start);
      c.layer = "CONTROL"; c.style.strokeWidth = 12; c.locked = true; c.disableHit = true;
      d.preview = c.id;
      await OBR.scene.local.addItems([c]);
      pend = d;
    };
    const show = async p => {
      const d = pend;
      if (!d) return;
      d.aim(p);
      await OBR.scene.local.updateItems([d.preview], l => l.forEach(i => { i.points = ptsFor(kind, d.start, d.end); }));
    };
    const finish = async p => {
      const d = pend;
      if (!d) return;
      d.aim(p);
      if (Math.hypot(d.end.x - d.start.x, d.end.y - d.start.y) < d.dpi * 0.3) return;   // จุดเดิม = รอจุดที่สอง
      await reset();
      let win = false;
      if (kind === "window" || kind === "door") { // วาดทับของเดิม = แทนที่ / หน้าต่าง+ประตู = รวมกัน
        const mid = { x: (d.start.x + d.end.x) / 2, y: (d.start.y + d.end.y) / 2 };
        const old = (await marks()).filter(i => (["window", "door", "gap"].includes(meta(i).wall) || (meta(i).win && points(i).length === 2)) && meta(i).level === level
          && edges(points(i)).some(s => segDist(mid, s) < 10));
        const door = kind === "window" && old.find(i => meta(i).wall === "door");
        if (door) {
          await OBR.scene.items.updateItems([door.id], l => l.forEach(i => { i.metadata[NS] = { ...meta(i), win: true }; i.style.strokeColor = COLORS.window; }));
          return void OBR.notification.show("ประตูนี้เป็นหน้าต่างด้วยแล้ว");
        }
        win = kind === "door" && old.some(i => meta(i).wall === "window" || meta(i).win);
        if (old.length) await OBR.scene.items.deleteItems(old.map(i => i.id));
      }
      const item = shape(kind, d.start, d.end);
      // กระจกเดี่ยว (ไม่มีกำแพงรองรับ) = เส้นที่มองทะลุได้แต่กันเดิน
      const glass = kind === "window" && d.free;
      if (glass) item.metadata[NS].wall = "wall";
      if (win || glass) { item.metadata[NS].win = true; item.style.strokeColor = COLORS.window; }
      item.visible = false;
      await OBR.scene.items.addItems([item]);
      OBR.notification.show(`เพิ่ม${KIND_NAME[kind]} (${kind === "house" ? "ทุกชั้น" : levelName(level)})`);
    };
    const click = async p => {
      if (pend) return finish(p);
      if (kind === "door") {   // คลิกกลางประตูเดิม (ไม่ใช่ปลาย) = เปิด/ปิด
        const dpi = await OBR.scene.grid.getDpi();
        const n = await nearest(p, i => meta(i).wall === "door" && meta(i).level === level);
        if (n && n.d < dpi * 0.2 && n.seg.every(q => Math.hypot(p.x - q.x, p.y - q.y) > dpi * 0.25)) return toggleDoor(p);
      }
      await begin(p);
      OBR.notification.show("คลิกจุดที่สอง (Esc = ยกเลิก)");
    };
    await OBR.tool.createMode({
      id: `${TOOL}/${kind}`, icons: [{ icon: icon(kind), label, filter: only }], cursors: [{ cursor: "crosshair" }],
      onToolClick: (_, e) => { run(() => click(e.pointerPosition)); },
      onToolMove: (_, e) => {
        if (!pend || moving) return;
        moving = true;
        run(() => show(e.pointerPosition)).then(() => { moving = false; });
      },
      onToolDragStart: (_, e) => { run(async () => { if (!pend) await begin(e.pointerPosition); }); },
      onToolDragMove: (_, e) => {
        if (moving) return;
        moving = true;
        run(() => show(e.pointerPosition)).then(() => { moving = false; });
      },
      onToolDragEnd: (_, e) => { run(() => finish(e.pointerPosition)); },
      onToolDragCancel: () => { run(reset); },
      onKeyDown: (_, e) => { if (e.key === "Escape") run(reset); },
      onDeactivate: () => { run(reset); },
    });
  }

  // หลายเหลี่ยม: คลิกทีละมุม Enter/ดับเบิลคลิก = เสร็จ, Backspace = ลบมุม, Esc = ยกเลิก
  const polyMode = async (id, kind, label, iconName) => {
    const shut = kind === "house" || kind === "area";
    let pts = [], preview = null, queue = Promise.resolve(), moving = false, gs = null;
    const run = fn => (queue = queue.then(fn).catch(console.error));
    const curve = (p, closed) => buildCurve().points(p).tension(0).closed(closed).fillOpacity(0)
      .strokeColor(COLORS[kind]).strokeWidth(8).layer("DRAWING").locked(false)
      .metadata({ [NS]: { wall: kind, level: kind === "house" ? 0 : level, ...topNow(level, kind) } }).build();
    const show = async p => {
      if (!preview) {
        const c = curve(p, false); c.layer = "CONTROL"; c.style.strokeWidth = 12; c.locked = true; c.disableHit = true;
        preview = c.id; await OBR.scene.local.addItems([c]);
      }
      else await OBR.scene.local.updateItems([preview], l => l.forEach(i => { i.points = p; }));
    };
    const reset = async () => { if (preview) await OBR.scene.local.deleteItems([preview]); pts = []; preview = null; };
    const finish = async () => {
      if (pts.length < (shut ? 3 : 2)) return;
      const item = curve(pts, shut);
      item.visible = false;
      await OBR.scene.items.addItems([item]);
      OBR.notification.show(`เพิ่ม${KIND_NAME[kind]}หลายเหลี่ยม (${kind === "house" ? "ทุกชั้น" : levelName(level)})`);
      await reset();
    };
    await OBR.tool.createMode({ id: `${TOOL}/${id}`, icons: [{ icon: icon(iconName), label, filter: only }], cursors: [{ cursor: "crosshair" }],
      onToolClick: (_, e) => { run(async () => {
        const dpi = await OBR.scene.grid.getDpi();
        gs = gs || await gridSnapper();
        let p = gs(e.pointerPosition);
        if (pts.length) p = straighten(pts[pts.length - 1], p);
        const ref = shut ? pts[0] : pts[pts.length - 1];
        if (pts.length >= (shut ? 3 : 2) && Math.hypot(p.x - ref.x, p.y - ref.y) < dpi * 0.25) return finish();
        if (kind === "wall") { // ปลายกำแพงดูดเข้าหากำแพงเดิม
          const usable = i => onThisFloor(i) && ["house", "wall"].includes(meta(i).wall);
          const corner = cornerAt(e.pointerPosition, (await marks()).filter(usable).flatMap(i => edges(points(i))), dpi * 0.2);
          const n = await nearest(p, usable);
          if (corner) p = corner;
          else if (n && n.d < dpi * 0.25) p = onSeg(p, n.seg);
        }
        pts.push(p);
        await show([...pts]);
      }); },
      onToolDoubleClick: () => { run(finish); },
      onToolMove: (_, e) => {
        if (!pts.length || moving) return;
        moving = true;
        run(() => pts.length ? show([...pts, straighten(pts[pts.length - 1], gs ? gs(e.pointerPosition) : e.pointerPosition)]) : null).then(() => { moving = false; });
      },
      onKeyDown: (_, e) => {
        if (e.key === "Enter") run(finish);
        if (e.key === "Escape") run(reset);
        if (e.key === "Backspace") run(async () => { pts.pop(); if (pts.length) await show([...pts]); else await reset(); });
      },
      onDeactivate: () => { gs = null; run(reset); } });
  };
  await polyMode("poly", "house", "กรอบบ้านหลายเหลี่ยม (คลิกทีละมุม)", "poly");
  await polyMode("polywall", "wall", "กำแพงหลายเหลี่ยม (คลิกทีละมุม)", "polywall");

  await polyMode("area", "area", "พื้นที่ชั้น (ใช้กับรูปพื้นทึบ คลิกทีละมุม)", "area");

  // บันได: คลิกต้นทาง เลือกชั้นปลายทางด้วยลูกศร คลิกปลายทาง (จุดเดิมซ้ำ = เพิ่มชั้นให้เลือก)
  // หลุม/วาร์ป: แบบเดียวกันแต่ทางเดียว และย้ายเองเมื่อโทเคนเดินเข้า
  for (const [id, auto, label] of [["stairs", false, "บันได (คลิกต้นทาง แล้วคลิกปลายทาง)"], ["trap", true, "หลุม/วาร์ป อัตโนมัติ ทางเดียว"]]) {
    let from = null;
    await OBR.tool.createMode({ id: `${TOOL}/${id}`, icons: [{ icon: icon(id), label, filter: only }],
      cursors: [{ cursor: "crosshair" }],
      onToolClick: async (_, e) => {
        let p = { x: e.pointerPosition.x, y: e.pointerPosition.y };
        const [dpi, all] = await Promise.all([OBR.scene.grid.getDpi(), OBR.scene.items.getItems()]);
        if (!from) {
          const same = !auto && all.find(s => meta(s).to && !meta(s).auto && meta(s).level === level && Math.hypot(p.x - stairAt(s).x, p.y - stairAt(s).y) < dpi * 0.6);
          from = { p: same ? stairAt(same) : p, level };
          return void OBR.notification.show("กดลูกศรเลือกชั้นปลายทาง แล้วคลิกจุดที่จะไปโผล่");
        }
        const houses = await findHouses(OBR, all);
        const house = houseId(houseAt(houses, p) || houseAt(houses, from.p));
        if (!house && (level !== 1 || (!auto && from.level !== 1))) return void OBR.notification.show("ชั้นบน/ใต้ดินต้องอยู่บนรูปชั้น", "WARNING");
        const mark = (at, lv, to) => {
          const m = buildCurve().points(circlePts(at, dpi * 0.3)).tension(0).closed(true).fillColor("#ab4aba").fillOpacity(0.4)
            .strokeColor("#ab4aba").layer("DRAWING").locked(true).metadata({ [NS]: { stairs: true, auto, level: lv, at, to: { ...to, house } } }).build();
          m.visible = false;
          return m;
        };
        const made = [mark(from.p, from.level, { ...p, level })];
        if (!auto) made.push(mark(p, level, { ...from.p, level: from.level }));
        from = null;
        await OBR.scene.items.addItems(made);
        OBR.notification.show(auto ? "วางหลุมแล้ว" : "เชื่อมบันไดแล้ว");
      },
      onDeactivate: () => { from = null; } });
  }

  // ลบ: ประตู/หน้าต่าง -> กลายเป็นช่องโหว่ (ไม่มีกำแพง) / ช่องโหว่ -> คืนกำแพง / อย่างอื่นลบทิ้ง
  await OBR.tool.createMode({ id: TOOL + "/erase", icons: [{ icon: icon("erase"), label: "ลบ", filter: only }], cursors: [{ cursor: "pointer" }],
    onToolClick: async (_, e) => {
      const d = await OBR.scene.grid.getDpi();
      const stair = (await OBR.scene.items.getItems(i => meta(i).to && meta(i).level === level))
        .find(i => Math.hypot(stairAt(i).x - e.pointerPosition.x, stairAt(i).y - e.pointerPosition.y) < d * 0.4);
      if (stair) return void OBR.scene.items.deleteItems([stair.id]);
      const opening = await nearest(e.pointerPosition, i => onThisFloor(i) && ["window", "door", "gap"].includes(meta(i).wall));
      if (opening && opening.d < d * 0.3) {
        const walls = (await marks()).filter(i => onThisFloor(i) && ["house", "wall"].includes(meta(i).wall) && i.id !== opening.item.id).flatMap(i => edges(points(i)));
        const onWall = walls.some(s => points(opening.item).every(p => segDist(p, s) < d * 0.2));
        if (meta(opening.item).wall === "gap" || !onWall) return void OBR.scene.items.deleteItems([opening.item.id]);
        return void OBR.scene.items.updateItems([opening.item.id], l => l.forEach(i => {
          i.metadata[NS] = { wall: "gap", level: meta(i).level }; i.style.strokeColor = "#888888"; i.style.strokeDash = [4, 24];
        }));
      }
      const n = await nearest(e.pointerPosition, onThisFloor);
      if (n && n.d < d * 0.3) await OBR.scene.items.deleteItems([n.item.id]);
    } });

  // เมนูตั้งค่าเส้น (คลิกบนกำแพง/ประตู/หน้าต่าง)
  await OBR.tool.createMode({ id: TOOL + "/menu", icons: [{ icon: icon("menu"), label: "ตั้งค่าเส้น (คลิกที่กำแพง)", filter: only }], cursors: [{ cursor: "pointer" }],
    onToolClick: async (_, e) => {
      const n = await nearest(e.pointerPosition, i => onThisFloor(i) && ["wall", "window", "door"].includes(meta(i).wall));
      if (!n || n.d > (await OBR.scene.grid.getDpi()) * 0.3) return void OBR.notification.show(`ไม่เจอเส้นตรงนี้ (กำลังแก้ ${levelName(level)})`, "WARNING");
      const at = await OBR.viewport.transformPoint(e.pointerPosition);
      await OBR.popover.open({ id: NS + "/wallmenu", width: 250, height: 380, anchorReference: "POSITION",
        anchorPosition: { left: Math.round(at.x), top: Math.round(at.y) }, anchorOrigin: { horizontal: "LEFT", vertical: "TOP" },
        transformOrigin: { horizontal: "LEFT", vertical: "TOP" }, url: new URL("./wallmenu.html?id=" + n.item.id, location.href).href });
    } });

  for (const [name, step] of [["up", 1], ["down", -1]]) await OBR.tool.createAction({ id: `${TOOL}/${name}`,
    icons: [{ icon: icon(name), label: step > 0 ? "แก้ชั้นที่สูงขึ้น" : "แก้ชั้นที่ต่ำลง", filter: only }],
    onClick: () => {
      level = level + step || step;
      OBR.notification.show("กำลังแก้ " + levelName(level));
      OBR.player.setMetadata({ [NS + "/level"]: level });
      update();
    } });
}

// ฟังการลากตัวจับด้วย Move ปกติ ปิดไว้ระหว่างเดินเรียลไทม์ (ทุกการขยับจะส่งของบนเครื่องทั้งหมดกลับมา)
let unwatch = null;
function watchGrips(on) {
  if (on) unwatch ||= OBR.scene.local.onChange(l => dropGrips(l).catch(console.error));
  else { unwatch?.(); unwatch = null; }
}
const changed = () => { frame = null; changes++; update(); settleSoon(); };
OBR.onReady(() => {
  OBR.scene.items.onChange(changed);
  watchGrips(true);
  OBR.broadcast.onMessage(LOCKED, async ({ data }) => {
    if ((await OBR.player.getRole()) === "GM") OBR.notification.show(`${data.name} ลองเปิดประตูที่ล็อก (${levelName(data.level)})`);
  });
  const drop = ids => { for (const id of ids) { clearTimeout(remotes.get(id)?.timer); remotes.delete(id); } lastSig = ""; update(); settleSoon(); };
  OBR.broadcast.onMessage(DRAG, ({ data }) => {
    if (data.end) return drop(data.end);
    for (const m of data.moves || []) {
      clearTimeout(remotes.get(m.id)?.timer);
      const old = remotes.get(m.id);
      remotes.set(m.id, { pos: m.pos, from: old ? eased(old) : m.pos, at: performance.now(), timer: setTimeout(() => drop([m.id]), 8000) });   // กันค้างถ้าคนลากหลุด
    }
    update();
  });
  OBR.scene.onMetadataChange(changed);
  OBR.party.onChange(changed);
  OBR.scene.grid.onChange(() => { ftMemo = null; changed(); });
  OBR.scene.onReadyChange(() => { frame = drawn = shownButtons = still = houseMemo = ftMemo = null; changes++; lastSig = ""; primed = false; spots.clear(); update(); });
  OBR.player.onChange(p => {
    frame = null; changes++;
    if (liveMode !== null) setLive(p.metadata[REALTIME] !== false);
    const pick = String(p.selection);
    if (pick !== lastPick) { lastPick = pick; pressSelected(p.selection).catch(console.error); update(); }
    snapOn = p.metadata[NS + "/snap"] !== false;
    wallTop = Number(p.metadata[NS + "/wallTop"]) || 0;
    const lv = p.metadata[NS + "/level"];
    if (Number.isInteger(lv) && lv !== 0) level = lv;
    const key = JSON.stringify([p.role, p.metadata[NS], lv]);
    if (key !== lastPlayer) { lastPlayer = key; update(); }
  });
  OBR.tool.onToolChange(t => { if (editing !== (t === TOOL)) { editing = t === TOOL; update(); } hud().catch(console.error); if (t !== lastTool) { lastTool = t; useLiveMove(t).catch(console.error); } });
  OBR.player.getMetadata().then(m => { snapOn = m[NS + "/snap"] !== false; wallTop = Number(m[NS + "/wallTop"]) || 0; });
  OBR.player.setMetadata({ [NS + "/level"]: 1 });
  OBR.player.getRole().then(async r => {
    if (r !== "GM") return;
    OBR.notification.show(`House Floors ${VERSION} พร้อมใช้งาน`);
    if (await OBR.scene.isReady() && !(await OBR.scene.fog.getFilled())) OBR.notification.show("ความมืดยังปิดอยู่ เปิดได้ที่แผง House Floors", "WARNING");
  });
  update();
  createMenu().catch(console.error);
  OBR.player.getRole().then(r => r === "GM" && createLineMenus()).catch(console.error);
  createLockMenu().catch(console.error);
  OBR.tool.getActiveTool().then(t => { editing = t === TOOL; update(); }).catch(console.error);
  OBR.player.getMetadata().then(m => setLive(m[REALTIME] !== false)).catch(console.error);
  createTools().catch(e => OBR.notification.show("House Floors: " + e.message, "ERROR"));
});
