import OBR, { buildPath, buildLine, buildShape, Command } from "https://cdn.jsdelivr.net/npm/@owlbear-rodeo/sdk@3.1.0/+esm";
const NS = "local.house-floors2";
const meta = i => i.metadata[NS] || {};
let lastSig = "", popup = "", running = false, again = false;

// จุดของรูปวาดในพิกัดแมพ
function points(it) {
  let p = [], closed = true;
  const w = it.width, h = it.height;
  if (it.type === "SHAPE") p = it.shapeType === "RECTANGLE" ? [[0,0],[w,0],[w,h],[0,h]]
    : it.shapeType === "CIRCLE" ? [...Array(16)].map((_, i) => [Math.cos(i*Math.PI/8)*w/2, Math.sin(i*Math.PI/8)*h/2])
    : [[0,0],[w/2,h],[-w/2,h]];
  else if (it.type === "LINE") { p = [it.startPosition, it.endPosition].map(v => [v.x, v.y]); closed = false; }
  else if (it.type === "CURVE") { p = it.points.map(v => [v.x, v.y]); closed = !!it.style?.closed; }
  const r = it.rotation * Math.PI / 180, c = Math.cos(r), s = Math.sin(r);
  const out = p.map(([x, y]) => { x *= it.scale.x; y *= it.scale.y;
    return { x: it.position.x + x*c - y*s, y: it.position.y + x*s + y*c }; });
  if (closed && out.length > 2) out.push(out[0]);
  return out;
}
const edges = p => p.slice(1).map((b, i) => [p[i], b]);
function inPoly(p, poly) {
  let inside = false;
  for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) {
    const a = poly[i], b = poly[j];
    if ((a.y > p.y) !== (b.y > p.y) && p.x < (b.x-a.x)*(p.y-a.y)/(b.y-a.y) + a.x) inside = !inside;
  }
  return inside;
}
function hit(a, b, c, d) {
  const den = (b.x-a.x)*(d.y-c.y) - (b.y-a.y)*(d.x-c.x);
  if (!den) return null;
  const t = ((c.x-a.x)*(d.y-c.y) - (c.y-a.y)*(d.x-c.x)) / den;
  const u = ((c.x-a.x)*(b.y-a.y) - (c.y-a.y)*(b.x-a.x)) / den;
  return t > 0 && t < 1 && u >= 0 && u <= 1 ? { x: a.x + t*(b.x-a.x), y: a.y + t*(b.y-a.y) } : null;
}
function segDist(p, [a, b]) {
  const dx = b.x-a.x, dy = b.y-a.y;
  const t = Math.max(0, Math.min(1, ((p.x-a.x)*dx + (p.y-a.y)*dy) / (dx*dx + dy*dy || 1)));
  return Math.hypot(p.x - a.x - t*dx, p.y - a.y - t*dy);
}

// ความมืดของผู้เล่น: ข้างนอกมองข้างนอกเห็นหมด นอกนั้นต้องมีแนวสายตาตามกำแพงของชั้นตัวเอง
async function darkness(items, mine) {
  const marks = items.filter(i => meta(i).wall);
  const maps = items.filter(i => i.layer === "MAP" && i.type === "IMAGE" && !meta(i).floor2);
  if (!marks.length || !maps.length) return null;
  const [dpi, b] = await Promise.all([OBR.scene.grid.getDpi(), OBR.scene.items.getItemBounds(maps.map(m => m.id))]);
  const houses = marks.filter(i => meta(i).wall === "house").map(points);
  const isIn = p => houses.some(h => inPoly(p, h));
  const eyes = mine.map(t => {
    const level = meta(t).up ? 2 : 1;
    const here = marks.filter(i => meta(i).level === level);
    const open = i => meta(i).wall === "window" || (meta(i).wall === "door" && meta(i).open);
    return { p: t.position, out: level === 1 && !isIn(t.position),
      walls: [...houses, ...here.filter(i => !open(i)).map(points)].flatMap(edges),
      gaps: here.filter(open).map(points).flatMap(edges) };
  });
  const sees = q => eyes.some(e => (e.out && !isIn(q)) || !e.walls.some(([c, d]) => {
    const h = hit(e.p, q, c, d);
    return h && !e.gaps.some(g => segDist(h, g) < dpi * 0.15);
  }));
  const cmds = [];
  const step = Math.max(dpi / 4, Math.sqrt(b.width * b.height / 40000));
  for (let y = b.min.y; y < b.max.y; y += step) {
    let start = null;
    for (let x = b.min.x; ; x += step) {
      const dark = x < b.max.x && !sees({ x: x + step/2, y: y + step/2 });
      if (dark && start === null) start = x;
      if (!dark && start !== null) {
        const r = Math.min(x, b.max.x), low = Math.min(y + step, b.max.y);
        cmds.push([Command.MOVE,start,y], [Command.LINE,r,y], [Command.LINE,r,low], [Command.LINE,start,low], [Command.CLOSE]);
        start = null;
      }
      if (x >= b.max.x) break;
    }
  }
  return cmds.length ? buildPath().commands(cmds).fillColor("#000000").fillOpacity(1).strokeOpacity(0).strokeWidth(0)
    .position({ x: 0, y: 0 }).layer("POINTER").locked(true).disableHit(true).metadata({ [NS]: { ours: true } }).build() : null;
}

async function render() {
  if (!(await OBR.scene.isReady())) return;
  const [items, role, me, local] = await Promise.all([OBR.scene.items.getItems(), OBR.player.getRole(),
    OBR.player.getId(), OBR.scene.local.getItems(i => meta(i).ours)]);
  const floors = items.filter(i => meta(i).floor2);
  const tokens = items.filter(i => i.layer === "CHARACTER" && i.type === "IMAGE");
  const mine = tokens.filter(t => (meta(t).owner || t.createdUserId) === me);
  await stairs(items, floors, role === "GM" ? [] : mine);

  const sig = JSON.stringify([role, items.map(i => [i.id, i.lastModified])]);
  if (sig === lastSig) return;
  const myHouses = new Set(role === "GM" ? [] : mine.map(t => meta(t).up?.house).filter(Boolean));
  const out = [];
  const copy = (src, extra) => ({ ...src, ...extra, id: `${src.id}-local-${Date.now()}-${out.length}`,
    locked: true, disableHit: true, metadata: { [NS]: { ours: true } } });
  // รูปชั้น 2 วางทับบ้าน เฉพาะคนที่อยู่ชั้นนั้น (อยู่เหนือเลเยอร์โทเคน จึงบังคนชั้นล่าง)
  for (const f of floors) if (myHouses.has(f.id)) out.push(copy(f, { layer: "ATTACHMENT", visible: true }));
  // โทเคนชั้น 2 ตัวจริงโปร่งใส คนที่อยู่ชั้นเดียวกัน (และ GM) เห็นสำเนาที่เกาะตามตัวจริง
  for (const t of tokens) {
    const up = meta(t).up;
    if (up && (role === "GM" || myHouses.has(up.house)))
      out.push(copy(t, { image: up.image, text: up.text, layer: "NOTE", attachedTo: t.id }));
  }
  const dark = role !== "GM" && mine.length ? await darkness(items, mine) : null;
  if (dark) out.push(dark);
  if (out.length) await OBR.scene.local.addItems(out);
  if (local.length) await OBR.scene.local.deleteItems(local.map(i => i.id));
  lastSig = sig;
}

async function stairs(items, floors, mine) {
  let found = null;
  for (const s of items.filter(i => meta(i).stairs)) {
    const b = await OBR.scene.items.getItemBounds([s.id]);
    const token = mine.find(t => t.position.x >= b.min.x && t.position.x <= b.max.x && t.position.y >= b.min.y && t.position.y <= b.max.y);
    if (!token) continue;
    for (const f of floors) {
      const h = await OBR.scene.items.getItemBounds([f.id]);
      if (b.center.x >= h.min.x && b.center.x <= h.max.x && b.center.y >= h.min.y && b.center.y <= h.max.y)
        found = { token: token.id, house: f.id, up: !!meta(token).up };
    }
  }
  const key = found ? JSON.stringify(found) : "";
  if (key === popup) return;
  popup = key;
  if (!found) return OBR.popover.close(NS + "/stairs");
  await OBR.popover.open({ id: NS + "/stairs", width: 200, height: 70, disableClickAway: true,
    url: new URL(`./index.html?token=${found.token}&house=${found.house}&up=${found.up}`, location.href).href });
}

async function update() {
  if (running) { again = true; return; }
  running = true;
  try { do { again = false; await render(); } while (again); }
  catch (e) { console.error(e); OBR.notification.show("House Floors: " + (e.message || JSON.stringify(e)), "ERROR"); }
  finally { running = false; }
}

// แถบเครื่องมือ GM: ลากบนแมพแล้วได้ผนัง หน้าต่าง ประตู ทันที
const TOOL = NS + "/tool";
const COLORS = { house: "#e5484d", wall: "#f5a524", window: "#3b9eff", door: "#46a758" };
const icon = name => new URL(`./${name}.svg`, location.href).href;
let level = 1, drag = null;

const marks = () => OBR.scene.items.getItems(i => meta(i).wall);
async function nearest(p, filter) {
  let best = null;
  for (const item of (await marks()).filter(filter))
    for (const seg of edges(points(item))) {
      const d = segDist(p, seg);
      if (!best || d < best.d) best = { item, seg, d };
    }
  return best;
}
const onThisFloor = i => meta(i).level === 0 || meta(i).level === level;
// หน้าต่าง/ประตูดูดเข้าหาผนังใกล้สุด อย่างอื่นดูดเข้าเส้นกริด
async function snap(p, kind) {
  const dpi = await OBR.scene.grid.getDpi();
  if (kind === "window" || kind === "door") {
    const n = await nearest(p, i => onThisFloor(i) && (meta(i).wall === "house" || meta(i).wall === "wall"));
    if (n && n.d < dpi * 0.4) {
      const [a, b] = n.seg, dx = b.x-a.x, dy = b.y-a.y;
      const t = Math.max(0, Math.min(1, ((p.x-a.x)*dx + (p.y-a.y)*dy) / (dx*dx + dy*dy || 1)));
      return { x: a.x + t*dx, y: a.y + t*dy };
    }
  }
  return OBR.scene.grid.snapPosition(p, 0.5, true, false);
}
function shape(kind, a, b) {
  const data = { [NS]: { wall: kind, level: kind === "house" ? 0 : level } };
  const builder = kind === "house"
    ? buildShape().shapeType("RECTANGLE").position({ x: Math.min(a.x, b.x), y: Math.min(a.y, b.y) })
        .width(Math.abs(b.x - a.x)).height(Math.abs(b.y - a.y)).fillOpacity(0)
    : buildLine().startPosition(a).endPosition(b);
  return builder.strokeColor(COLORS[kind]).strokeWidth(8).layer("DRAWING").locked(true).metadata(data).build();
}

async function createTools() {
  const only = { activeTools: [TOOL] };
  await OBR.tool.create({ id: TOOL, icons: [{ icon: icon("icon"), label: "House Floors", filter: { roles: ["GM"] } }],
    defaultMode: TOOL + "/house" });

  for (const [kind, label] of [["house","ลากกรอบบ้าน"],["wall","กำแพงใน"],["window","หน้าต่าง"],["door","ประตู (คลิกเพื่อเปิด/ปิด)"]]) {
    await OBR.tool.createMode({
      id: `${TOOL}/${kind}`, icons: [{ icon: icon(kind), label, filter: only }], cursors: [{ cursor: "crosshair" }],
      onToolDragStart: (_, e) => {
        const d = drag = { queue: Promise.resolve() };
        d.queue = (async () => { d.start = d.end = await snap(e.pointerPosition, kind); })();
      },
      onToolDragMove: (_, e) => {
        const d = drag;
        if (!d) return;
        d.queue = d.queue.then(async () => {
          d.end = await snap(e.pointerPosition, kind);
          const next = shape(kind, d.start, d.end);
          await OBR.scene.local.addItems([next]);
          if (d.preview) await OBR.scene.local.deleteItems([d.preview]);
          d.preview = next.id;
        }).catch(console.error);
      },
      onToolDragEnd: async () => {
        const d = drag; drag = null;
        if (!d) return;
        await d.queue;
        if (d.preview) await OBR.scene.local.deleteItems([d.preview]);
        if (Math.hypot(d.end.x - d.start.x, d.end.y - d.start.y) < 5) return;
        const item = shape(kind, d.start, d.end);
        item.visible = false; // GM เห็นจางๆ ผู้เล่นไม่เห็น
        await OBR.scene.items.addItems([item]);
      },
      onToolDragCancel: async () => {
        const d = drag; drag = null;
        if (d?.preview) await OBR.scene.local.deleteItems([d.preview]);
      },
      onToolClick: async (_, e) => {
        if (kind !== "door") return;
        const n = await nearest(e.pointerPosition, i => meta(i).wall === "door" && meta(i).level === level);
        if (!n || n.d > (await OBR.scene.grid.getDpi()) * 0.3) return;
        const open = !meta(n.item).open;
        await OBR.scene.items.updateItems([n.item.id], l => l.forEach(i => {
          i.metadata[NS] = { ...meta(i), open };
          i.style.strokeDash = open ? [20, 20] : [];
        }));
      },
    });
  }
  await OBR.tool.createMode({ id: TOOL + "/erase", icons: [{ icon: icon("erase"), label: "ลบ", filter: only }],
    cursors: [{ cursor: "pointer" }],
    onToolClick: async (_, e) => {
      const n = await nearest(e.pointerPosition, onThisFloor);
      if (n && n.d < (await OBR.scene.grid.getDpi()) * 0.3) await OBR.scene.items.deleteItems([n.item.id]);
    } });
  for (const l of [1, 2]) await OBR.tool.createAction({ id: `${TOOL}/level${l}`,
    icons: [{ icon: icon("level" + l), label: "แก้ชั้น " + l, filter: only }],
    onClick: () => { level = l; OBR.notification.show("กำลังแก้ชั้น " + l); } });
}

OBR.onReady(() => {
  OBR.scene.items.onChange(update);
  OBR.scene.onReadyChange(() => { lastSig = ""; popup = ""; update(); });
  OBR.player.onChange(update);
  update();
  createTools().catch(e => OBR.notification.show("House Floors: " + e.message, "ERROR"));
});
