import { OBR, buildPath, Command, NS, meta, getFloors, inBox, points } from "./common.js";

const inPoly = (p, poly) => {
  let inside = false;
  for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) {
    const a = poly[i], b = poly[j];
    if ((a.y > p.y) !== (b.y > p.y) && p.x < (b.x-a.x)*(p.y-a.y)/(b.y-a.y) + a.x) inside = !inside;
  }
  return inside;
};
const edges = poly => poly.slice(1).map((b, i) => [poly[i], b]);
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

let lastSig = "", popup = null, running = false, again = false;

async function render() {
  if (!(await OBR.scene.isReady())) return;
  const [items, role, me, dpi, local] = await Promise.all([
    OBR.scene.items.getItems(), OBR.player.getRole(), OBR.player.getId(),
    OBR.scene.grid.getDpi(), OBR.scene.local.getItems(i => meta(i).ours)]);
  const floors = await getFloors(items);
  const mine = items.filter(i => i.layer === "CHARACTER" && (meta(i).owner || i.createdUserId) === me);
  await stairs(items, floors, role === "GM" ? [] : mine);

  const sig = JSON.stringify([role, floors, items.map(i => [i.id, i.lastModified])]);
  if (sig === lastSig) return;
  const out = [];

  if (role !== "GM" && floors.length) {
    const zone = kind => items.filter(i => meta(i).kind === kind).map(points);
    const indoor = zone("indoor"), holes = zone("hole");
    const openings = [...zone("window"), ...items.filter(i => meta(i).kind === "door" && meta(i).open).map(points)].flatMap(edges);
    const walls = [...indoor, ...zone("wall"), ...items.filter(i => meta(i).kind === "door" && !meta(i).open).map(points)].flatMap(edges);
    const isIn = p => indoor.some(z => inPoly(p, z));
    const los = (a, b) => !walls.some(([c, d]) => {
      const h = hit(a, b, c, d);
      return h && !openings.some(o => segDist(h, o) < dpi * 0.15);
    });
    const views = [];
    const cmds = [];
    const rect = (x1, y1, x2, y2) => cmds.push([Command.MOVE,x1,y1], [Command.LINE,x2,y1], [Command.LINE,x2,y2], [Command.LINE,x1,y2], [Command.CLOSE]);

    for (const [index, f] of floors.entries()) {
      const eyes = mine.filter(t => inBox(t.position, f)).map(t => ({ p: t.position, out: !isIn(t.position) }));
      if (!eyes.length) { rect(f.min.x, f.min.y, f.max.x, f.max.y); continue; }
      // ข้างนอกมองข้างนอกเห็นหมด นอกนั้นต้องมีแนวสายตา
      const sees = p => eyes.some(e => (e.out && !isIn(p)) || los(e.p, p));
      views.push({ f, index, sees });
      const step = Math.max(dpi / 4, Math.sqrt(f.width * f.height / 20000));
      for (let y = f.min.y; y < f.max.y; y += step) {
        let start = null;
        for (let x = f.min.x; ; x += step) {
          const dark = x < f.max.x && !sees({ x: x + step/2, y: y + step/2 });
          if (dark && start === null) start = x;
          if (!dark && start !== null) { rect(start, y, Math.min(x, f.max.x), Math.min(y + step, f.max.y)); start = null; }
          if (x >= f.max.x) break;
        }
      }
    }
    if (cmds.length) out.push(buildPath().commands(cmds).fillColor("#000000").fillOpacity(1).strokeOpacity(0).strokeWidth(0)
      .position({ x: 0, y: 0 }).layer("POINTER").locked(true).disableHit(true).metadata({ [NS]: { ours: true } }).build());

    // เงาคนจากชั้นอื่น: มองออกหน้าต่างเห็นคนนอกบ้าน และมองผ่านรู
    const seen = new Set();
    for (const v of views) for (const [index, f] of floors.entries()) {
      if (f === v.f) continue;
      for (const t of items) {
        if (t.layer !== "CHARACTER" || !t.visible || seen.has(t.id) || !inBox(t.position, f)) continue;
        const p = { x: t.position.x - f.min.x + v.f.min.x, y: t.position.y - f.min.y + v.f.min.y };
        const viaWindow = v.f.level > 1 && f.level === 1 && !isIn(t.position) && !isIn(p);
        const viaHole = Math.abs(index - v.index) === 1 && holes.some(h => inPoly(p, h));
        if ((viaWindow || viaHole) && v.sees(p)) {
          seen.add(t.id);
          out.push({ ...t, id: `ghost-${t.id}-${v.index}`, position: p, attachedTo: undefined, locked: true, disableHit: true, metadata: { [NS]: { ours: true } } });
        }
      }
    }
  }
  if (out.length) await OBR.scene.local.addItems(out.map((o, i) => ({ ...o, id: `${o.id}~${Date.now()}-${i}` })));
  if (local.length) await OBR.scene.local.deleteItems(local.map(i => i.id));
  lastSig = sig;
}

async function stairs(items, floors, mine) {
  const zones = items.filter(i => meta(i).kind === "stairs").map(points);
  const token = mine.find(t => zones.some(z => inPoly(t.position, z)));
  const id = token?.id ?? null;
  if (id === popup) return;
  popup = id;
  if (!id) return OBR.popover.close(NS + "/stairs");
  await OBR.popover.open({ id: NS + "/stairs", url: new URL(`./index.html?stairs=${id}`, location.href).href,
    width: 220, height: 80, disableClickAway: true });
}

async function update() {
  if (running) { again = true; return; }
  running = true;
  try { do { again = false; await render(); } while (again); }
  catch (e) { console.error(e); }
  finally { running = false; }
}

OBR.onReady(() => {
  OBR.scene.items.onChange(update);
  OBR.scene.onReadyChange(() => { lastSig = ""; popup = null; update(); });
  OBR.player.onChange(update);
  update();
});
