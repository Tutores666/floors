import OBR, { buildPath, buildWall, buildLight, buildCurve, Command } from "https://cdn.jsdelivr.net/npm/@owlbear-rodeo/sdk@3.1.0/+esm";

const NS = "local.house-floors2", VERSION = "2.7";
const meta = i => i.metadata[NS] || {};
let lastSig = "", popup = "", running = false, again = false;
let level = 1, drag = null, snapOn = true;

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
function inPoly(p, poly) {
  let inside = false;
  for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) {
    const a = poly[i], b = poly[j];
    if ((a.y > p.y) !== (b.y > p.y) && p.x < (b.x-a.x)*(p.y-a.y)/(b.y-a.y) + a.x) inside = !inside;
  }
  return inside;
}
function segDist(p, [a, b]) {
  const dx = b.x-a.x, dy = b.y-a.y;
  const t = Math.max(0, Math.min(1, ((p.x-a.x)*dx + (p.y-a.y)*dy) / (dx*dx + dy*dy || 1)));
  return Math.hypot(p.x - a.x - t*dx, p.y - a.y - t*dy);
}
const onSeg = (p, [a, b]) => {
  const dx = b.x-a.x, dy = b.y-a.y, t = Math.max(0, Math.min(1, ((p.x-a.x)*dx + (p.y-a.y)*dy) / (dx*dx + dy*dy || 1)));
  return { x: a.x + t*dx, y: a.y + t*dy };
};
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
// ผนังที่บังสายตา/กันเดินของชั้นนั้น (editing = ตัดช่องประตูด้วยเพื่อแสดงบนจอ DM)
function wallSegs(marks, lv, dpi, editing) {
  const here = marks.filter(i => meta(i).level === lv);
  const gaps = here.filter(i => ["window", "gap"].includes(meta(i).wall) || (meta(i).wall === "door" && (meta(i).open || editing))).map(points);
  const solid = [...marks.filter(i => meta(i).wall === "house"), ...here.filter(i => meta(i).wall === "wall")];
  return [...solid.flatMap(i => edges(points(i))).flatMap(s => cutGaps(s, gaps, dpi * 0.2)),
    ...here.filter(i => !editing && meta(i).wall === "door" && !meta(i).open).flatMap(i => edges(points(i)))];
}

// หาว่ารูปชั้น (bounds) ซ้อนกับกรอบบ้านหลังไหนมากที่สุด (บ้านรูปเว้า/รูปใหญ่กว่าบ้านก็ใช้ได้)
function bestHouse(b, houses) {
  let best = null, bestScore = 0;
  for (const h of houses) {
    const xs = h.pts.map(p => p.x), ys = h.pts.map(p => p.y);
    const w = Math.min(b.max.x, Math.max(...xs)) - Math.max(b.min.x, Math.min(...xs));
    const t = Math.min(b.max.y, Math.max(...ys)) - Math.max(b.min.y, Math.min(...ys));
    const score = (w > 0 && t > 0 ? w * t : 0) + (inPoly(b.center, h.pts) ? 1e12 : 0);
    if (score > bestScore) { best = h; bestScore = score; }
  }
  return best;
}

// ───────── วาดผลบนเครื่องของแต่ละคน ─────────
async function render() {
  if (!(await OBR.scene.isReady())) return;
  const [items, role, me, local, pm, sm, dpi] = await Promise.all([OBR.scene.items.getItems(), OBR.player.getRole(), OBR.player.getId(),
    OBR.scene.local.getItems(i => meta(i).ours), OBR.player.getMetadata(), OBR.scene.getMetadata(), OBR.scene.grid.getDpi()]);
  const look = !!pm[NS]?.look, smoke = !!sm[NS]?.smoke, preview = role === "GM" ? pm[NS]?.preview : null;
  const houses = items.filter(i => meta(i).wall === "house").map(i => ({ id: i.id, pts: points(i) }));
  const floors = await Promise.all(items.filter(i => meta(i).floor !== undefined).map(async i => {
    const b = await OBR.scene.items.getItemBounds([i.id]);
    return { item: i, level: meta(i).floor, house: bestHouse(b, houses)?.id };
  }));
  const roofImgs = await Promise.all(items.filter(i => meta(i).roof).map(async i => ({ item: i, b: await OBR.scene.items.getItemBounds([i.id]) })));
  const tokens = items.filter(i => i.layer === "CHARACTER" && i.type === "IMAGE");
  const mine = tokens.filter(t => preview ? t.id === preview : (meta(t).owner || t.createdUserId) === me);
  const gm = role === "GM" && !(preview && mine.length);
  if (role === "GM") {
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
  // โทเคนชั้นบน/ใต้ดินที่ออกนอกกรอบบ้าน (เช่น กระโดดออกทางหน้าต่าง) กลับไปอยู่ชั้น 1 อัตโนมัติ
  const fallers = tokens.filter(t => meta(t).up && (role === "GM" || mine.some(m => m.id === t.id)))
    .filter(t => { const h = houses.find(x => x.id === meta(t).up.house); return h && !inPoly(t.position, h.pts); });
  if (fallers.length) {
    await OBR.scene.items.updateItems(fallers.map(t => t.id), l => l.forEach(i => {
      const { up, ...rest } = meta(i);
      i.image = up.image; i.text = up.text; i.metadata[NS] = rest;
    }));
    OBR.notification.show(`${fallers.length > 1 ? fallers.length + " โทเคน" : "โทเคน"}ออกนอกบ้าน ลงมาอยู่ชั้น 1`);
    lastSig = ""; again = true; return;
  }
  await stairs(items, gm ? tokens.filter(t => t.lastModifiedUserId === me) : mine, dpi);

  const sig = JSON.stringify([me, level, look, smoke, preview, role, sm[NS], items.map(i => [i.id, i.lastModified])]);
  if (sig === lastSig) return;
  const out = [];
  const copy = (key, src, extra) => ({ ...src, ...extra, id: `hf-${crypto.randomUUID()}`, locked: true, disableHit: true, metadata: { [NS]: { ours: true, key } } });
  const ghost = t => out.push(copy(`ghost-${t.id}-${meta(t).up.image.url}`, t, { image: meta(t).up.image, text: meta(t).up.text, layer: "NOTE", attachedTo: t.id }));
  const up = gm ? undefined : meta(mine[0] || { metadata: {} }).up;
  const floorAt = l => floors.find(f => f.house === up.house && f.level === l);

  if (gm) tokens.filter(t => meta(t).up).forEach(ghost);
  else if (up) {
    const here = floorAt(up.level);
    const holes = items.filter(i => meta(i).wall === "hole" && meta(i).level === up.level)
      .map(i => points(i).slice(0, -1)).filter(p => houses.find(h => h.id === up.house && inPoly(p[0], h.pts)));
    const belowLevel = up.level - 1 === 0 ? -1 : up.level - 1;
    const below = look && holes.length && up.level !== 1 ? floorAt(belowLevel) : null;
    if (below) out.push(copy(`floor-${below.item.id}-under`, below.item, { layer: "ATTACHMENT", zIndex: 1, visible: true }));
    if (here) out.push(copy(`floor-${here.item.id}`, here.item, { layer: "ATTACHMENT", zIndex: 2, visible: true }));
    for (const t of tokens) {
      const u = meta(t).up;
      if (!u || u.house !== up.house) continue;
      if (u.level === up.level || (below && u.level === belowLevel && holes.some(h => inPoly(t.position, h)))) ghost(t);
    }
    if (!look) for (const p of holes) out.push(buildPath().commands(trace(p)).fillColor("#111111").fillOpacity(1)
      .strokeOpacity(0).strokeWidth(0).layer("ATTACHMENT").zIndex(3).locked(true).disableHit(true)
      .metadata({ [NS]: { ours: true, key: "hole" + JSON.stringify(p) } }).build());
  }

  // กำแพงของชั้นผู้ดู + แสงเกาะโทเคน: Owlbear คำนวณเงาเองแบบเรียลไทม์
  const marked = items.filter(i => meta(i).wall || meta(i).to);
  const viewLevel = role === "GM" && !preview ? level : up?.level ?? 1;
  const block = sm[NS]?.block !== false && !gm;
  // มุมมองจากนอกบ้าน "roof": บ้านที่ DM ตั้งรูปหลังคาไว้ ผนังไม่บังสายตา (เห็นหลังบ้าน) และรูปหลังคาปิดข้างใน
  // บ้านที่ยังไม่มีรูปหลังคาใช้แบบ "บ้านบังแมพ" ต่อไป เพื่อไม่ให้ข้างในโผล่
  const viewer = gm ? null : mine[0];
  for (const r of roofImgs) r.house = bestHouse(r.b, houses)?.id;
  const roofed = houses.filter(h => roofImgs.some(r => r.house === h.id));
  const roofView = !!viewer && !up && sm[NS]?.outside === "roof" && !houses.some(h => inPoly(viewer.position, h.pts));
  const nearRoofed = p => roofed.some(h => inPoly(p, h.pts) || edges(h.pts).some(s => segDist(p, s) < dpi * 0.25));
  const wallMarks = marked.filter(i => meta(i).wall).filter(i => {
    if (!roofView) return true;
    if (meta(i).wall === "house") return !roofed.some(h => h.id === i.id);
    const pts = points(i);
    return !(["wall", "door", "window", "gap"].includes(meta(i).wall) && nearRoofed(pts[0]) && nearRoofed(pts[pts.length - 1]));
  });
  const segs = wallSegs(wallMarks, viewLevel, dpi);
  if (roofView) for (const r of roofImgs) if (roofed.some(h => h.id === r.house))
    out.push(copy(`roof-${r.item.id}`, r.item, { layer: "ATTACHMENT", zIndex: r.item.zIndex, visible: true }));
  for (const [p, q] of segs)
    out.push(buildWall().points([p, q]).doubleSided(true).blocking(block)
      .metadata({ [NS]: { ours: true, key: `wall${block}` + JSON.stringify([p, q]) } }).build());
  const range = sm[NS]?.range || 30;
  if (!gm && !smoke) for (const t of mine.filter(t => (meta(t).up?.level ?? 1) === viewLevel))
    out.push(buildLight().position(t.position).attachedTo(t.id).disableAttachmentBehavior(["ROTATION", "VISIBLE"])
      .sourceRadius(dpi * 0.15).attenuationRadius(dpi * range).lightType("PRIMARY")
      .metadata({ [NS]: { ours: true, key: `light-${t.id}-${range}-${dpi}` } }).build());

  // จอ DM: เส้นของชั้นที่กำลังแก้ (ตัดช่องประตู/หน้าต่างแล้ว) ชั้นอื่นซ่อน
  if (role === "GM" && !preview) {
    const line = (p, q, color, dash, key) => out.push(buildCurve().points([p, q]).tension(0).closed(false).strokeColor(color)
      .strokeWidth(8).strokeDash(dash).layer("CONTROL").locked(true).disableHit(true)
      .metadata({ [NS]: { ours: true, key: key + JSON.stringify([p, q]) } }).build());
    for (const [p, q] of wallSegs(marked.filter(i => meta(i).wall), level, dpi, true)) line(p, q, COLORS.wall, [], "edit");
    for (const i of marked.filter(i => meta(i).level === level)) {
      const kind = meta(i).wall;
      if (meta(i).to) out.push(buildCurve().points(circlePts(stairAt(i), dpi * 0.3)).tension(0).closed(true)
        .fillColor("#ab4aba").fillOpacity(0.4).strokeColor("#ab4aba").layer("CONTROL").locked(true).disableHit(true)
        .metadata({ [NS]: { ours: true, key: "stair" + i.id + stairAt(i).x } }).build());
      else if (kind === "hole") edges(points(i)).forEach(([p, q]) => line(p, q, COLORS.hole, [], "edit"));
      else if (kind !== "house" && kind !== "wall") edges(points(i)).forEach(([p, q]) =>
        line(p, q, kind === "gap" ? "#888888" : COLORS[kind], kind === "gap" ? [4, 24] : meta(i).open ? [20, 20] : [], "edit" + kind + !!meta(i).open));
    }
    const want = i => (meta(i).wall === "house" || meta(i).level === level) ? (meta(i).to ? 0.4 : 0.7) : 0;
    const stale = marked.filter(i => i.visible !== false || Math.abs((meta(i).to ? i.style?.fillOpacity : i.style?.strokeOpacity) - want(i)) > 0.01);
    if (stale.length) try {
      await OBR.scene.items.updateItems(stale.map(i => i.id), l => l.forEach(i => {
        i.visible = false;
        if (meta(i).to) { i.style.fillOpacity = want(i); i.style.strokeOpacity = want(i); }
        else { i.style.strokeOpacity = want(i); i.style.fillOpacity = 0; }
      }));
    } catch (e) { console.error(e); } // ไม่ให้หมอก/กำแพงล้มไปด้วย
  }

  const have = new Set(local.map(i => meta(i).key)), want = new Set(out.map(i => meta(i).key));
  const add = out.filter(i => !have.has(meta(i).key)), drop = local.filter(i => !want.has(meta(i).key)).map(i => i.id);
  if (add.length) await OBR.scene.local.addItems(add);
  if (drop.length) await OBR.scene.local.deleteItems(drop);
  lastSig = sig;
  await OBR.player.setMetadata({ [NS + "/debug"]: { at: new Date().toLocaleTimeString(), role, gm, preview: !!preview, viewLevel, mine: mine.length,
    houses: houses.length, floors: floors.length, walls: out.filter(i => i.type === "WALL").length, lights: out.filter(i => i.type === "LIGHT").length, smoke, block, roofView,
    tokenAt: mine[0] ? [Math.round(mine[0].position.x), Math.round(mine[0].position.y)] : null,
    nearestWallInSquares: mine[0] && segs.length ? +(Math.min(...segs.map(s => segDist(mine[0].position, s))) / dpi).toFixed(2) : null } });
}

// ไอคอนบันไดและประตูเหนือโทเคน
async function stairs(items, mine, dpi) {
  let token = null, ids = [], tags = [];
  for (const t of mine) {
    const lv = meta(t).up?.level ?? 1;
    const here = items.filter(s => meta(s).to && meta(s).level === lv && Math.hypot(t.position.x - stairAt(s).x, t.position.y - stairAt(s).y) < dpi * 0.6);
    const doors = items.filter(i => meta(i).wall === "door" && meta(i).level === lv && edges(points(i)).some(s => segDist(t.position, s) < dpi * 0.8));
    const all = [...here, ...doors];
    if (all.length) { token = t; ids = all.map(s => s.id); tags = all.map(s => meta(s).to ? meta(s).to.level : meta(s).open ? "close" : "open"); break; }
  }
  const key = token ? `${token.id}:${ids}:${tags}:${Math.round(token.position.x)},${Math.round(token.position.y)}` : "";
  if (key === popup) return;
  popup = key;
  if (!token) return OBR.popover.close(NS + "/stairs");
  const at = await OBR.viewport.transformPoint({ x: token.position.x, y: token.position.y - dpi * 0.7 });
  await OBR.popover.open({ id: NS + "/stairs", width: 88 * ids.length, height: 96, hidePaper: true, disableClickAway: true,
    anchorReference: "POSITION", anchorPosition: { left: Math.round(at.x), top: Math.round(at.y) },
    anchorOrigin: { horizontal: "CENTER", vertical: "CENTER" }, transformOrigin: { horizontal: "CENTER", vertical: "BOTTOM" },
    url: new URL(`./index.html?${new URLSearchParams({ token: token.id, stairs: ids, levels: tags })}`, location.href).href });
}

async function update() {
  if (running) { again = true; return; }
  running = true;
  try { do { again = false; await render(); } while (again); }
  catch (e) {
    console.error(e);
    OBR.player.setMetadata({ [NS + "/debug"]: { error: String(e.message || JSON.stringify(e)) } });
    OBR.notification.show("House Floors: " + (e.message || JSON.stringify(e)), "ERROR");
  } finally { running = false; }
}

// ───────── เครื่องมือของ DM ─────────
const TOOL = NS + "/tool";
const COLORS = { house: "#e5484d", wall: "#f5a524", window: "#3b9eff", door: "#46a758", hole: "#ab4aba" };
const KIND_NAME = { house: "กรอบบ้าน", wall: "กำแพง", window: "หน้าต่าง", door: "ประตู", hole: "รูพื้น" };
const levelName = l => l < 0 ? "ใต้ดิน " + -l : "ชั้น " + l;
const isRect = kind => kind === "house" || kind === "hole";
const icon = name => new URL(`./${name}.svg`, location.href).href;
const marks = () => OBR.scene.items.getItems(i => meta(i).wall);
const onThisFloor = i => meta(i).level === 0 || meta(i).level === level;

// ดูดเข้ามุมช่องของกริดตามตำแหน่งกริดจริง (ปิดได้ที่แผง)
async function gridSnapper() {
  const [dpi, o] = await Promise.all([OBR.scene.grid.getDpi(), OBR.scene.grid.snapPosition({ x: 0, y: 0 }, 1, true, false)]);
  return p => snapOn ? { x: o.x + Math.round((p.x - o.x) / dpi) * dpi, y: o.y + Math.round((p.y - o.y) / dpi) * dpi } : { x: p.x, y: p.y };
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
const ptsFor = (kind, a, b) => isRect(kind) ? [{ ...a }, { x: b.x, y: a.y }, { ...b }, { x: a.x, y: b.y }] : [{ ...a }, { ...b }];
// ของที่ต้องแก้ไขภายหลังทั้งหมดใช้ชนิด CURVE เพราะ Owlbear ปฏิเสธการอัปเดตเส้น LINE
function shape(kind, a, b) {
  return buildCurve().points(ptsFor(kind, a, b)).tension(0).closed(isRect(kind)).fillOpacity(0)
    .strokeColor(COLORS[kind]).strokeWidth(8).layer("DRAWING").locked(true)
    .metadata({ [NS]: { wall: kind, level: kind === "house" ? 0 : level } }).build();
}
const stairAt = s => meta(s).at || s.position; // รุ่นเก่าเก็บจุดบันไดไว้ที่ position
const circlePts = (c, r) => [...Array(12)].map((_, i) => ({ x: c.x + Math.cos(i * Math.PI / 6) * r, y: c.y + Math.sin(i * Math.PI / 6) * r }));
async function toggleDoor(p) {
  const n = await nearest(p, i => meta(i).wall === "door" && meta(i).level === level);
  if (!n || n.d > (await OBR.scene.grid.getDpi()) * 0.5)
    return void OBR.notification.show(`ไม่เจอประตูตรงนี้ (กำลังแก้ ${levelName(level)})`, "WARNING");
  const open = !meta(n.item).open;
  await OBR.scene.items.updateItems([n.item.id], l => l.forEach(i => { i.metadata[NS] = { ...meta(i), open }; }));
  OBR.notification.show(open ? "เปิดประตู" : "ปิดประตู");
}
// แถบบอกชั้น/โหมดมุมจอ ขณะเปิดเครื่องมือ
async function hud() {
  if ((await OBR.tool.getActiveTool()) !== TOOL) return OBR.popover.close(NS + "/hud");
  await OBR.popover.open({ id: NS + "/hud", width: 460, height: 44, hidePaper: true, disableClickAway: true,
    anchorReference: "POSITION", anchorPosition: { left: Math.round((await OBR.viewport.getWidth()) / 2), top: 64 },
    anchorOrigin: { horizontal: "CENTER", vertical: "TOP" }, transformOrigin: { horizontal: "CENTER", vertical: "TOP" },
    url: new URL("./index.html?hud=1", location.href).href });
}

async function createTools() {
  const only = { activeTools: [TOOL] };
  await OBR.tool.create({ id: TOOL, icons: [{ icon: icon("icon"), label: "House Floors", filter: { roles: ["GM"] } }], defaultMode: TOOL + "/house" });

  for (const [kind, label] of [["house","ลากกรอบบ้าน"],["wall","กำแพงใน"],["window","หน้าต่าง (ลากทับกำแพง)"],["door","ประตู (ลากทับกำแพง คลิกเพื่อเปิด/ปิด)"],["hole","รูพื้น (ของชั้นที่แก้อยู่)"]]) {
    await OBR.tool.createMode({
      id: `${TOOL}/${kind}`, icons: [{ icon: icon(kind), label, filter: only }], cursors: [{ cursor: "crosshair" }],
      onToolDragStart: (_, e) => {
        const d = drag = {};
        d.ready = (async () => {
          const [dpi, all, gs] = await Promise.all([OBR.scene.grid.getDpi(), marks(), gridSnapper()]);
          const walls = all.filter(i => onThisFloor(i) && ["house", "wall"].includes(meta(i).wall)).flatMap(i => edges(points(i)));
          const closest = (p, max) => walls.filter(s => segDist(p, s) < max).sort((a, b) => segDist(p, a) - segDist(p, b))[0];
          const opening = kind === "window" || kind === "door";
          // ประตู/หน้าต่าง: ยึดกำแพงเส้นที่เริ่มลาก ปลายอีกด้านจึงไม่หลุดออกจากกำแพง
          const host = opening ? closest(e.pointerPosition, dpi * 0.7) : null;
          if (opening && !host) {
            drag = null;
            return void OBR.notification.show(`เริ่มลากบนกำแพง (ตอนนี้กำลังแก้ ${levelName(level)})`, "WARNING");
          }
          d.snap = p => {
            if (host) return onSeg(p, host);
            const near = kind === "wall" && closest(p, dpi * 0.25);
            return near ? onSeg(p, near) : gs(p);
          };
          d.start = d.end = d.snap(e.pointerPosition);
          [d.update, d.stop] = await OBR.interaction.startItemInteraction(shape(kind, d.start, d.start));
        })();
      },
      onToolDragMove: (_, e) => {
        const d = drag;
        if (!d?.update) return;
        d.end = d.snap(e.pointerPosition);
        d.update(item => { item.points = ptsFor(kind, d.start, d.end); });
      },
      onToolDragEnd: async (_, e) => {
        const d = drag; drag = null;
        if (!d) return;
        await d.ready;
        if (!d.snap) return;
        d.end = d.snap(e.pointerPosition);
        d.stop();
        if (Math.hypot(d.end.x - d.start.x, d.end.y - d.start.y) < (await OBR.scene.grid.getDpi()) * 0.3) {
          if (kind === "door") await toggleDoor(e.pointerPosition); // คลิกสั้นๆ บนประตู = เปิด/ปิด
          return;
        }
        if (kind === "window" || kind === "door") { // ลากทับของเดิม = แทนที่
          const mid = { x: (d.start.x + d.end.x) / 2, y: (d.start.y + d.end.y) / 2 };
          const old = (await marks()).filter(i => ["window", "door", "gap"].includes(meta(i).wall) && meta(i).level === level
            && edges(points(i)).some(s => segDist(mid, s) < 10));
          if (old.length) await OBR.scene.items.deleteItems(old.map(i => i.id));
        }
        const item = shape(kind, d.start, d.end);
        item.visible = false;
        await OBR.scene.items.addItems([item]);
        OBR.notification.show(`เพิ่ม${KIND_NAME[kind]} (${kind === "house" ? "ทุกชั้น" : levelName(level)})`);
      },
      onToolDragCancel: async () => { const d = drag; drag = null; await d?.ready; d?.stop?.(); },
      onToolClick: (_, e) => { if (kind === "door") toggleDoor(e.pointerPosition).catch(console.error); },
    });
  }

  // หลายเหลี่ยม: คลิกทีละมุม Enter/ดับเบิลคลิก = เสร็จ, Backspace = ลบมุม, Esc = ยกเลิก
  const polyMode = async (id, kind, label, iconName) => {
    let pts = [], preview = null, queue = Promise.resolve(), moving = false, gs = null;
    const run = fn => (queue = queue.then(fn).catch(console.error));
    const curve = (p, closed) => buildCurve().points(p).tension(0).closed(closed).fillOpacity(0)
      .strokeColor(COLORS[kind]).strokeWidth(8).layer("DRAWING").locked(true)
      .metadata({ [NS]: { wall: kind, level: kind === "house" ? 0 : level } }).build();
    const show = async p => {
      if (!preview) { const c = curve(p, false); preview = c.id; await OBR.scene.local.addItems([c]); }
      else await OBR.scene.local.updateItems([preview], l => l.forEach(i => { i.points = p; }));
    };
    const reset = async () => { if (preview) await OBR.scene.local.deleteItems([preview]); pts = []; preview = null; };
    const finish = async () => {
      if (pts.length < (kind === "house" ? 3 : 2)) return;
      const item = curve(pts, kind === "house");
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
        const ref = kind === "house" ? pts[0] : pts[pts.length - 1];
        if (pts.length >= (kind === "house" ? 3 : 2) && Math.hypot(p.x - ref.x, p.y - ref.y) < dpi * 0.25) return finish();
        if (kind === "wall") { // ปลายกำแพงดูดเข้าหากำแพงเดิม
          const n = await nearest(e.pointerPosition, i => onThisFloor(i) && ["house", "wall"].includes(meta(i).wall));
          if (n && n.d < dpi * 0.25) p = onSeg(e.pointerPosition, n.seg);
        }
        pts.push(p);
        await show([...pts]);
      }); },
      onToolDoubleClick: () => { run(finish); },
      onToolMove: (_, e) => {
        if (!pts.length || moving) return;
        moving = true;
        run(() => pts.length ? show([...pts, gs ? gs(e.pointerPosition) : e.pointerPosition]) : null).then(() => { moving = false; });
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

  // บันได: คลิกจุดขึ้น เลือกชั้นปลายทางด้วยลูกศร แล้วคลิกจุดที่จะไปโผล่
  let from = null;
  await OBR.tool.createMode({ id: TOOL + "/stairs", icons: [{ icon: icon("stairs"), label: "บันได (คลิกต้นทาง แล้วคลิกปลายทาง)", filter: only }],
    cursors: [{ cursor: "crosshair" }],
    onToolClick: async (_, e) => {
      const p = { x: e.pointerPosition.x, y: e.pointerPosition.y };
      if (!from) {
        from = { p, level };
        return void OBR.notification.show("กดลูกศรเลือกชั้นปลายทาง แล้วคลิกจุดที่จะไปโผล่");
      }
      const [dpi, all] = await Promise.all([OBR.scene.grid.getDpi(), marks()]);
      const house = [from.p, p].map(q => all.filter(h => meta(h).wall === "house").find(h => inPoly(q, points(h)))).find(Boolean);
      if (!house) return void OBR.notification.show("จุดบันไดอย่างน้อยหนึ่งจุดต้องอยู่ในกรอบบ้าน", "WARNING");
      const mark = (at, lv, to) => {
        const m = buildCurve().points(circlePts(at, dpi * 0.3)).tension(0).closed(true).fillColor("#ab4aba").fillOpacity(0.4)
          .strokeColor("#ab4aba").layer("DRAWING").locked(true).metadata({ [NS]: { stairs: true, level: lv, at, to: { ...to, house: house.id } } }).build();
        m.visible = false;
        return m;
      };
      await OBR.scene.items.addItems([mark(from.p, from.level, { ...p, level }), mark(p, level, { ...from.p, level: from.level })]);
      from = null;
      OBR.notification.show("เชื่อมบันไดแล้ว");
    },
    onDeactivate: () => { from = null; } });

  // ลบ: ประตู/หน้าต่าง -> กลายเป็นช่องโหว่ (ไม่มีกำแพง) / ช่องโหว่ -> คืนกำแพง / อย่างอื่นลบทิ้ง
  await OBR.tool.createMode({ id: TOOL + "/erase", icons: [{ icon: icon("erase"), label: "ลบ", filter: only }], cursors: [{ cursor: "pointer" }],
    onToolClick: async (_, e) => {
      const d = await OBR.scene.grid.getDpi();
      const stair = (await OBR.scene.items.getItems(i => meta(i).to && meta(i).level === level))
        .find(i => Math.hypot(stairAt(i).x - e.pointerPosition.x, stairAt(i).y - e.pointerPosition.y) < d * 0.4);
      if (stair) return void OBR.scene.items.deleteItems([stair.id]);
      const opening = await nearest(e.pointerPosition, i => onThisFloor(i) && ["window", "door", "gap"].includes(meta(i).wall));
      if (opening && opening.d < d * 0.3) {
        if (meta(opening.item).wall === "gap") return void OBR.scene.items.deleteItems([opening.item.id]);
        return void OBR.scene.items.updateItems([opening.item.id], l => l.forEach(i => {
          i.metadata[NS] = { wall: "gap", level: meta(i).level }; i.style.strokeColor = "#888888"; i.style.strokeDash = [4, 24];
        }));
      }
      const n = await nearest(e.pointerPosition, onThisFloor);
      if (n && n.d < d * 0.3) await OBR.scene.items.deleteItems([n.item.id]);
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

OBR.onReady(() => {
  OBR.scene.items.onChange(update);
  OBR.scene.onMetadataChange(update);
  OBR.scene.onReadyChange(() => { lastSig = ""; popup = ""; update(); });
  OBR.player.onChange(p => {
    snapOn = p.metadata[NS + "/snap"] !== false;
    const lv = p.metadata[NS + "/level"];
    if (Number.isInteger(lv) && lv !== 0) level = lv;
    update();
  });
  OBR.tool.onToolChange(() => hud().catch(console.error));
  OBR.player.getMetadata().then(m => { snapOn = m[NS + "/snap"] !== false; });
  OBR.player.setMetadata({ [NS + "/level"]: 1 });
  OBR.player.getRole().then(async r => {
    if (r !== "GM") return;
    OBR.notification.show(`House Floors ${VERSION} พร้อมใช้งาน`);
    if (await OBR.scene.isReady() && !(await OBR.scene.fog.getFilled())) OBR.notification.show("ความมืดยังปิดอยู่ เปิดได้ที่แผง House Floors", "WARNING");
  });
  update();
  createTools().catch(e => OBR.notification.show("House Floors: " + e.message, "ERROR"));
});
