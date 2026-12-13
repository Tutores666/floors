import OBR, { buildPath, buildWall, buildLine, buildCurve, buildShape, Command } from "https://cdn.jsdelivr.net/npm/@owlbear-rodeo/sdk@3.1.0/+esm";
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

// ตัดช่องหน้าต่าง/ประตูเปิดออกจากผนัง
function cutGaps([a, b], gaps, tol) {
  const dx = b.x-a.x, dy = b.y-a.y, len = dx*dx + dy*dy || 1;
  const at = t => ({ x: a.x + t*dx, y: a.y + t*dy });
  const holes = gaps.filter(g => g.every(p => segDist(p, [{x:a.x-dx*9,y:a.y-dy*9},{x:b.x+dx*9,y:b.y+dy*9}]) < tol))
    .map(g => g.map(p => ((p.x-a.x)*dx + (p.y-a.y)*dy) / len).sort((x, y) => x - y)).sort((x, y) => x[0] - y[0]);
  const out = []; let t = 0;
  for (const [s, e] of holes) { if (s > t && t < 1) out.push([at(t), at(Math.min(s, 1))]); t = Math.max(t, e); }
  if (t < 1) out.push([at(t), b]);
  return out;
}
// รูปหลายเหลี่ยมที่มองเห็นจากจุด o (ยิงเส้นไปที่ปลายผนังทุกจุด)
function visible(o, segs) {
  const angles = segs.flatMap(s => s.flatMap(p => { const a = Math.atan2(p.y-o.y, p.x-o.x); return [a-1e-4, a+1e-4]; })).sort((a, b) => a - b);
  return angles.map(a => {
    const dx = Math.cos(a), dy = Math.sin(a); let best = 1e7;
    for (const [c, d] of segs) {
      const ex = d.x-c.x, ey = d.y-c.y, den = dx*ey - dy*ex;
      if (!den) continue;
      const t = ((c.x-o.x)*ey - (c.y-o.y)*ex) / den, u = ((c.x-o.x)*dy - (c.y-o.y)*dx) / den;
      if (t > 0 && t < best && u >= 0 && u <= 1) best = t;
    }
    return { x: o.x + dx*best, y: o.y + dy*best };
  });
}
// ตัดรูป subject ให้เหลือเฉพาะส่วนในบ้าน (บ้านเป็นสี่เหลี่ยม)
function clip(subject, win) {
  const sign = Math.sign(win.reduce((s, a, i) => { const b = win[(i+1) % win.length]; return s + a.x*b.y - b.x*a.y; }, 0));
  return win.reduce((poly, a, i) => {
    const b = win[(i+1) % win.length];
    const side = p => sign * ((b.x-a.x)*(p.y-a.y) - (b.y-a.y)*(p.x-a.x));
    return poly.flatMap((p, j) => {
      const q = poly[(j+1) % poly.length], sp = side(p), sq = side(q), r = sp >= 0 ? [p] : [];
      if ((sp >= 0) !== (sq >= 0)) { const t = sp / (sp - sq); r.push({ x: p.x + t*(q.x-p.x), y: p.y + t*(q.y-p.y) }); }
      return r;
    });
  }, subject);
}
// แบ่งบ้าน (รูปเว้าได้) เป็นสามเหลี่ยม เพื่อใช้ตัดกับแนวสายตา
function triangles(poly) {
  const cross = (a, b, c) => (b.x-a.x)*(c.y-a.y) - (b.y-a.y)*(c.x-a.x);
  const p = [...poly], out = [];
  const dir = Math.sign(p.reduce((s, a, i) => { const b = p[(i+1) % p.length]; return s + a.x*b.y - b.x*a.y; }, 0));
  while (p.length > 3) {
    const n = p.length;
    let i = p.findIndex((b, k) => {
      const a = p[(k+n-1) % n], c = p[(k+1) % n];
      return dir * cross(a, b, c) > 0 && !p.some(q => q !== a && q !== b && q !== c && inPoly(q, [a, b, c]));
    });
    if (i < 0) i = 0;
    out.push([p[(i+n-1) % n], p[i], p[(i+1) % n]]);
    p.splice(i, 1);
  }
  return [...out, p];
}
const trace = pts => pts.length < 3 ? [] : [...pts.map((p, i) => [i ? Command.LINE : Command.MOVE, Math.round(p.x), Math.round(p.y)]), [Command.CLOSE]];

// ผนังที่บังสายตาของชั้นนั้น (ตัดช่องหน้าต่าง/ประตูเปิดแล้ว)
function wallSegs(marks, level, dpi) {
  const here = marks.filter(i => meta(i).level === level);
  const gaps = here.filter(i => meta(i).wall === "window" || (meta(i).wall === "door" && meta(i).open)).map(points);
  const solid = [...marks.filter(i => meta(i).wall === "house"), ...here.filter(i => meta(i).wall === "wall")];
  return [...solid.flatMap(i => edges(points(i))).flatMap(s => cutGaps(s, gaps, dpi * 0.2)),
    ...here.filter(i => meta(i).wall === "door" && !meta(i).open).flatMap(i => edges(points(i)))];
}

async function darkness(items, mine) {
  const marks = items.filter(i => meta(i).wall);
  const maps = items.filter(i => i.layer === "MAP" && i.type === "IMAGE" && meta(i).floor === undefined);
  const token = mine[0];
  if (!token || !marks.length || !maps.length) return null;
  const [dpi, b] = await Promise.all([OBR.scene.grid.getDpi(), OBR.scene.items.getItemBounds(maps.map(m => m.id))]);
  const houses = marks.filter(i => meta(i).wall === "house").map(i => points(i).slice(0, -1));
  const level = meta(token).up?.level ?? 1;
  const corners = [b.min, {x:b.max.x,y:b.min.y}, b.max, {x:b.min.x,y:b.max.y}];
  const view = visible(token.position, [...wallSegs(marks, level, dpi), ...edges([...corners, corners[0]])]);
  const outside = level === 1 && !houses.some(h => inPoly(token.position, h));
  // อยู่นอกบ้าน: มืดเฉพาะในบ้านส่วนที่มองไม่ถึง / อยู่ในบ้าน: มืดทุกอย่างนอกแนวสายตา
  return outside ? houses.flatMap(h => [...trace(h), ...triangles(h).flatMap(t => trace(clip(view, t)))]) : [...trace(corners), ...trace(view)];
}

async function render() {
  if (!(await OBR.scene.isReady())) return;
  const [items, role, me, local, pm] = await Promise.all([OBR.scene.items.getItems(), OBR.player.getRole(),
    OBR.player.getId(), OBR.scene.local.getItems(i => meta(i).ours), OBR.player.getMetadata()]);
  const look = !!pm[NS]?.look;
  const smoke = !!(await OBR.scene.getMetadata())[NS]?.smoke;
  const preview = role === "GM" ? pm[NS]?.preview : null; // DM ดูแทนโทเคน
  const houses = items.filter(i => meta(i).wall === "house").map(i => ({ id: i.id, pts: points(i) }));
  const floors = await Promise.all(items.filter(i => meta(i).floor !== undefined).map(async i => {
    const c = (await OBR.scene.items.getItemBounds([i.id])).center;
    return { item: i, level: meta(i).floor, house: houses.find(h => inPoly(c, h.pts))?.id };
  }));
  const tokens = items.filter(i => i.layer === "CHARACTER" && i.type === "IMAGE");
  const mine = tokens.filter(t => preview ? t.id === preview : (meta(t).owner || t.createdUserId) === me);
  const gm = role === "GM" && !(preview && mine.length);
  await stairs(items, floors, houses, role === "GM" ? [] : mine);

  const sig = JSON.stringify([look, smoke, preview, role, items.map(i => [i.id, i.lastModified])]);
  if (sig === lastSig) return;
  const out = [];
  const copy = (key, src, extra) => ({ ...src, ...extra, id: `hf-${crypto.randomUUID()}`,
    locked: true, disableHit: true, metadata: { [NS]: { ours: true, key } } });
  const ghost = t => out.push(copy(`ghost-${t.id}-${meta(t).up.image.url}`, t,
    { image: meta(t).up.image, text: meta(t).up.text, layer: "NOTE", attachedTo: t.id }));
  const up = gm ? undefined : meta(mine[0] || { metadata: {} }).up;
  const floorAt = level => floors.find(f => f.house === up.house && f.level === level);

  if (gm) tokens.filter(t => meta(t).up).forEach(ghost);
  else if (up) {
    const here = floorAt(up.level);
    const holes = items.filter(i => meta(i).wall === "hole" && meta(i).level === up.level)
      .map(i => points(i).slice(0, -1)).filter(p => houses.find(h => h.id === up.house && inPoly(p[0], h.pts)));
    const belowLevel = up.level - 1 === 0 ? -1 : up.level - 1;
    const below = look && holes.length && up.level !== 1 ? floorAt(belowLevel) : null;
    // ชั้นล่างวางไว้ใต้ชั้นปัจจุบัน จึงเห็นผ่านส่วนโปร่งใสของรูเท่านั้น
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
  const cmds = !gm && !smoke ? await darkness(items, mine) : null;
  // โหมด Smoke: ใส่กำแพงเฉพาะชั้นของผู้ดูลงในเครื่องของเขา ความมืดให้ Smoke จัดการ
  if (smoke) {
    const dpi = await OBR.scene.grid.getDpi();
    for (const [p, q] of wallSegs(items.filter(i => meta(i).wall), up?.level ?? 1, dpi))
      out.push(buildWall().points([p, q]).metadata({ [NS]: { ours: true, key: "wall" + JSON.stringify([p, q]) } }).build());
  }
  if (cmds?.length) out.push(buildPath().commands(cmds).fillRule("evenodd").fillColor("#000000").fillOpacity(1)
    .strokeOpacity(0).strokeWidth(0).layer("POINTER").locked(true).disableHit(true)
    .metadata({ [NS]: { ours: true, key: "dark" + JSON.stringify(cmds) } }).build());
  const have = new Set(local.map(i => meta(i).key)), want = new Set(out.map(i => meta(i).key));
  const add = out.filter(i => !have.has(meta(i).key)), drop = local.filter(i => !want.has(meta(i).key)).map(i => i.id);
  if (add.length) await OBR.scene.local.addItems(add);
  if (drop.length) await OBR.scene.local.deleteItems(drop);
  lastSig = sig;
}

async function stairs(items, floors, houses, mine) {
  let found = null;
  for (const s of items.filter(i => meta(i).stairs)) {
    const b = await OBR.scene.items.getItemBounds([s.id]);
    const t = mine.find(t => t.position.x >= b.min.x && t.position.x <= b.max.x && t.position.y >= b.min.y && t.position.y <= b.max.y);
    const house = houses.find(h => inPoly(b.center, h.pts));
    if (!t || !house) continue;
    const levels = [...new Set([1, ...floors.filter(f => f.house === house.id).map(f => f.level)])].sort((a, b) => a - b);
    const i = levels.indexOf(meta(t).up?.level ?? 1);
    found = { token: t.id, house: house.id, up: levels[i + 1] ?? "", down: levels[i - 1] ?? "" };
  }
  const key = found ? JSON.stringify(found) : "";
  if (key === popup) return;
  popup = key;
  if (!found) return OBR.popover.close(NS + "/stairs");
  await OBR.popover.open({ id: NS + "/stairs", width: 220, height: 110, disableClickAway: true,
    url: new URL(`./index.html?${new URLSearchParams(found)}`, location.href).href });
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
const COLORS = { house: "#e5484d", wall: "#f5a524", window: "#3b9eff", door: "#46a758", hole: "#ab4aba" };
const isRect = kind => kind === "house" || kind === "hole";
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
  const builder = isRect(kind)
    ? buildShape().shapeType("RECTANGLE").position({ x: Math.min(a.x, b.x), y: Math.min(a.y, b.y) })
        .width(Math.abs(b.x - a.x)).height(Math.abs(b.y - a.y)).fillOpacity(0)
    : buildLine().startPosition(a).endPosition(b);
  return builder.strokeColor(COLORS[kind]).strokeWidth(8).layer("DRAWING").locked(true).metadata(data).build();
}

async function createTools() {
  const only = { activeTools: [TOOL] };
  await OBR.tool.create({ id: TOOL, icons: [{ icon: icon("icon"), label: "House Floors", filter: { roles: ["GM"] } }],
    defaultMode: TOOL + "/house" });

  for (const [kind, label] of [["house","ลากกรอบบ้าน"],["wall","กำแพงใน"],["window","หน้าต่าง"],["door","ประตู (คลิกเพื่อเปิด/ปิด)"],["hole","รูพื้น (ของชั้นที่กำลังแก้)"]]) {
    await OBR.tool.createMode({
      id: `${TOOL}/${kind}`, icons: [{ icon: icon(kind), label, filter: only }], cursors: [{ cursor: "crosshair" }],
      onToolDragStart: (_, e) => {
        const d = drag = {};
        d.ready = (async () => {
          const [dpi, all] = await Promise.all([OBR.scene.grid.getDpi(), marks()]);
          const walls = all.filter(i => onThisFloor(i) && ["house", "wall"].includes(meta(i).wall)).flatMap(i => edges(points(i)));
          d.snap = p => {
            if (kind === "window" || kind === "door") {
              let best = null;
              for (const [a, b] of walls) {
                const dist = segDist(p, [a, b]);
                if (dist < dpi * 0.4 && (!best || dist < best.dist)) {
                  const dx = b.x-a.x, dy = b.y-a.y, t = Math.max(0, Math.min(1, ((p.x-a.x)*dx + (p.y-a.y)*dy) / (dx*dx + dy*dy || 1)));
                  best = { dist, x: a.x + t*dx, y: a.y + t*dy };
                }
              }
              if (best) return { x: best.x, y: best.y };
            }
            const g = dpi / 2;
            return { x: Math.round(p.x / g) * g, y: Math.round(p.y / g) * g };
          };
          d.start = d.end = d.snap(e.pointerPosition);
          [d.update, d.stop] = await OBR.interaction.startItemInteraction(shape(kind, d.start, d.start));
        })();
      },
      onToolDragMove: (_, e) => {
        const d = drag;
        if (!d?.update) return;
        d.end = d.snap(e.pointerPosition);
        d.update(item => {
          if (!isRect(kind)) item.endPosition = d.end;
          else {
            item.position = { x: Math.min(d.start.x, d.end.x), y: Math.min(d.start.y, d.end.y) };
            item.width = Math.abs(d.end.x - d.start.x); item.height = Math.abs(d.end.y - d.start.y);
          }
        });
      },
      onToolDragEnd: async (_, e) => {
        const d = drag; drag = null;
        if (!d) return;
        await d.ready;
        d.end = d.snap(e.pointerPosition);
        d.stop();
        if (Math.hypot(d.end.x - d.start.x, d.end.y - d.start.y) < 5) return;
        const item = shape(kind, d.start, d.end);
        item.visible = false;
        await OBR.scene.items.addItems([item]);
      },
      onToolDragCancel: async () => {
        const d = drag; drag = null;
        await d?.ready; d?.stop?.();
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
  // กรอบบ้านหลายเหลี่ยม: คลิกทีละมุม คลิกจุดแรกซ้ำหรือกด Enter เพื่อปิดรูป
  let pts = [], preview = null, queue = Promise.resolve();
  const run = fn => (queue = queue.then(fn).catch(console.error));
  const curve = (p, closed) => buildCurve().points(p).tension(0).closed(closed).fillOpacity(0)
    .strokeColor(COLORS.house).strokeWidth(8).layer("DRAWING").locked(true)
    .metadata({ [NS]: { wall: "house", level: 0 } }).build();
  const show = async p => {
    if (!preview) { const c = curve(p, false); preview = c.id; await OBR.scene.local.addItems([c]); }
    else await OBR.scene.local.updateItems([preview], l => l.forEach(i => { i.points = p; }));
  };
  const reset = async () => {
    if (preview) await OBR.scene.local.deleteItems([preview]);
    pts = []; preview = null;
  };
  const finish = async () => {
    if (pts.length < 3) return;
    const item = curve(pts, true);
    item.visible = false;
    await OBR.scene.items.addItems([item]);
    await reset();
  };
  let moving = false;
  await OBR.tool.createMode({ id: TOOL + "/poly", icons: [{ icon: icon("poly"), label: "กรอบบ้านหลายเหลี่ยม (คลิกทีละมุม)", filter: only }],
    cursors: [{ cursor: "crosshair" }],
    onToolClick: (_, e) => { run(async () => {
      const p = { x: e.pointerPosition.x, y: e.pointerPosition.y };
      const dpi = await OBR.scene.grid.getDpi();
      if (pts.length > 2 && Math.hypot(p.x - pts[0].x, p.y - pts[0].y) < dpi * 0.25) return finish();
      pts.push(p);
      await show([...pts]);
    }); },
    onToolMove: (_, e) => {
      if (!pts.length || moving) return;
      moving = true;
      run(() => pts.length ? show([...pts, e.pointerPosition]) : null).then(() => { moving = false; });
    },
    onKeyDown: (_, e) => {
      if (e.key === "Enter") run(finish);
      if (e.key === "Escape") run(reset);
      if (e.key === "Backspace") run(async () => { pts.pop(); if (pts.length) await show([...pts]); else await reset(); });
    },
    onDeactivate: () => { run(reset); } });

  await OBR.tool.createMode({ id: TOOL + "/erase", icons: [{ icon: icon("erase"), label: "ลบ", filter: only }],
    cursors: [{ cursor: "pointer" }],
    onToolClick: async (_, e) => {
      const n = await nearest(e.pointerPosition, onThisFloor);
      if (n && n.d < (await OBR.scene.grid.getDpi()) * 0.3) await OBR.scene.items.deleteItems([n.item.id]);
    } });
  for (const [name, step] of [["up", 1], ["down", -1]]) await OBR.tool.createAction({ id: `${TOOL}/${name}`,
    icons: [{ icon: icon(name), label: step > 0 ? "แก้ชั้นที่สูงขึ้น" : "แก้ชั้นที่ต่ำลง", filter: only }],
    onClick: () => { level = level + step || step; OBR.notification.show("กำลังแก้ " + (level < 0 ? "ใต้ดิน " + -level : "ชั้น " + level)); } });
}

OBR.onReady(() => {
  OBR.scene.items.onChange(update);
  OBR.scene.onMetadataChange(update);
  OBR.scene.onReadyChange(() => { lastSig = ""; popup = ""; update(); });
  OBR.player.onChange(update);
  update();
  createTools().catch(e => OBR.notification.show("House Floors: " + e.message, "ERROR"));
});
