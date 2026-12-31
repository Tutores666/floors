// ส่วนที่ bg.js และ index.html ใช้ร่วมกัน: หาตัวบ้านอัตโนมัติ และย้ายโทเคนข้ามชั้น
export const NS = "local.house-floors2";
const meta = i => i.metadata[NS] || {};

export function inPoly(p, poly) {
  let inside = false;
  for (let i = 0, j = poly.length - 1; i < poly.length; j = i++) {
    const a = poly[i], b = poly[j];
    if ((a.y > p.y) !== (b.y > p.y) && p.x < (b.x-a.x)*(p.y-a.y)/(b.y-a.y) + a.x) inside = !inside;
  }
  return inside;
}
const box = pts => {
  const xs = pts.map(p => p.x), ys = pts.map(p => p.y);
  return { x0: Math.min(...xs), x1: Math.max(...xs), y0: Math.min(...ys), y1: Math.max(...ys) };
};
function framePts(h) {   // กรอบบ้านที่ DM วาดเอง (ไม่บังคับ)
  const pts = h.type === "CURVE" ? h.points.map(v => [v.x, v.y]) : [[0,0],[h.width,0],[h.width,h.height],[0,h.height]];
  const r = (h.rotation || 0) * Math.PI / 180, c = Math.cos(r), s = Math.sin(r);
  return pts.map(([x, y]) => { x *= h.scale.x; y *= h.scale.y; return { x: h.position.x + x*c - y*s, y: h.position.y + x*s + y*c }; });
}
function node(item, pts) {
  const b = box(pts);
  return { item, pts, b, center: { x: (b.x0+b.x1)/2, y: (b.y0+b.y1)/2 }, area: (b.x1-b.x0) * (b.y1-b.y0) };
}
// สองชิ้นเป็นบ้านหลังเดียวกันไหม: จุดกลางของชิ้นหนึ่งอยู่ในอีกชิ้น หรือทับกันเกินครึ่งของชิ้นเล็ก
function overlap(a, b) {
  const w = Math.min(a.b.x1, b.b.x1) - Math.max(a.b.x0, b.b.x0), h = Math.min(a.b.y1, b.b.y1) - Math.max(a.b.y0, b.b.y0);
  if (w <= 0 || h <= 0) return 0;
  const share = w * h / (Math.min(a.area, b.area) || 1);
  return inPoly(a.center, b.pts) || inPoly(b.center, a.pts) || share > 0.5 ? share : 0;
}
const nearPoly = (p, pts, tol) => inPoly(p, pts) || pts.some((a, i) => {
  const b = pts[(i+1) % pts.length], dx = b.x-a.x, dy = b.y-a.y;
  const t = Math.max(0, Math.min(1, ((p.x-a.x)*dx + (p.y-a.y)*dy) / (dx*dx + dy*dy || 1)));
  return Math.hypot(p.x - a.x - t*dx, p.y - a.y - t*dy) <= tol;
});

// อ่านความโปร่งใสของรูป (ย่อไม่เกิน 512px) อ่านไม่ได้ = ใช้กรอบสี่เหลี่ยมของรูป
const masks = new Map(), bounds = new Map();
async function boundsOf(OBR, i, dpi) {
  const key = `${i.id}:${i.lastModified}:${dpi}`;
  if (!bounds.has(key)) {
    bounds.set(key, await OBR.scene.items.getItemBounds([i.id]));
    if (bounds.size > 300) bounds.delete(bounds.keys().next().value);
  }
  return bounds.get(key);
}
export let maskFailed = false;
function loadMask(url) {
  if (!masks.has(url)) masks.set(url, (async () => {
    const res = await fetch(url, { mode: "cors" });
    if (!res.ok) throw new Error(res.status);
    const bmp = await createImageBitmap(await res.blob()), k = Math.min(1, 512 / Math.max(bmp.width, bmp.height));
    const w = Math.max(1, Math.round(bmp.width * k)), h = Math.max(1, Math.round(bmp.height * k));
    const ctx = new OffscreenCanvas(w, h).getContext("2d", { willReadFrequently: true });
    ctx.drawImage(bmp, 0, 0, w, h);
    const rgba = ctx.getImageData(0, 0, w, h).data, a = new Uint8Array(w * h);
    for (let i = 0; i < a.length; i++) a[i] = rgba[i*4+3] > 16 ? 1 : 0;
    return { w, h, a };
  })().catch(e => { console.warn("อ่านความโปร่งใสของรูปไม่ได้", url, e); maskFailed = true; return null; }));
  return masks.get(url);
}
function solidAt(item, mask, dpi, p) {
  const r = -(item.rotation || 0) * Math.PI / 180, dx = p.x - item.position.x, dy = p.y - item.position.y;
  const x = (dx*Math.cos(r) - dy*Math.sin(r)) / item.scale.x * item.grid.dpi / dpi + item.grid.offset.x;
  const y = (dx*Math.sin(r) + dy*Math.cos(r)) / item.scale.y * item.grid.dpi / dpi + item.grid.offset.y;
  const mx = Math.floor(x / item.image.width * mask.w), my = Math.floor(y / item.image.height * mask.h);
  return mx >= 0 && my >= 0 && mx < mask.w && my < mask.h && mask.a[my * mask.w + mx] === 1;
}
// p อยู่บนชิ้นนี้ไหม (เผื่อขอบ tol)
function covers(n, p, tol = 0) {
  if (n.areas) return n.areas.some(a => nearPoly(p, a, tol));
  // จุดอยู่นอกกรอบรูปชัดๆ ไม่ต้องวัดระยะทุกด้าน
  if (p.x < n.b.x0 - tol || p.x > n.b.x1 + tol || p.y < n.b.y0 - tol || p.y > n.b.y1 + tol) return false;
  if (!nearPoly(p, n.pts, tol)) return false;
  if (!n.mask) return true;
  const near = tol ? [...Array(8)].map((_, i) => ({ x: p.x + Math.cos(i*Math.PI/4)*tol, y: p.y + Math.sin(i*Math.PI/4)*tol })) : [];
  return [p, ...near].some(q => solidAt(n.item, n.mask, n.dpi, q));
}

// บ้าน = รูปชั้น/หลังคาที่ซ้อนกัน (+ กรอบบ้านถ้ามี) แต่ละชั้นใหญ่ไม่เท่ากันได้
export async function findHouses(OBR, items) {
  const houses = [], dpi = await OBR.scene.grid.getDpi();
  const areas = items.filter(i => meta(i).wall === "area").map(i => node(i, framePts(i)));
  const add = (house, n) => { house.parts.push(n); house.ids.add(n.item.id); };
  const create = n => { const h = { parts: [], ids: new Set() }; add(h, n); houses.push(h); return h; };
  for (const i of items.filter(i => meta(i).wall === "house")) create(node(i, framePts(i)));
  const used = new Set();
  const images = async pred => Promise.all(items.filter(pred).map(async i => {
    const { min, max } = await boundsOf(OBR, i, dpi);
    const n = node(i, [{ x: min.x, y: min.y }, { x: max.x, y: min.y }, { x: max.x, y: max.y }, { x: min.x, y: max.y }]);
    if (i.image && i.grid) { n.dpi = dpi; n.mask = await loadMask(i.image.url); }
    // "พื้นที่ชั้น" ที่ DM วาดทับรูป ใช้แทนรูปร่างของรูป (สำหรับรูปพื้นทึบ)
    const drawn = areas.filter(a => meta(a.item).level === meta(i).floor && a.area <= n.area * 1.2 && overlap(a, n));
    drawn.forEach(a => used.add(a));
    n.lv = meta(i).floor;
    if (drawn.length) n.areas = drawn.map(a => a.pts);
    return n;
  }));
  const best = n => {
    let found = null, top = 0;
    for (const h of houses) for (const p of h.parts) { const s = overlap(n, p); if (s > top) { top = s; found = h; } }
    return found;
  };
  const place = n => { const h = best(n); if (h) add(h, n); else create(n); };
  // ชิ้นใหญ่ก่อน เพื่อให้ชั้นเล็กๆ เกาะกับชั้นใหญ่ของบ้านเดียวกัน
  for (const n of (await images(i => meta(i).floor !== undefined)).sort((a, b) => b.area - a.area)) place(n);
  for (const n of await images(i => meta(i).roof)) place(n);

  // รวมหลังที่ DM จับกลุ่มไว้ (.group) แม้รูปไม่ซ้อนกัน
  const groups = new Map();
  for (const h of [...houses]) {
    const g = h.parts.map(p => meta(p.item).group).find(Boolean);
    if (!g) continue;
    const into = groups.get(g);
    if (!into) { groups.set(g, h); continue; }
    h.parts.forEach(p => add(into, p));
    houses.splice(houses.indexOf(h), 1);
  }

  // หลังคา = ชั้นที่ DM เลือก (.roofLevel) ไม่เลือก = พื้นชั้นบนสุด + 1
  for (const h of houses) {
    const top = Math.max(1, ...h.parts.map(p => meta(p.item).floor ?? 1));
    for (const p of h.parts) if (meta(p.item).roof) { p.lv = meta(p.item).roofLevel || top + 1; p.open = true; }
  }
  // "พื้นที่ชั้น" ที่วาดบนแมพโดยไม่มีรูปชั้น (กำแพงเมือง สะพาน หน้าผา) = พื้นยืนของชั้นนั้น แยกจากบ้าน
  for (const a of areas) {
    const lv = meta(a.item).level;
    if (used.has(a) || lv === 1 || !Number.isInteger(lv)) continue;
    a.lv = lv; a.open = true; a.areas = [a.pts];
    create(a).surface = true;
  }

  for (const h of houses) {
    h.levels = [...new Set([1, ...h.parts.filter(p => p.lv !== undefined).map(p => p.lv)])].sort((a, b) => a - b);
    h.floors = lv => h.parts.filter(p => meta(p.item).floor === lv).map(p => p.item);
    h.roofs = h.parts.filter(p => meta(p.item).roof).map(p => p.item);
    h.has = (p, tol = 0) => h.parts.some(n => covers(n, p, tol));
  }
  return houses;
}
export { covers };
export const houseById = (houses, id) => houses.find(h => h.ids.has(id));
export const houseAt = (houses, p) => houses.find(h => h.has(p));
export const houseOfToken = (houses, t) => houseById(houses, meta(t).up?.house) || houseAt(houses, t.position);
export const houseId = h => h?.parts[0].item.id;

// พื้นของชั้น lv: ตำแหน่ง p ยืนอยู่บนรูปชั้นนั้นหลังไหนก็ได้หรือไม่
const floorParts = (houses, lv) => houses.flatMap(h => h.parts.filter(n => n.lv === lv));
const houseOn = (houses, lv, p, tol) => houses.find(h => h.parts.some(n => n.lv === lv && covers(n, p, tol)));
// ชั้นที่มีให้ยืน ณ จุดนี้ และบ้าน/พื้นที่ของชั้นนั้น
export const levelsAt = (houses, p, tol = 0) => [...new Set([1, ...houses.flatMap(h => h.parts.filter(n => n.lv !== undefined && covers(n, p, tol)).map(n => n.lv))])].sort((a, b) => a - b);
export const houseFor = (houses, lv, p, tol = 0) => houseOn(houses, lv, p, tol) || houseAt(houses, p);
// โทเคนชั้น lv ที่ถูกปล่อยตรง p จะไปอยู่ไหน: มีพื้นชั้นเดิม = อยู่ต่อ, ไม่มี = ตกไปพื้นที่สูงสุดซึ่งต่ำกว่า
export function landing(houses, p, lv, homeId, tol) {
  const same = houseOn(houses, lv, p, tol), home = houseById(houses, homeId);
  if (same) return { level: lv, house: home?.parts.some(n => n.lv === lv && covers(n, p, tol)) ? homeId : houseId(same) };
  if (lv < 0) return home?.has(p, tol) ? { level: lv, house: homeId } : { level: 1 };
  const below = levelsAt(houses, p, tol).filter(l => l < lv).pop() ?? 1;
  return below === 1 ? { level: 1 } : { level: below, house: houseId(houseOn(houses, below, p, tol)) };
}
// p อยู่บนพื้นกลางแจ้ง (หลังคา / กำแพงเมือง) ของชั้น lv ไหม
export const openAt = (houses, lv, p, tol = 0) => houses.some(h => h.parts.some(n => n.lv === lv && n.open && covers(n, p, tol)));
export const onFloor = (houses, lv, p, tol = 0) => floorParts(houses, lv).some(n => covers(n, p, tol));
// รูปชั้นเดียวกันที่ต่อถึงกัน (บ้าน - สะพาน - บ้าน) เริ่มจากบ้านของผู้ดูและจุดที่ยืนอยู่
export function connected(houses, lv, home, p, tol) {
  const all = floorParts(houses, lv), seen = new Set(all.filter(n => home?.ids.has(n.item.id) || covers(n, p, tol)));
  const touch = (a, b) => a.b.x0 <= b.b.x1 + tol && b.b.x0 <= a.b.x1 + tol && a.b.y0 <= b.b.y1 + tol && b.b.y0 <= a.b.y1 + tol;
  for (const a of seen) for (const b of all) if (!seen.has(b) && touch(a, b)) seen.add(b);   // Set วนต่อถึงของที่เพิ่งเพิ่ม
  return [...seen];
}

// ───────── ย้ายโทเคนข้ามชั้น ─────────
// ชั้น 1 = โทเคนปกติ / ชั้นอื่น = ตัวจริงเกือบใส (ยังกดและลากได้) แล้วเก็บรูปเดิมไว้ให้คนชั้นเดียวกันเห็นสำเนา
const CLEAR = new URL("./clear2.png", import.meta.url).href, SIZE = 256;
function hide(item, saved) {
  const k = SIZE / saved.image.width;
  item.image = { url: CLEAR, mime: "image/png", width: SIZE, height: Math.round(saved.image.height * k) };
  // ปรับ dpi/offset ตามขนาดรูปใหม่ พื้นที่กดจึงเท่าตัวโทเคนเดิม
  item.grid = { dpi: saved.grid.dpi * k, offset: { x: saved.grid.offset.x * k, y: saved.grid.offset.y * k } };
}
const copy = v => JSON.parse(JSON.stringify(v));
export function setFloor(item, house, lv) {
  const { up, ...rest } = meta(item);
  if (lv === 1) {
    if (up) { item.image = up.image; item.text = up.text; if (up.grid) item.grid = up.grid; item.metadata[NS] = rest; }
    return;
  }
  const saved = up ? { ...copy(up), grid: copy(up.grid || item.grid) } : { image: copy(item.image), text: copy(item.text), grid: copy(item.grid) };
  item.metadata[NS] = { ...rest, up: { ...saved, house, level: lv } };
  hide(item, saved);
  item.text.plainText = ""; item.text.richText = [];
}
export const outdated = t => !!meta(t).up && t.image.url !== CLEAR;   // โทเคนที่ค้างชั้นอื่นจากรุ่นก่อน
