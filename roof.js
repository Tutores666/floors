// หลังคาแบบหมอก: เจาะหลังคาเฉพาะส่วนที่โทเคนมองเห็น (ชายคา + ลอดประตู/หน้าต่าง)

const cross = (ax, ay, bx, by) => ax * by - ay * bx;
// ระยะตามรังสีจาก o ทิศ d (ยาว 1) ไปตัดเส้น [a,b] ไม่ตัด = Infinity
function hit(o, dx, dy, [a, b]) {
  const sx = b.x - a.x, sy = b.y - a.y, den = cross(dx, dy, sx, sy);
  if (Math.abs(den) < 1e-9) return Infinity;
  const t = cross(a.x - o.x, a.y - o.y, sx, sy) / den, u = cross(a.x - o.x, a.y - o.y, dx, dy) / den;
  return t > 0 && u >= -1e-6 && u <= 1 + 1e-6 ? t : Infinity;
}
// พื้นที่ที่ตา e = { p, r } มองเห็น (หลายเหลี่ยมพิกัดโลก): ไกลสุด r และหยุดที่กำแพง
// ประตูเปิด/หน้าต่างถูกตัดออกจาก walls แล้ว จึงมองลอดเข้าไปได้ ส่วนชายคานอกกำแพงเห็นตามระยะ
const areaMemo = new Map();
export function sightArea(e, walls) {
  const near = walls.filter(([a, b]) => Math.min(a.x, b.x) <= e.p.x + e.r && Math.max(a.x, b.x) >= e.p.x - e.r
    && Math.min(a.y, b.y) <= e.p.y + e.r && Math.max(a.y, b.y) >= e.p.y - e.r);
  // ตาและกำแพงรอบตัวเหมือนเดิม = ใช้ผลเดิม (โทเคนที่ไม่ได้ขยับไม่ต้องยิงรังสีใหม่)
  const key = `${e.p.x},${e.p.y},${e.r},${!!e.square}|` + near.map(([a, b]) => `${a.x},${a.y},${b.x},${b.y}`).join(";");
  let area = areaMemo.get(key);
  if (area) return area;
  const angles = [...Array(360)].map((_, i) => i * Math.PI / 180 - Math.PI);
  // ยิงรังสีเฉียดปลายกำแพงทั้งสองข้างด้วย ขอบเงาที่มุมจะได้คม
  for (const s of near) for (const p of s) {
    const a = Math.atan2(p.y - e.p.y, p.x - e.p.x);
    angles.push(a - 1e-4, a + 1e-4);
  }
  if (e.square) for (const a of [1, 3, -1, -3]) angles.push(a * Math.PI / 4);
  // จัดมุมให้อยู่ในช่วง -PI..PI ก่อนเรียง
  const rays = Float64Array.from(angles, a => Math.atan2(Math.sin(a), Math.cos(a))).sort();
  const n = rays.length, cos = new Float64Array(n), sin = new Float64Array(n), dist = new Float64Array(n);
  for (let i = 0; i < n; i++) {
    cos[i] = Math.cos(rays[i]); sin[i] = Math.sin(rays[i]);
    dist[i] = e.square ? e.r / Math.max(Math.abs(cos[i]), Math.abs(sin[i])) : e.r;
  }
  const first = v => { let lo = 0, hi = n; while (lo < hi) { const m = (lo + hi) >> 1; if (rays[m] < v) lo = m + 1; else hi = m; } return lo; };
  const test = (w, from, to) => { for (let i = first(from); i < n && rays[i] <= to; i++) { const t = hit(e.p, cos[i], sin[i], w); if (t < dist[i]) dist[i] = t; } };
  // กำแพงแต่ละเส้นกินมุมแคบๆ ทดสอบเฉพาะรังสีในมุมนั้น
  for (const w of near) {
    let lo = Math.atan2(w[0].y - e.p.y, w[0].x - e.p.x), hi = Math.atan2(w[1].y - e.p.y, w[1].x - e.p.x);
    if (lo > hi) [lo, hi] = [hi, lo];
    const span = hi - lo, pad = 2e-3;
    if (Math.abs(span - Math.PI) < pad) test(w, -4, 4);
    else if (span < Math.PI) { test(w, lo - pad, hi + pad); if (lo - pad < -Math.PI) test(w, lo - pad + 2 * Math.PI, 4); if (hi + pad > Math.PI) test(w, -4, hi + pad - 2 * Math.PI); }
    else { test(w, -4, lo + pad); test(w, hi - pad, 4); }
  }
  area = Array.from(rays, (_, i) => ({ x: e.p.x + cos[i] * dist[i], y: e.p.y + sin[i] * dist[i] }));
  areaMemo.set(key, area);
  if (areaMemo.size > 64) areaMemo.delete(areaMemo.keys().next().value);
  return area;
}

// กรอบสี่เหลี่ยมของพื้นที่มองเห็น (จำไว้ต่อพื้นที่)
const boxes = new WeakMap();
const boxOfPoints = pts => {
  let b = boxes.get(pts);
  if (!b) {
    b = { x0: Infinity, y0: Infinity, x1: -Infinity, y1: -Infinity };
    for (const p of pts) { b.x0 = Math.min(b.x0, p.x); b.y0 = Math.min(b.y0, p.y); b.x1 = Math.max(b.x1, p.x); b.y1 = Math.max(b.y1, p.y); }
    boxes.set(pts, b);
  }
  return b;
};
// หมายเลขประจำพื้นที่มองเห็น (พื้นที่เดิมจาก sightArea ได้เลขเดิม)
const ids = new WeakMap(); let nextId = 0;
const idOf = q => ids.get(q) || (ids.set(q, ++nextId), nextId);
// กรอบของรูปในพิกัดโลก
function imageBox(item, dpi) {
  const r = (item.rotation || 0) * Math.PI / 180, { width: W, height: H } = item.image;
  return boxOfPoints([[0, 0], [W, 0], [W, H], [0, H]].map(([px, py]) => {
    const x = (px - item.grid.offset.x) * item.scale.x * dpi / item.grid.dpi, y = (py - item.grid.offset.y) * item.scale.y * dpi / item.grid.dpi;
    return { x: item.position.x + x * Math.cos(r) - y * Math.sin(r), y: item.position.y + x * Math.sin(r) + y * Math.cos(r) };
  }));
}

const bitmaps = new Map(), cuts = new Map();
export let loadError = "";   // โหลดรูปหลังคาไม่ได้ ให้ bg.js แจ้งเตือน
const LIMIT = 180000;   // ความยาวสูงสุดของ data URL ต่อรูป
const loadBitmap = url => {
  if (!bitmaps.has(url)) bitmaps.set(url, fetch(url, { mode: "cors" })
    .then(r => { if (!r.ok) throw new Error(r.status); return r.blob(); }).then(b => createImageBitmap(b))
    .catch(e => { console.warn("เจาะหลังคาไม่ได้", url, e); loadError = `โหลดรูปหลังคาไม่ได้ (${e.message || e})`; return null; }));
  return bitmaps.get(url);
};
export const warmRoof = url => { loadBitmap(url); };
const dataUrl = blob => new Promise((res, rej) => {
  const f = new FileReader(); f.onload = () => res(f.result); f.onerror = () => rej(f.error); f.readAsDataURL(blob);
});
const hash = s => { let h = 5381; for (let i = 0; i < s.length; i++) h = (h * 33 ^ s.charCodeAt(i)) >>> 0; return h.toString(36); };

// จุดโลก -> พิกเซลของรูป (ก่อนย่อ)
export function toPixel(item, dpi, p) {
  const r = -(item.rotation || 0) * Math.PI / 180, dx = p.x - item.position.x, dy = p.y - item.position.y;
  return { x: (dx * Math.cos(r) - dy * Math.sin(r)) / item.scale.x * item.grid.dpi / dpi + item.grid.offset.x,
    y: (dx * Math.sin(r) + dy * Math.cos(r)) / item.scale.y * item.grid.dpi / dpi + item.grid.offset.y };
}

// คืน { key, image, grid } ของรูปหลังคาที่เจาะแล้ว หรือ null = ไม่ต้องเจาะ/เจาะไม่ได้ (ใช้รูปเดิม)
export async function cutRoof(item, quads, dpi, max) {
  if (!quads.length || !item.image || !item.grid) return null;
  // ตัดพื้นที่ที่ไม่แตะหลังคานี้ออกก่อน: ไม่ต้องคำนวณ และผลเดิมในแคชยังใช้ได้
  const roof = imageBox(item, dpi), m = dpi * 0.5;
  quads = quads.filter(q => { const b = boxOfPoints(q); return b.x1 >= roof.x0 - m && b.x0 <= roof.x1 + m && b.y1 >= roof.y0 - m && b.y0 <= roof.y1 + m; });
  if (!quads.length) return null;
  const { width: W, height: H } = item.image;
  // กุญแจแคชจากหมายเลขพื้นที่ + ตำแหน่งรูป ไม่ต้องแปลงทุกจุดเป็นข้อความทุกรอบ
  const key = hash([max, dpi, item.image.url, item.position.x, item.position.y, item.scale.x, item.scale.y, item.rotation, item.grid.dpi, item.grid.offset.x, item.grid.offset.y, ...quads.map(idOf)].join("|"));
  if (cuts.has(key)) return cuts.get(key);
  const polys = quads.map(q => q.map(p => toPixel(item, dpi, p)));
  const bmp = await loadBitmap(item.image.url);
  if (!bmp) return null;
  let size = Math.min(max, Math.max(W, H)), url, w, h;
  for (;;) {
  const k = Math.min(1, size / Math.max(W, H));
  w = Math.max(1, Math.round(W * k)); h = Math.max(1, Math.round(H * k));
  const canvas = new OffscreenCanvas(w, h), ctx = canvas.getContext("2d");
  ctx.drawImage(bmp, 0, 0, w, h);
  ctx.globalCompositeOperation = "destination-out";
  // ขอบนุ่มแบบหมอก (เบราว์เซอร์ที่ไม่รองรับ filter จะได้ขอบคม)
  ctx.filter = `blur(${Math.max(1, dpi * 0.12 * item.grid.dpi / dpi / Math.abs(item.scale.x) * k)}px)`;
  ctx.beginPath();
  // ทิศวนต้องเหมือนกันทุกชิ้น ไม่งั้นส่วนที่ซ้อนกันจะหักล้างกัน
  for (const q of polys) {
    const area = q.reduce((s, p, i) => s + cross(p.x, p.y, q[(i + 1) % q.length].x, q[(i + 1) % q.length].y), 0);
    (area < 0 ? [...q].reverse() : q).forEach((p, i) => ctx[i ? "lineTo" : "moveTo"](p.x * w / W, p.y * h / H));
    ctx.closePath();
  }
  ctx.fill();
  url = await dataUrl(await canvas.convertToBlob({ type: "image/webp", quality: 0.75 }));
    if (url.length <= LIMIT || size <= 128) break;
    size = Math.round(size * 0.7);   // ข้อความยาวเกิน = ย่อรูปแล้ววาดใหม่
  }
  const cut = { key, image: { url, mime: url.slice(5, url.indexOf(";")), width: w, height: h },
    grid: { dpi: item.grid.dpi * w / W, offset: { x: item.grid.offset.x * w / W, y: item.grid.offset.y * h / H } } };
  cuts.set(key, cut);
  if (cuts.size > 64) cuts.delete(cuts.keys().next().value);
  return cut;
}

// ชั้น 1 ไม่มีรูปชั้นของตัวเอง: ตัดแมพหลักเฉพาะกรอบบ้านมาเป็นรูปชั้น 1 (null = ไม่มีแมพใต้บ้าน/โหลดไม่ได้)
export async function cropMap(maps, box, dpi, max = 768) {
  const corners = [[box.x0, box.y0], [box.x1, box.y0], [box.x1, box.y1], [box.x0, box.y1]].map(([x, y]) => ({ x, y }));
  const under = maps.filter(i => {
    const p = corners.map(c => toPixel(i, dpi, c)), xs = p.map(v => v.x), ys = p.map(v => v.y);
    return Math.max(...xs) > 0 && Math.min(...xs) < i.image.width && Math.max(...ys) > 0 && Math.min(...ys) < i.image.height;
  }).sort((a, b) => a.zIndex - b.zIndex);
  if (!under.length) return null;
  const key = "base" + hash(JSON.stringify([max, box, under.map(i => [i.image.url, i.position, i.scale, i.rotation, i.grid])]));
  if (cuts.has(key)) return cuts.get(key);
  const bmps = await Promise.all(under.map(i => loadBitmap(i.image.url)));
  if (bmps.some(b => !b)) return null;
  const bw = box.x1 - box.x0, bh = box.y1 - box.y0;
  let size = max, url, w, h;
  for (;;) {
    const k = size / Math.max(bw, bh);
    w = Math.max(1, Math.round(bw * k)); h = Math.max(1, Math.round(bh * k));
    const canvas = new OffscreenCanvas(w, h), ctx = canvas.getContext("2d");
    under.forEach((i, n) => {
      ctx.setTransform(k, 0, 0, k, -box.x0 * k, -box.y0 * k);
      ctx.translate(i.position.x, i.position.y);
      ctx.rotate((i.rotation || 0) * Math.PI / 180);
      ctx.scale(i.scale.x * dpi / i.grid.dpi, i.scale.y * dpi / i.grid.dpi);
      ctx.drawImage(bmps[n], -i.grid.offset.x, -i.grid.offset.y, i.image.width, i.image.height);
    });
    url = await dataUrl(await canvas.convertToBlob({ type: "image/webp", quality: 0.8 }));
    if (url.length <= LIMIT || size <= 128) break;
    size = Math.round(size * 0.8);
  }
  const crop = { key, image: { url, mime: url.slice(5, url.indexOf(";")), width: w, height: h },
    grid: { dpi: w * dpi / bw, offset: { x: 0, y: 0 } }, position: { x: box.x0, y: box.y0 } };
  cuts.set(key, crop);
  if (cuts.size > 64) cuts.delete(cuts.keys().next().value);
  return crop;
}

// บ้านที่ไม่มีรูปหลังคา: สร้างแผ่นทึบตามกรอบบ้าน แล้วเจาะด้วยวิธีเดียวกับหลังคา
const plates = new Map();
export async function plate(polys, dpi, color) {
  const key = JSON.stringify([polys, color]);
  if (plates.has(key)) return plates.get(key);
  const all = polys.flat(), xs = all.map(p => p.x), ys = all.map(p => p.y);
  const x0 = Math.min(...xs), y0 = Math.min(...ys), bw = Math.max(...xs) - x0, bh = Math.max(...ys) - y0;
  if (!(bw > 0 && bh > 0)) return null;
  const k = 512 / Math.max(bw, bh), w = Math.max(1, Math.round(bw * k)), h = Math.max(1, Math.round(bh * k));
  const canvas = new OffscreenCanvas(w, h), ctx = canvas.getContext("2d");
  ctx.fillStyle = color;
  for (const poly of polys) {
    ctx.beginPath();
    poly.forEach((p, i) => ctx[i ? "lineTo" : "moveTo"]((p.x - x0) * k, (p.y - y0) * k));
    ctx.closePath(); ctx.fill();
  }
  const url = await dataUrl(await canvas.convertToBlob({ type: "image/webp", quality: 0.8 }));
  const out = { image: { url, mime: url.slice(5, url.indexOf(";")), width: w, height: h }, grid: { dpi: w * dpi / bw, offset: { x: 0, y: 0 } }, position: { x: x0, y: y0 } };
  plates.set(key, out);
  return out;
}
