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
export function sightArea(e, walls) {
  const near = walls.filter(([a, b]) => Math.min(a.x, b.x) <= e.p.x + e.r && Math.max(a.x, b.x) >= e.p.x - e.r
    && Math.min(a.y, b.y) <= e.p.y + e.r && Math.max(a.y, b.y) >= e.p.y - e.r);
  const angles = [...Array(360)].map((_, i) => i * Math.PI / 180 - Math.PI);
  // ยิงรังสีเฉียดปลายกำแพงทั้งสองข้างด้วย ขอบเงาที่มุมจะได้คม
  for (const s of near) for (const p of s) {
    const a = Math.atan2(p.y - e.p.y, p.x - e.p.x);
    angles.push(a - 1e-4, a + 1e-4);
  }
  if (e.square) for (const a of [1, 3, -1, -3]) angles.push(a * Math.PI / 4);
  // จัดมุมให้อยู่ในช่วง -PI..PI ก่อนเรียง
  return angles.map(a => Math.atan2(Math.sin(a), Math.cos(a))).sort((a, b) => a - b).map(a => {
    const dx = Math.cos(a), dy = Math.sin(a);
    let d = e.square ? e.r / Math.max(Math.abs(dx), Math.abs(dy)) : e.r;
    for (const w of near) d = Math.min(d, hit(e.p, dx, dy, w));
    return { x: e.p.x + dx * d, y: e.p.y + dy * d };
  });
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
  const polys = quads.map(q => q.map(p => toPixel(item, dpi, p)));
  const { width: W, height: H } = item.image;
  // เฉพาะรูปหลังคาที่โดนจริง
  const xs = polys.flat().map(p => p.x), ys = polys.flat().map(p => p.y);
  if (Math.max(...xs) < 0 || Math.min(...xs) > W || Math.max(...ys) < 0 || Math.min(...ys) > H) return null;
  const key = hash(max + item.image.url + JSON.stringify(polys.map(q => q.map(p => [Math.round(p.x), Math.round(p.y)]))));
  if (cuts.has(key)) return cuts.get(key);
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
  if (cuts.size > 32) cuts.delete(cuts.keys().next().value);
  return cut;
}
