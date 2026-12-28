// หลังคาแบบหมอก: เจาะหลังคาเฉพาะส่วนที่มองลอดประตู/หน้าต่างเข้าไปเห็น

const cross = (ax, ay, bx, by) => ax * by - ay * bx;
// ระยะตามรังสีจาก o ทิศ d (ยาว 1) ไปตัดเส้น [a,b] ไม่ตัด = Infinity
function hit(o, dx, dy, [a, b]) {
  const sx = b.x - a.x, sy = b.y - a.y, den = cross(dx, dy, sx, sy);
  if (Math.abs(den) < 1e-9) return Infinity;
  const t = cross(a.x - o.x, a.y - o.y, sx, sy) / den, u = cross(a.x - o.x, a.y - o.y, dx, dy) / den;
  return t > 0 && u >= -1e-6 && u <= 1 + 1e-6 ? t : Infinity;
}
// คืนรายการสี่เหลี่ยม (พิกัดโลก) ของพื้นที่หลังช่องเปิดที่ตามองเห็น
export function seeThrough(eyes, openings, walls) {
  const quads = [], STEP = Math.PI / 720;   // ละเอียด 0.25 องศา
  for (const e of eyes) for (const o of openings) {
    const [a, b] = o, a0 = Math.atan2(a.y - e.p.y, a.x - e.p.x);
    let span = Math.atan2(b.y - e.p.y, b.x - e.p.x) - a0;
    span = Math.atan2(Math.sin(span), Math.cos(span));
    const n = Math.max(1, Math.ceil(Math.abs(span) / STEP));
    let prev = null;
    for (let k = 0; k <= n; k++) {
      // ขยับปลายสุดเข้ามาเล็กน้อย รังสีจะได้ไม่ชนมุมกำแพงพอดี
      const ang = a0 + span * Math.min(1 - 1e-4, Math.max(1e-4, k / n)), dx = Math.cos(ang), dy = Math.sin(ang);
      const near = hit(e.p, dx, dy, o);
      let far = e.r;
      for (const w of walls) far = Math.min(far, hit(e.p, dx, dy, w));
      const cur = near <= e.r && far >= near - 0.5
        ? [{ x: e.p.x + dx * near, y: e.p.y + dy * near }, { x: e.p.x + dx * far, y: e.p.y + dy * far }] : null;
      if (cur && prev) quads.push(span > 0 ? [prev[0], prev[1], cur[1], cur[0]] : [cur[0], cur[1], prev[1], prev[0]]);
      prev = cur;
    }
  }
  return quads;
}

const bitmaps = new Map(), cuts = new Map();
const loadBitmap = url => {
  if (!bitmaps.has(url)) bitmaps.set(url, fetch(url, { mode: "cors" })
    .then(r => { if (!r.ok) throw new Error(r.status); return r.blob(); }).then(b => createImageBitmap(b))
    .catch(e => { console.warn("เจาะหลังคาไม่ได้", url, e); return null; }));
  return bitmaps.get(url);
};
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
export async function cutRoof(item, quads, dpi) {
  if (!quads.length || !item.image || !item.grid) return null;
  const polys = quads.map(q => q.map(p => toPixel(item, dpi, p)));
  const { width: W, height: H } = item.image;
  // เฉพาะรูปหลังคาที่โดนจริง
  const xs = polys.flat().map(p => p.x), ys = polys.flat().map(p => p.y);
  if (Math.max(...xs) < 0 || Math.min(...xs) > W || Math.max(...ys) < 0 || Math.min(...ys) > H) return null;
  const key = hash(item.image.url + JSON.stringify(polys.map(q => q.map(p => [Math.round(p.x), Math.round(p.y)]))));
  if (cuts.has(key)) return cuts.get(key);
  const bmp = await loadBitmap(item.image.url);
  if (!bmp) return null;
  const k = Math.min(1, 1024 / Math.max(W, H)), w = Math.max(1, Math.round(W * k)), h = Math.max(1, Math.round(H * k));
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
  const url = await dataUrl(await canvas.convertToBlob({ type: "image/webp", quality: 0.85 }));
  const cut = { key, image: { url, mime: url.slice(5, url.indexOf(";")), width: w, height: h },
    grid: { dpi: item.grid.dpi * w / W, offset: { x: item.grid.offset.x * w / W, y: item.grid.offset.y * h / H } } };
  cuts.set(key, cut);
  if (cuts.size > 12) cuts.delete(cuts.keys().next().value);
  return cut;
}
