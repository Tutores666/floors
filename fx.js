// บรรยากาศ: แสงคบไฟอุ่นๆ ไหวได้ + เงาจางตอนเข้า/ออกบ้าน (เป็นของในเครื่องตัวเอง ไม่กระทบแสง/หมอกจริง)
import OBR, { buildEffect } from "https://cdn.jsdelivr.net/npm/@owlbear-rodeo/sdk@3.1.0/+esm";
const NS = "local.house-floors2";
const GLOW = `uniform vec2 size; uniform float k;
half4 main(float2 c) { float d = distance(c / size, vec2(0.5)) * 2.0; float g = pow(max(0.0, 1.0 - d), 1.6) * k; return half4(g, g * 0.55, g * 0.15, g); }`;
const VEIL = `uniform float k; half4 main(float2 c) { return half4(0.0, 0.0, 0.0, k); }`;
let torch = true, fade = true, busy = false, inside = null;

const effect = (sksl, x, y, w, h, k, z, extra) => buildEffect().effectType("STANDALONE").position({ x, y }).width(w).height(h)
  .sksl(sksl).uniforms([{ name: "k", value: k }]).blendMode("SRC_OVER").layer("ATTACHMENT").zIndex(z).disableAutoZIndex(true)
  .locked(true).disableHit(true).metadata({ [NS]: { fx: true, ...extra } }).build();

async function flicker() {
  const items = await OBR.scene.local.getItems();
  const glows = new Map(items.filter(i => i.metadata[NS]?.glow).map(i => [i.metadata[NS].glow, i]));
  const lamps = torch ? items.filter(i => i.type === "LIGHT" && i.metadata[NS]?.ours) : [];
  const dpi = await OBR.scene.grid.getDpi(), t = performance.now() / 1000, add = [], want = new Map();
  lamps.forEach((l, n) => {
    const key = l.metadata[NS].key, r = Math.min(l.attenuationRadius || dpi * 4, dpi * 6);
    const k = 0.2 * (0.85 + 0.1 * Math.sin(t * 7 + n * 2) + 0.08 * Math.random());
    const g = glows.get(key);
    if (g) want.set(g.id, { k, x: l.position.x - r, y: l.position.y - r });
    else add.push(effect(GLOW, l.position.x - r, l.position.y - r, r * 2, r * 2, k, 50000, { glow: key }));
    glows.delete(key);
  });
  if (add.length) await OBR.scene.local.addItems(add);
  if (want.size) await OBR.scene.local.updateItems([...want.keys()], list => list.forEach(i => {
    const w = want.get(i.id); i.position = { x: w.x, y: w.y }; i.uniforms = [{ name: "k", value: w.k }];
  }));
  if (glows.size) await OBR.scene.local.deleteItems([...glows.values()].map(i => i.id));
}

// bg.js เรียกทุกรอบ: รายชื่อบ้านที่โทเคนของเราอยู่ข้างใน พร้อมกรอบบ้าน
export function indoorChange(list) {
  const now = new Map(list.map(h => [h.id, h.box]));
  const before = inside;
  inside = now;
  if (!before || !fade) return;   // รอบแรกไม่ต้องจาง
  const boxes = [...now].filter(([id]) => !before.has(id)).concat([...before].filter(([id]) => !now.has(id))).map(([, b]) => b);
  if (boxes.length) veil(boxes).catch(console.error);
}
async function veil(boxes) {
  const items = boxes.map(b => effect(VEIL, b.x0, b.y0, b.x1 - b.x0, b.y1 - b.y0, 0.75, 60000, { veil: true }));
  const ids = items.map(i => i.id);
  await OBR.scene.local.addItems(items);
  try {
    for (const k of [0.62, 0.48, 0.34, 0.22, 0.12, 0.05]) {
      await new Promise(res => setTimeout(res, 75));
      await OBR.scene.local.updateItems(ids, list => list.forEach(i => { i.uniforms = [{ name: "k", value: k }]; }));
    }
  } finally { await OBR.scene.local.deleteItems(ids); }
}

OBR.onReady(() => {
  const read = m => { torch = m[NS + "/torch"] !== false; fade = m[NS + "/fade"] !== false; };
  OBR.player.getMetadata().then(read).catch(console.error);
  OBR.player.onChange(p => read(p.metadata));
  OBR.scene.onReadyChange(() => { inside = null; });
  let warned = false;
  setInterval(async () => {
    if (busy) return;
    busy = true;
    try { if (await OBR.scene.isReady()) await flicker(); }
    catch (e) { if (!warned) { warned = true; console.warn("บรรยากาศใช้ไม่ได้", e); } }
    finally { busy = false; }
  }, 150);
});
