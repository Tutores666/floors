import OBR, { buildPath, Command } from "https://cdn.jsdelivr.net/npm/@owlbear-rodeo/sdk@3.1.0/+esm";
export { OBR, buildPath, Command };
export const NS = "local.house-floors";
export const meta = i => i.metadata[NS] || {};
export const LEVELS = [-1, 1, 2, 3];
export const levelName = l => l < 0 ? "ชั้นใต้ดิน" : "ชั้น " + l;

export async function getFloors(items) {
  const maps = items.filter(i => meta(i).floor !== undefined);
  const floors = await Promise.all(maps.map(async m => ({ level: meta(m).floor, ...(await OBR.scene.items.getItemBounds([m.id])) })));
  return floors.sort((a, b) => a.level - b.level);
}
export const inBox = (p, f) => p.x >= f.min.x && p.y >= f.min.y && p.x <= f.max.x && p.y <= f.max.y;

// จุดของรูปวาดในพิกัดโลก
export function points(it) {
  let p = [], closed = true;
  if (it.type === "SHAPE") {
    const w = it.width, h = it.height;
    if (it.shapeType === "RECTANGLE") p = [[0,0],[w,0],[w,h],[0,h]];
    else if (it.shapeType === "CIRCLE") p = [...Array(16)].map((_, i) => [Math.cos(i*Math.PI/8)*w/2, Math.sin(i*Math.PI/8)*h/2]);
    else p = [[0,0],[w/2,h],[-w/2,h]];
  } else if (it.type === "LINE") {
    p = [it.startPosition, it.endPosition].map(v => [v.x, v.y]); closed = false;
  } else if (it.type === "CURVE") {
    p = it.points.map(v => [v.x, v.y]); closed = !!it.style?.closed;
  }
  const r = it.rotation * Math.PI / 180, c = Math.cos(r), s = Math.sin(r);
  const out = p.map(([x, y]) => {
    x *= it.scale.x; y *= it.scale.y;
    return { x: it.position.x + x*c - y*s, y: it.position.y + x*s + y*c };
  });
  if (closed && out.length > 2) out.push(out[0]);
  return out;
}
