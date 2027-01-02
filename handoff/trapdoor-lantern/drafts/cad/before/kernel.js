/* Small drawing vocabulary on top of manifold-3d: exact solids in millimetres, z up, angles in degrees. */
"use strict";
const rad = a => a * Math.PI / 180, mod = (a, n) => ((a % n) + n) % n;
async function kernel() {
  const W = await (await import("manifold-3d")).default(); W.setup(); const { Manifold: M, CrossSection: X } = W;
  const seg = r => (r > 20 ? 192 : r > 6 ? 96 : r > 2 ? 48 : 24), many = a => M.union(a);
  const circle = (r, x = 0, y = 0) => X.circle(r, seg(r)).translate([x, y]), rect = (x0, x1, y0, y1) => X.square([x1 - x0, y1 - y0]).translate([x0, y0]);
  const poly = p => { let a = 0; p.forEach((u, i) => { const v = p[(i + 1) % p.length]; a += u[0] * v[1] - v[0] * u[1]; }); return new X([a < 0 ? [...p].reverse() : p]); };
  const slot = (r, x, half) => X.hull([circle(r, x, -half), circle(r, x, half)]);             // a hole drawn out along y
  const ex = (c, z0, z1) => M.extrude(c, z1 - z0).translate([0, 0, z0]), thin = (c, z) => ex(c, z, z + 0.002);
  const cyl = (r, z0, z1, r2 = r) => M.cylinder(z1 - z0, r, r2, seg(Math.max(r, r2))).translate([0, 0, z0]);
  const lathe = p => M.revolve(poly(p), 192), blend = (...a) => M.hull(a);
  const soft = (c, convex, concave = convex) => c.offset(-convex, "Round", 2, 32).offset(convex + concave, "Round", 2, 32).offset(-concave, "Round", 2, 32).simplify(0.004);
  // prism with 45 degree chamfers: Minkowski sum of a shrunken prism and a cone, so every corner stays true
  const bevel = (c, z0, z1, lo, hi = 0) => { let s = ex(c, z0, z1); for (const [e, low] of [[lo, 1], [hi, 0]]) if (e)
    s = s.intersect(ex(c.offset(-e, "Round", 2, 32).simplify(0.01), 0, z1 - z0 - e).minkowskiSum(M.cylinder(e, low ? 0 : e, low ? e : 0, 16)).translate([0, 0, z0])); return s; };
  const dense = (p, step) => p.flatMap((u, i) => { const v = p[(i + 1) % p.length], n = Math.max(1, Math.ceil(Math.hypot(v[0] - u[0], v[1] - u[1]) / step)); return Array.from({ length: n }, (_, k) => [u[0] + (v[0] - u[0]) * k / n, u[1] + (v[1] - u[1]) * k / n]); });
  const arc = (r, a0, a1, n = Math.max(2, Math.ceil(Math.abs(a1 - a0) / 2))) => Array.from({ length: n + 1 }, (_, i) => { const a = rad(a0 + (a1 - a0) * i / n); return [r * Math.cos(a), r * Math.sin(a)]; });
  const band = (r0, r1, a0, a1) => poly([...arc(r1, a0, a1), ...arc(r0, a1, a0)]);
  const hexagon = af => poly([0, 60, 120, 180, 240, 300].map(a => [af / Math.sqrt(3) * Math.cos(rad(a)), af / Math.sqrt(3) * Math.sin(rad(a))])); // a corner on +x
  return { W, M, X, many, circle, rect, poly, slot, ex, thin, cyl, lathe, blend, soft, bevel, dense, arc, band, hexagon };
}
// deflection of a cantilever of length len pressed by f at its loaded point, at distance t from the root
const bent = (f, len) => t => (t <= 0 ? 0 : f * (t <= len ? t * t * (3 * len - t) / (2 * len ** 3) : (3 * t - len) / (2 * len)));
// binary STL
function stl(m) { const g = m.getMesh(), t = g.numTri, B = Buffer.alloc(84 + 50 * t); B.writeUInt32LE(t, 80); for (let q = 0; q < t; q++) for (let c = 0; c < 3; c++) for (let x = 0; x < 3; x++) B.writeFloatLE(g.vertProperties[g.triVerts[3 * q + c] * g.numProp + x], 84 + 50 * q + 12 + 12 * c + 4 * x); return B; }
module.exports = { kernel, bent, rad, mod, stl };
