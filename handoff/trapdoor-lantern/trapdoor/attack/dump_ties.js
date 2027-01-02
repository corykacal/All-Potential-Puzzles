// node dump_ties.js medium|hard [dims] : same h plates plus footbridges (the CAD's own bridge shape) closing every long limb
"use strict";
const fs = require("fs"), path = require("path"), W = require("module");
const { load } = require("./cad_v1/trapdoor_cad.js"), { layout } = require("./cad_v1/rules.js");
(async () => {
  const name = process.argv[2], tag = process.argv[3] || name + "_ties", dims = JSON.parse(process.argv[4] || "{}"), L = layout(path.join(__dirname, "../logic/samples", name + ".json")), n = L.n, cad = await load(), A = cad.buildParts(L, dims), d = A.dims;
  const M = (await (async () => { const w = await (await import("manifold-3d")).default(); w.setup(); return w; })()).Manifold;
  const box = (a, b, c, e, f, g) => M.cube([b - a, e - c, g - f]).translate([a, c, f]), at = k => k * d.pitch - d.half, out = path.join(__dirname, "build_" + tag); fs.mkdirSync(out, { recursive: true });
  const rep = {};
  for (const i of [0, 1]) { let add = [];
    for (const j of [0, 1]) {
      const E = L.mazes[`h${i}v${j}`].edges, open = new Set(E.map(e => e.map(String).sort().join("|")));
      const V = (x, y) => x <= 0 || y <= 0 || x >= n || y >= n ? "B" : x + "," + y; // wall vertex at corner x,y
      const segs = []; for (let c = 0; c < n; c++) for (let r = 0; r < n; r++) for (const [dc, dr] of [[1, 0], [0, 1]]) { if (c + dc >= n || r + dr >= n) continue;
        const A_ = [c, r], B_ = [c + dc, r + dr]; segs.push({ A: A_, B: B_, p: dc ? V(c + 1, r) : V(c, r + 1), q: dc ? V(c + 1, r + 1) : V(c + 1, r + 1), open: open.has([A_, B_].map(String).sort().join("|")) }); }
      const ban = new Set([L.start, L.home].map(q => `${n - 1 - q[i]},${q[2 + j]}`));
      let wall = segs.filter(s => !s.open); const ties = [];
      const comp = (ed, skip) => { const s = new Set(["B"]), q = ["B"]; for (const u of q) for (const e of ed) if (e !== skip) for (const [a, b] of [[e.p, e.q], [e.q, e.p]]) if (a === u && !s.has(b)) { s.add(b); q.push(b); } return s; };
      const dist = {}; { dist.B = 0; const q = ["B"]; for (const u of q) for (const e of wall) for (const [a, b] of [[e.p, e.q], [e.q, e.p]]) if (a === u && !(b in dist)) { dist[b] = dist[u] + 1; q.push(b); } }
      const score = ed => { let t = 0; const bad = {}; for (const e of ed) { const s = comp(ed, e); for (const v in dist) if (!s.has(v)) bad[v] = (bad[v] || 0) + 1; } for (const v in bad) if (bad[v] >= 2) t += bad[v] ** 2; return t; };
      for (let g = 0; g < 6; g++) { const s0 = score(wall); if (!s0) break; let best = null;
        for (const s of segs) if (s.open && !ties.includes(s) && !ban.has(s.A.join()) && !ban.has(s.B.join())) { const t = score([...wall, s]); if (!best || t < best.t) best = { t, s }; }
        if (!best || best.t >= s0) break; ties.push(best.s); wall = [...wall, best.s]; }
      rep[`h${i}v${j}`] = { ties: ties.length, left: score(wall), limb: Math.max(...Object.values(dist)) };
      const z1 = d.zh + d.hT, pz = z1 + d.pinProud + 0.4, cx = (j ? 1 : -1) * d.Ax, cy = (i ? -1 : 1) * d.Ay;
      for (const { A: a, B: b } of ties) { const mx = cx + (at(a[0]) + at(b[0])) / 2, my = cy - (at(a[1]) + at(b[1])) / 2, along = a[1] === b[1], K = d.pitch / 2 + 1.1, w = 1.4, S = d.slotR + 0.1;
        add.push(along ? box(mx - w, mx + w, my - K, my + K, z1 - 0.2, pz + 1).subtract(box(mx - 9, mx + 9, my - S, my + S, z1 - 1, pz)) : box(mx - K, mx + K, my - w, my + w, z1 - 0.2, pz + 1).subtract(box(mx - S, mx + S, my - 9, my + 9, z1 - 1, pz))); }
    }
    // rebuild through a mesh: the two wasm instances do not share objects
    const g = A.parts["h" + i].solid.getMesh(); const body = new M(g);
    fs.writeFileSync(path.join(out, `h${i}.stl`), cad.stl(M.union([body, ...add])));
  }
  console.log(tag, JSON.stringify(rep));
})();
