// How much of each pin cap and each home pocket can be seen? node visible.js [layout.json]
// Every reachable state, seen from the front at 45, 52 and 60 degrees up, turned up to 45 degrees either way.
"use strict";
const { load } = require("./build.js"), { layout, solver } = require("./rules.js");
(async () => {
  const c = await load(), L = layout(process.argv[2]), { q } = solver(L).bfs(L.start), b = c.buildParts(L, { detent: false }), P = b.parts, d = b.dims, N = L.n - 1;
  const capTop = d.zm + 0.05 + d.capR - d.pinD / 2 + d.capCyl + d.capDome, moving = ["h0", "h1", "v0", "v1"], still = ["lid", "key0", "key1", "key2", "key3"];
  const worst = { pin: { seen: 1 }, pocket: { seen: 1 } }, low = { pin: 0, pocket: 0 }, count = { pin: 0, pocket: 0 };
  for (const el of [45, 52, 60]) for (const az of [-45, -25, 0, 25, 45]) {
    const e = el * Math.PI / 180, a = az * Math.PI / 180, vx = Math.sin(a) / Math.tan(e), vy = -Math.cos(a) / Math.tan(e);
    // shadow on the plane z of everything above it, cast along the line of sight
    const shade = (solid, z) => solid.trimByPlane([0, 0, 1], z + 0.02).warp(p => { const h = p[2] - z; p[0] -= vx * h; p[1] -= vy * h; }).project();
    const S = {}; for (const [k, z] of [["pin", capTop], ["pocket", d.zm]]) S[k] = { still: c.C.union([...still.map(n => shade(P[n].solid, z)), shade(P.marble.solid.translate([0, 0, d.restZ]), z)]), ...Object.fromEntries(moving.map(n => [n, shade(P[n].solid, z)])) };
    const put = (k, n, s) => { const m = P[n].move(s); return S[k][n].translate([m[0], m[1]]); };
    for (const s of q) for (const i of [0, 1]) for (const j of [0, 1]) {
      const pin = c.cellAt(d, i, j, N - s[i], s[2 + j]), hc = c.cellAt(d, i, j, N - L.home[i], L.home[2 + j]), m = [pin[0] + P["h" + i].move(s)[0], pin[1]], h = [hc[0] + P["h" + i].move(s)[0], hc[1]];
      const look = (k, spot, r) => {
        const D = c.disc(spot[0], spot[1], r, 32), cover = c.C.union([S[k].still, ...moving.map(n => put(k, n, s))]), seen = 1 - D.intersect(cover).area() / D.area();
        count[k]++; if (seen < 0.5) low[k]++; if (seen < worst[k].seen) worst[k] = { seen: +seen.toFixed(2), maze: `h${i}v${j}`, state: s.join(), elevation: el, azimuth: az };
      };
      look("pin", m, d.capR - 0.8);
      if (s[i] !== L.home[i] || s[2 + j] !== L.home[2 + j]) look("pocket", h, d.pocketR);
    }
  }
  console.log(JSON.stringify({ views: 15, states: q.length, worst, less_than_half_seen: low, looked_at: count }));
})();
