// Attack 5: wrong assembly. node a5_assembly.js medium|hard
"use strict";
const path = require("path"), { load } = require("./cad_v1/trapdoor_cad.js"), { layout, solver } = require("./cad_v1/rules.js");
const name = process.argv[2], L = layout(path.join(__dirname, "../logic/samples", name + ".json")), n = L.n, N = n - 1;
const all = []; for (let i = 0; i < n ** 4; i++) all.push([i / n ** 3 | 0, (i / n / n | 0) % n, (i / n | 0) % n, i % n]);
// A plate turned 180 degrees only fits the opposite bay. Effective layout for each choice.
const rot = e => e.map(c => c.map(([a, b]) => [N - a, N - b]));
function variant(H, V) {
  const M = {}, home = L.home.slice();
  for (const i of [0, 1]) for (const j of [0, 1]) { // bay i uses plate (H?1-i:i). Turned plate: maze of side j came from side 1-j, rotated
    const e = H ? rot(L.mazes[`h${1 - i}v${1 - j}`].edges) : L.mazes[`h${i}v${j}`].edges; M[`h${i}v${j}`] = { edges: e };
  }
  if (H) { home[0] = N - L.home[1]; home[1] = N - L.home[0]; }
  if (V) { home[2] = N - L.home[3]; home[3] = N - L.home[2]; }
  return { ...L, mazes: M, home };
}
const closable = (X) => { const deg = {}; for (const k in X.mazes) { deg[k] = new Set(X.mazes[k].edges.flat().map(String)); }
  return all.filter(s => [0, 1].every(i => [0, 1].every(j => deg[`h${i}v${j}`].has([N - s[i], s[2 + j]].join())))); };
(async () => {
  for (const [H, V] of [[0, 0], [1, 0], [0, 1], [1, 1]]) {
    const X = variant(H, V), S = solver(X), C = closable(X), ok = new Set(C.map(String)), homeOK = ok.has(X.home.join());
    const R = new Set(homeOK ? S.bfs(X.home).q.map(String) : []), p = ok.has(X.start.join()) && homeOK ? S.path(X.start, X.home) : null;
    const far = R.size ? Math.max(...S.bfs(X.home).q.map(s => S.path(X.home, s).length - 1)) : null;
    console.log(name, `swapH ${H} swapV ${V}: home ${X.home} holdable ${homeOK}; pinwheel start closes ${ok.has(X.start.join())}, clicks to win ${p ? p.length - 1 : "UNSOLVABLE/none"}; plates can be dropped in at ${C.length} states, ${C.filter(s => !R.has(s.join())).length} of them cannot reach home; longest ${far} clicks`);
  }
  // real solids: does each turned plate fit the other bay with lid on, at every station?
  const cad = await load(), A = cad.buildParts(L), d = A.dims, P = A.parts, fix = ["deck", "lid", "well", "stand"], vol = (a, b) => a.intersect(b).volume(), at = k => k * d.pitch - d.half;
  for (const k of ["h0", "h1", "v0", "v1"]) { let w = 0; for (let s = 0; s < n; s++) { const m = P[k].solid.rotate([0, 0, 180]).translate(k[0] === "h" ? [at(s), 0, 0] : [0, -at(s), 0]); for (const f of fix) w = Math.max(w, vol(m, P[f].solid)); } console.log(k, "turned 180 into opposite bay: worst overlap mm3", w.toFixed(3)); }
  for (const r of [90, 180]) { let w = 0; for (const f of ["lid", "well"]) for (const g of ["deck", "h0", "h1", "v0", "v1"]) { const mv = g[0] === "h" || g[0] === "v" ? P[g].solid.translate(P[g].move(L.start)) : P[g].solid; w = Math.max(w, vol(P[f].solid.rotate([0, 0, r]), mv)); } console.log("lid turned", r, "worst overlap", w.toFixed(1)); }
  for (const r of [90, 180]) { let w = vol(P.deck.solid.rotate([0, 0, r]), P.stand.solid); console.log("deck turned", r, "on stand overlap", w.toFixed(1)); }
  for (const r of [90]) for (const k of ["h0", "v0"]) { let w = 1e9; for (let s = 0; s < n; s++) { const m = P[k].solid.rotate([0, 0, r]).translate([0, 0, k === "h0" ? d.z0 - d.zh : d.zh - d.z0]); w = Math.min(w, vol(m, P.deck.solid) + vol(m, P.lid.solid)); } console.log(k, "in the other deck level: least overlap", w.toFixed(1)); }
  // 3 plates home yet far from winning; rings filled
  const S = solver(L), B = S.bfs(L.home).q, dist = s => S.path(s, L.home).length - 1, rings = s => [0, 1].reduce((a, i) => a + [0, 1].reduce((b, j) => b + (s[i] === L.home[i] && s[2 + j] === L.home[2 + j]), 0), 0);
  const H3 = {}; for (const s of B) { const r = rings(s), t = s.filter((x, i) => x === L.home[i]).length, k = `${t} plates home, ${r} rings filled`; (H3[k] = H3[k] || []).push(dist(s)); }
  for (const k of Object.keys(H3).sort()) console.log(" ", k, "states", H3[k].length, "clicks to win min/max", Math.min(...H3[k]), Math.max(...H3[k]));
})();
