// Independent rule reading for CAD checks: BFS over the layout JSON.
"use strict";
const { existsSync, readFileSync } = require("fs"), path = require("path");
const ek = (a, b) => [a.join(), b.join()].sort().join("|");
function solver(L) {
  const open = {}; for (const k in L.mazes) open[k] = new Set(L.mazes[k].edges.map(([a, b]) => ek(a, b)));
  const cell = (s, i, j) => [L.n - 1 - s[i], s[2 + j]];
  const legal = (s, a, t) => t[a] >= 0 && t[a] < L.n && [0, 1].every(o => {
    const [i, j] = a < 2 ? [a, o] : [o, a - 2]; return open[`h${i}v${j}`].has(ek(cell(s, i, j), cell(t, i, j)));
  });
  const next = s => { const r = []; for (let a = 0; a < 4; a++) for (const d of [-1, 1]) { const t = s.slice(); t[a] += d; if (legal(s, a, t)) r.push(t); } return r; };
  const bfs = s => { const prev = new Map([[s.join(), null]]), q = [s]; for (const u of q) for (const v of next(u)) if (!prev.has(v.join())) { prev.set(v.join(), u); q.push(v); } return { q, prev }; };
  const path_ = (s, t) => { const { prev } = bfs(s); if (!prev.has(t.join())) return null; const p = [t]; while (prev.get(p[0].join())) p.unshift(prev.get(p[0].join())); return p; };
  return { bfs, path: path_, next, cell };
}
function demo() { // deterministic placeholder: four random trees, best far pair over 400 draws
  let x = 7; const R = () => (x = (x * 48271) % 2147483647) / 2147483647, n = 5; let best = null;
  for (let k = 0; k < 400; k++) {
    const mazes = {};
    for (const m of ["h0v0", "h0v1", "h1v0", "h1v1"]) {
      const E = [], f = [...Array(25).keys()], find = a => f[a] === a ? a : f[a] = find(f[a]), edges = [];
      for (let r = 0; r < n; r++) for (let c = 0; c < n; c++) { if (c < 4) E.push([[c, r], [c + 1, r]]); if (r < 4) E.push([[c, r], [c, r + 1]]); }
      E.sort(() => R() - 0.5);
      for (const [a, b] of E) { const p = find(a[1] * n + a[0]), q = find(b[1] * n + b[0]); if (p !== q) { f[p] = q; edges.push([a, b]); } }
      mazes[m] = { edges };
    }
    const L = { n, pitch_units: true, mazes }, S = solver(L);
    for (const s of [[2, 2, 2, 2], [1, 3, 1, 3]]) { const a = S.bfs(s).q.at(-1), b = S.bfs(a).q.at(-1), l = S.path(a, b).length; if (!best || l > best.l) best = { l, L: { ...L, start: a, home: b } }; }
  }
  return best.L;
}
function layout(file) {
  const f = file || path.join(__dirname, "../sample_layout.json");
  if (existsSync(f)) { const j = JSON.parse(readFileSync(f)); return j.layout || j; }
  return demo();
}
module.exports = { solver, demo, layout };
