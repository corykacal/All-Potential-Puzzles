// Independent rule reading for CAD checks: BFS over the layout JSON.
"use strict";
const { readFileSync } = require("fs"), path = require("path");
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
function layout(file) {
  const j = JSON.parse(readFileSync(file || path.join(__dirname, "../logic/samples/medium.json")));
  return j.layout || j;
}
module.exports = { solver, layout };
