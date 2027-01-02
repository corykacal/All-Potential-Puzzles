// Four candidate win/rule schemes at comparable part counts; seeded hill climb on proved click distance.
"use strict";
const C = require("./core.js"), fs = require("fs");
const ri = (r, n) => Math.floor(r() * n);
function gate(r, K, J, n, m, sites) { const L = { n, m, K, J, sites, solid: [], teeth: [], pocket: [], top: 0, exit: ri(r, n), start: { w: Array(K).fill(0), b: Array(J).fill(0) } };
  for (let i = 0; i < K; i++) { L.solid.push(1 + ri(r, (1 << n) - 1)); L.teeth.push(Array.from({ length: J }, () => ri(r, 1 << m))); L.pocket.push(ri(r, n)); } return L; }
function mutGate(r, A) { const L = structuredClone(A), c = 1 + ri(r, 2); for (let q = 0; q < c; q++) { const i = ri(r, L.K), x = r();
  if (x < .4) L.solid[i] ^= 1 << ri(r, L.n); else if (x < .8) L.teeth[i][ri(r, L.J)] ^= 1 << ri(r, L.m); else if (x < .93) L.pocket[i] = ri(r, L.n); else L.exit = ri(r, L.n); } return L; }
// nested sleeves: turn-only T0,T1 and slide-only S0,S1 nested T0<S0<T1<S1; a sleeve only touches its neighbours
function nest(r) { const n = 6, m = 4, L = { n, m, K: 2, J: 2, start: { w: [0, 0], b: [0, 0] }, tables: [] };
  for (let i = 0; i < 2; i++) { L.tables.push([]); for (let j = 0; j < 2; j++) { const t = new Uint8Array(n * m); if (!(i === 0 && j === 1)) for (let k = 0; k < n * m; k++) t[k] = r() < .3 ? 1 : 0; L.tables[i].push(t); } } return L; }
function mutNest(r, A) { const L = structuredClone(A), [i, j] = [[0, 0], [1, 0], [1, 1]][ri(r, 3)]; for (let q = 0; q < 2; q++) L.tables[i][j][ri(r, L.n * L.m)] ^= 1; return L; }
const cand = {
  "carry 3w3b": ["carry", r => gate(r, 3, 3, 6, 3, [0, 2, 4]), mutGate], "carry 4w3b": ["carry", r => gate(r, 4, 3, 6, 3, [0, 2, 4]), mutGate],
  "shaft 3w3b": ["shaft", r => gate(r, 3, 3, 6, 3, [0, 2, 4]), mutGate], "shaft 4w3b": ["shaft", r => gate(r, 4, 3, 6, 3, [0, 2, 4]), mutGate],
  "two wheels 4 bars, bar lifts out": ["bar", r => gate(r, 2, 4, 8, 4, [0, 2, 4, 6]), mutGate],
  "nested sleeves": ["bar", r => nest(r), mutNest] };
module.exports = { gate, mutGate, ri };
if (require.main === module) { const out = {};
  for (const [name, [mode, mk, mut]] of Object.entries(cand)) { const res = [];
    for (let seed = 1; seed <= 6; seed++) { const r = C.rng(seed * 7919); let A = mk(r), a = -1; const t0 = Date.now();
      for (let it = 0; it < 1500 && Date.now() - t0 < 7000; it++) { const B = a < 0 ? mk(r) : mut(r, A), s = C.solve(B, mode); const v = s && s.dist > 0 ? s.dist : -1; if (v >= a) { A = B; a = v; } }
      const c = C.solve(A, mode), h = C.solve(A, mode, { hand: true }); 
      const fl = []; let f = 0; c.path.forEach((x, k) => { const g = x[2].at(-1); while (f < g) { fl.push(k + 1); f++; } });
      res.push({ clicks: c.dist, hands: h.dist, ways: c.ways, floors: fl, L: A }); }
    res.sort((x, y) => y.clicks - x.clicks); out[name] = res; console.log(name.padEnd(34), res.map(x => x.clicks + "c/" + x.hands + "h[" + x.floors + "]").join("  ")); }
  fs.writeFileSync(__dirname + "/candidates.json", JSON.stringify(out, (k, v) => v instanceof Uint8Array ? [...v] : v)); }
