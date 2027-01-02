// Seeded search for Flush Cube mazes: node make.js three 5 1 [steps]
// Still missing: choice, effort and scramble goals. This version only looks for long solutions.
"use strict";
const C = require("./cube.js"), {R} = C;

/** Change one cell at a time and keep what makes the longest shortest solution longer. */
function make(layout, m, seed, steps = 20000, home = null) {
  const {n, pairs} = C.LAYOUT[layout], dice = R.random(seed), cells = m * m;
  const d = {layout, n, m, seed, home: home || Array(n).fill(m >> 1), pairs,
    rule: pairs.map(() => Array.from({length: cells}, () => +(dice(100) < 75)))};
  const keep = pairs.map(([a, b]) => d.home[a] * m + d.home[b]);
  keep.forEach((c, k) => { d.rule[k][c] = 1; });
  const score = () => {
    if (!d.rule.every(r => R.anchored(r, m))) return -1;
    const G = C.graph(d);
    return G.depth + Math.min(G.size, 999) / 1000;
  };
  let now = score(), best = now, saved = JSON.stringify(d.rule);
  for (let t = 0; t < steps; t++) {
    const k = dice(pairs.length), c = dice(cells);
    if (c === keep[k]) continue;
    d.rule[k][c] ^= 1;
    const next = score(), heat = 1.2 * (1 - t / steps) + .05;
    if (next >= now || next > 0 && dice(1e6) / 1e6 < 2 ** ((next - now) / heat)) now = next;
    else d.rule[k][c] ^= 1;
    if (now > best) { best = now; saved = JSON.stringify(d.rule); }
  }
  d.rule = JSON.parse(saved);
  const G = C.graph(d);
  d.start = G.at[G.size - 1];
  return d;
}

module.exports = {make};
if (require.main === module) {
  const [layout = "three", m = 5, seed = 1, steps = 20000] = process.argv.slice(2);
  const d = make(layout, +m, +seed, +steps);
  C.replay(d, d.start, C.solve(d, d.start));
  console.log(JSON.stringify(d));
  console.error(JSON.stringify(C.measure(d)));
}
