// Seeded maker for Flush Cube. node make.js LEVEL SEED [stops] prints one design and its measured play.
//
// It flips one maze cell at a time and keeps what helps (simulated annealing). What counts:
// the length asked for, real choices on the way, a hand scramble that ends far from the cube,
// and little luck for someone who only pushes inwards. What is not allowed: loose bits of wall,
// and walls or openings that touch only at a corner, because such a plate could not be printed.
// A start is handed out only when no sequence of inward pushes closes the cube from it.
"use strict";
const C = require("./cube.js"), {R} = C;

/** Stops per bar, pushes from the farthest position, and pushes a simulated person should need. */
const LEVELS = [{m: 5, want: 10, effort: 25}, {m: 5, want: 17, effort: 90}, {m: 6, want: 23, effort: 300}, {m: 6, want: 28, effort: 900}];

/** Close every cell that no reachable position uses. Nothing changes for the player. */
function trim(d, G = C.graph(d)) {
  const {m} = d;
  return {...d, rule: d.pairs.map(([a, b]) => {
    const r = Array(m * m).fill(0);
    for (const s of G.at) r[s[a] * m + s[b]] = 1;
    return r;
  })};
}

/** What is still wrong with the mazes as shapes. Zero means they can be printed. */
const flaws = d => d.rule.reduce((sum, r) => sum + R.corners(r, d.m) + (R.anchored(r, d.m) ? 0 : 1), 0);

/** How much we like a design. Once it can no longer reach `least`, the slow parts are skipped. */
function score(d, want, least = -Infinity, mix = C.settled) {
  const G = C.graph(d);
  let s = 24 * (1 - Math.abs(G.depth - want) / want) + Math.min(G.size, 200) / 200 - .8 * flaws(trim(d, G));
  if (G.depth < want / 2 || s + 12.5 < least) return s;
  const q = C.quality(G, G.size - 1, 2);
  s += 6 * Math.min(.75, q.live) - .5 * Math.max(0, q.dull - 3);
  if (s + 8 < least) return s;
  const chance = mix(G), lucky = C.blind(G, chance).any;
  return s + 8 * Math.min(1, C.quantile(G.left, chance, .5) / (want * .5)) - 8 * Math.max(0, lucky - .05);
}

/** The farthest position that stays open however one pushes inwards. */
function start(G) {
  const {any} = C.inward(G), s = any.lastIndexOf(0);
  return s < 0 ? null : G.at[s];
}
/** Seeded hand scrambles: random pushes, never the same bar twice in a row. Those that somebody
 *  could close by pushing inwards only are thrown away, unless all are asked for. */
function scrambles(d, seed, count, pushes = 60, all = false) {
  const G = C.graph(d), {any} = C.inward(G), dice = R.random(seed), list = [];
  let tried = 0;
  for (; list.length < count && tried < 100 * count; tried++) {
    let s = 0;
    for (let k = 0, last = -1; k < pushes; k++) {
      const other = G.next[s].filter(x => x[1] !== last), ways = other.length ? other : G.next[s];
      [s, last] = ways[dice(ways.length)];
    }
    if (all || !any[s]) list.push(G.at[s]);
  }
  return {list, tried};
}

/** One run of the search from one seed. */
function anneal({m, want, home = 0, layout = "three"}, seed, steps = 8000) {
  const {n, pairs} = C.LAYOUT[layout], dice = R.random(seed), keep = home * (m + 1);
  const d = {n, m, home: Array(n).fill(home), pairs, rule: pairs.map(() => Array.from({length: m * m}, (_, k) => +(k === keep || dice(100) < 78)))};
  let now = score(d, want), best = now, kept = d.rule.map(r => r.slice());
  for (let k = 0; k < steps; k++) {
    const r = d.rule[dice(pairs.length)], c = dice(m * m);
    if (c === keep) continue;
    r[c] ^= 1;
    const heat = 1.6 * (1 - k / steps) + .05, least = now + heat * R.ln((dice(1e6) + 1) / 1e6), next = score(d, want, least);
    if (next >= least) now = next; else r[c] ^= 1;
    if (now > best) { best = now; kept = d.rule.map(x => x.slice()); }
  }
  return {score: best, design: trim({...d, rule: kept})};
}

/** The best of a few runs that can be printed, judged once more with a real hand scramble and the
 *  simulated person. It starts from the farthest position. */
function make(goal, seed, {runs = 4, steps = 8000} = {}) {
  let best = null, top = -Infinity;
  for (let k = 0; k < runs || !best && k < 4 * runs; k++) {
    const d = anneal(goal, seed * 1009 + k, steps).design, G = C.graph(d);
    if (flaws(d) || !start(G)) continue;
    const off = R.ln(C.effort(G, C.find(G, start(G)), 60)[1] / goal.effort);
    const s = score(d, goal.want, -Infinity, x => C.scramble(x, 60)) - 3 * Math.abs(off);
    if (s > top) { top = s; best = {...d, seed, start: start(G)}; }
  }
  if (!best) throw Error("No printable design for this seed");
  return best;
}

module.exports = {LEVELS, trim, flaws, score, start, scrambles, anneal, make};

if (require.main === module) {
  const [level = 2, seed = 1, stops] = process.argv.slice(2).map(Number), goal = {...LEVELS[level], ...stops && {m: stops}};
  const d = make(goal, seed), q = C.measure(d);
  C.replay(d, d.start, C.solve(d));
  console.log(JSON.stringify(d));
  console.error(JSON.stringify(q, (k, v) => typeof v === "number" ? +v.toFixed(3) : v));
}
