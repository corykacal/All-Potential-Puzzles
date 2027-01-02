// Seeded maker for Flush Cube. node make.js LEVEL SEED prints one design, its mazes and its measured play,
// node make.js table prints the means of seeds 1 to 6 for every level.
//
// Every maze is a tree of straight lanes. The maker takes the loose end of one lane at a time,
// drops it or hangs it elsewhere, and keeps what helps (simulated annealing). What counts:
// the length asked for, real choices on the way, a hand scramble that ends far from the cube,
// little luck for someone who only pushes inwards, and few lanes, so that a maze reads at a
// glance. A tree has no ring of lanes, which would cut a loose piece out of the plate.
// A start is handed out only when no sequence of inward pushes closes the cube from it.
"use strict";
const C = require("./cube.js"), {R} = C;

/** Stops per plate, straight lanes per maze, pushes from the start, and pushes a simulated person should need. */
const LEVELS = [{m: 3, lanes: 4, want: 8, effort: 15}, {m: 4, lanes: 5, want: 11, effort: 30}, {m: 4, lanes: 7, want: 16, effort: 80}, {m: 5, lanes: 9, want: 21, effort: 300}];

/** The up to four steps out of a cell, as [list, place in it, next cell]. */
const ways = (m, i, j) => [i < m - 1 && ["u", i * m + j, i + 1, j], i > 0 && ["u", (i - 1) * m + j, i - 1, j],
  j < m - 1 && ["v", i * m + j, i, j + 1], j > 0 && ["v", i * m + j - 1, i, j - 1]].filter(Boolean);
const open = (L, m, i, j) => ways(m, i, j).filter(([w, c]) => L[w][c]).length;

/** One small change that leaves the maze one tree: take the end of a lane, or a free cell, and drop or hang it. */
function change(L, m, dice) {
  const i = dice(m), j = dice(m), n = open(L, m, i, j);
  if (!i && !j || n > 1) return;
  for (const [w, c] of ways(m, i, j)) L[w][c] = 0;
  if (n && dice(2)) return;
  const on = ways(m, i, j).filter(([, , x, y]) => !x && !y || open(L, m, x, y));
  if (on.length) { const [w, c] = on[dice(on.length)]; L[w][c] = 1; }
}
const blank = (m, pairs) => pairs.map(() => ({u: Array(m * m).fill(0), v: Array(m * m).fill(0)}));

/** Leave out every lane that nobody can get to. Nothing changes for the player. */
function trim(d, G = C.graph(d)) {
  const {m, pairs} = d, lanes = blank(m, pairs), g = C.space(d);
  for (const at of G.at) {
    const s = C.code(g, at);
    pairs.forEach(([a, b], k) => {
      const c = at[a] * m + at[b];
      if (g.out[a][s]) lanes[k].u[c] = 1;
      if (g.out[b][s]) lanes[k].v[c] = 1;
    });
  }
  return {...d, lanes};
}

/** How much we like a design. Once it can no longer reach `least`, the slow parts are skipped. */
function score(d, {want, lanes}, least = -Infinity, mix = C.settled) {
  const G = C.graph(d), extra = trim(d, G).lanes.reduce((sum, L) => sum + Math.max(0, C.strokes(L, d.m) - lanes), 0);
  let s = 24 * (1 - Math.abs(G.depth - want) / want) + Math.min(G.size, 150) / 50 - 3 * extra;
  if (G.depth < want / 2 || s + 17 < least) return s;
  const q = C.quality(G, G.size - 1, 2);
  s += 12 * Math.min(.75, q.live) - .5 * Math.max(0, q.dull - 3);
  if (s + 8 < least) return s;
  const chance = mix(G), lucky = C.blind(G, chance).any;
  return s + 8 * Math.min(1, C.quantile(G.left, chance, .5) / (want * .5)) - 8 * Math.max(0, lucky - .05);
}

/** The farthest position that stays open however one pushes inwards. */
function start(G) {
  const {any} = C.inward(G), s = any.lastIndexOf(0);
  return s < 0 ? null : G.at[s];
}
/** Seeded hand scrambles: random pushes, never the same plate twice in a row. Those that somebody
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
function anneal(goal, seed, steps = 8000) {
  const {m, layout = "two"} = goal, {n, pairs} = C.LAYOUT[layout], dice = R.random(seed);
  const d = {n, m, home: Array(n).fill(0), pairs, lanes: blank(m, pairs)}, copy = all => all.map(L => ({u: L.u.slice(), v: L.v.slice()}));
  let now = score(d, goal), best = now, kept = copy(d.lanes);
  for (let k = 0; k < steps; k++) {
    const old = copy(d.lanes);
    for (let c = 1 + dice(3); c; c--) change(d.lanes[dice(pairs.length)], m, dice);
    const heat = 1.6 * (1 - k / steps) + .05, least = now + heat * R.ln((dice(1e6) + 1) / 1e6), next = score(d, goal, least);
    if (next >= least) now = next; else d.lanes = old;
    if (now > best) { best = now; kept = copy(d.lanes); }
  }
  return {score: best, design: trim({...d, lanes: kept})};
}

/** The best of a few runs, judged once more with a real hand scramble and the simulated person. */
function make(goal, seed, {runs = 4, steps = 8000} = {}) {
  let best = null, top = -Infinity;
  for (let k = 0; k < runs || !best && k < 4 * runs; k++) {
    const d = anneal(goal, seed * 1009 + k, steps).design, G = C.graph(d), s0 = start(G);
    if (!s0) continue;
    const off = R.ln(C.effort(G, C.find(G, s0), 60)[1] / goal.effort);
    const s = score(d, goal, -Infinity, x => C.scramble(x, 60)) - 3 * Math.abs(off);
    if (s > top) { top = s; best = {...d, seed, start: s0}; }
  }
  if (!best) throw Error("No design for this seed");
  return best;
}

/** The mazes as text, as they look from above: home is the @, its plate slides out to the right. */
function draw({m, lanes}) {
  const rows = [];
  for (let y = 2 * m - 2; y >= 0; y--) rows.push(lanes.map(L => {
    let t = "";
    for (let i = m - 1, j = y >> 1; i >= 0; i--) {
      if (y % 2) t += (L.v[i * m + j] ? "|" : " ") + (i ? " " : "");
      else t += (!i && !j ? "@" : open(L, m, i, j) ? "o" : ".") + (i ? L.u[(i - 1) * m + j] ? "-" : " " : "");
    }
    return t;
  }).join("     "));
  return rows.join("\n");
}

module.exports = {LEVELS, trim, score, start, scrambles, anneal, make, draw};

if (require.main === module && process.argv[2] === "table") {
  for (const goal of LEVELS) {
    const all = Array.from({length: 6}, (_, k) => C.measure(make(goal, k + 1), 100));
    const line = (name, get, digits = 0) => { const v = all.map(get), at = x => x.toFixed(digits); return name + " " + at(v.reduce((a, b) => a + b) / 6) + " (" + at(Math.min(...v)) + " to " + at(Math.max(...v)) + ")"; };
    const share = w => q => 100 * q.blind[60][w];
    console.log([goal.m + " stops", line("pushes", q => q.depth), line("positions", q => q.states), line("lanes per maze", q => (q.strokes[0] + q.strokes[1]) / 2, 1),
      line("simulated player", q => q.effort[1]), line("% of steps with a real choice", q => 100 * q.live), line("after 60 pushes by hand", q => q.mixed[60][1]),
      line("closed by inward pushes %: any", share("any")), line("full", share("full")), line("random", share("luck"))].join(", "));
  }
} else if (require.main === module) {
  const [level = 1, seed = 1] = process.argv.slice(2).map(Number), d = make(LEVELS[level], seed), q = C.measure(d);
  C.replay(d, d.start, C.solve(d));
  console.log(JSON.stringify(d));
  console.error(draw(d) + "\n" + JSON.stringify(q, (k, v) => typeof v === "number" ? +v.toFixed(3) : v));
}
