// How often does careless play open a puzzle? Exact answers for players who do not think.
// Still missing: the stored levels of Drawers, Loom and Flush Cube, and the tests.
//
// A player who picks moves by a fixed habit is a random walk on the positions of the puzzle.
// So the chance to be out within N moves and the mean number of moves need no dice: the chance
// of every position is carried along from move to move, and the mean solves one linear system.
// Beside the blind players stands one who half sees the way. The mean of that walk follows the
// time that people need, so every puzzle can report three numbers: its shortest solution, blind
// play and the expected effort. The answers are numbers of moves, never seconds.
// research/puzzles/careless_play.md says what they mean for a designer.
// Try: node lab/careless.js landslide
"use strict";

/** List every position that can be reached, breadth first. moves(s) gives the legal moves, each
 *  {to, part, way, lead}: the new state, the part that moves, its direction, and whether this is the
 *  winning part on its way out. Several stops of one part in one direction stand together, near ones
 *  first. A bare new state is enough when a puzzle has no parts. key turns a state into a number or
 *  a word. A position that fulfils goal has no moves. Null when there are more than limit. */
function chart({start, moves, goal = () => false, limit = 400000, key = s => s}) {
  const at = [start], id = new Map([[key(start), 0]]), off = [0], to = [], part = [], way = [], lead = [], win = [], deep = [0];
  const parts = new Map(), ways = new Map(), number = (m, v) => m.get(v) ?? (m.set(v, m.size), m.size - 1);
  for (let k = 0; k < at.length; k++) {
    win[k] = goal(at[k]) ? 1 : 0;
    for (const m of win[k] ? [] : moves(at[k])) {
      const s = m?.to ?? m, name = key(s);
      let n = id.get(name);
      if (n === undefined) { if (at.length >= limit) return null; id.set(name, n = at.length); at.push(s); deep.push(deep[k] + 1); }
      to.push(n); part.push(number(parts, m?.part)); way.push(number(ways, `${m?.part} ${m?.way}`)); lead.push(m?.lead ? 1 : 0);
    }
    off.push(to.length);
  }
  const c = {n: at.length, at, deep, parts: parts.size, off: Int32Array.from(off), to: Int32Array.from(to), part: Int32Array.from(part), way: Int32Array.from(way), lead: Uint8Array.from(lead), win: Uint8Array.from(win)};
  // far marks the last stop of each run. end is where the part stands after it has gone on as long as it can.
  const last = (k, w) => { for (let e = c.off[k + 1] - 1; e >= c.off[k]; e--) if (c.way[e] === w) return e; return -1; };
  c.far = new Uint8Array(to.length); c.end = Int32Array.from(to);
  for (let k = 0; k < c.n; k++) for (let e = c.off[k]; e < c.off[k + 1]; e++) {
    if (e + 1 < c.off[k + 1] && c.way[e + 1] === c.way[e]) continue;
    c.far[e] = 1;
    for (let v = k, n = c.to[e], f, steps = 0; n !== v && steps < c.n; steps++) { c.end[e] = v = n; if ((f = last(v, c.way[e])) < 0) break; n = c.to[f]; }
  }
  c.par = at.findIndex((_, k) => c.win[k]); if (c.par >= 0) c.par = deep[c.par];
  return c;
}

/** The habits. far: every push goes on until it catches. lead: the winning part goes out as far as it
 *  can whenever it gives. back "part": never the same part twice running. back "step": never straight
 *  back to the position before. A rule for the last move is dropped when nothing else can move. */
const players = {
  "any legal move": {}, "all the way": {far: 1}, "never straight back": {back: "step"}, "another part each time": {back: "part"},
  "another part, all the way": {far: 1, back: "part"}, "winning part first": {lead: 1, back: "part"}, "winning part first, all the way": {far: 1, lead: 1, back: "part"},
};

/** One player's walk. A cell is a position with what the player remembers of the last move, cell 0 is
 *  out. Row k lists the cells that can follow cell k and the odds of each. first holds the cells of the starts. */
function walk(c, {far, lead, back} = {}, starts = [0]) {
  const same = back === "part", step = back === "step", P = c.parts + 1, spot = [-1], memo = [-1], off = [0, 0], next = [], odds = [];
  const name = new Int32Array(same ? c.n * P : step ? c.n + c.to.length : c.n), lasts = e => lead && c.lead[e] && c.far[e];
  const goes = e => far || lasts(e) ? c.end[e] : c.to[e];
  const find = (v, m, e) => {
    if (c.win[v]) return 0;
    const i = same ? v * P + 1 + m : step && m >= 0 ? c.n + e : v;
    if (!name[i]) { name[i] = spot.length; spot.push(v); memo.push(m); }
    return name[i];
  };
  const first = Array.from(starts, v => find(v, -1));
  for (let k = 1; k < spot.length; k++) {
    const v = spot[k], list = [];
    for (let e = c.off[v]; e < c.off[v + 1]; e++) if (!far || c.far[e]) list.push(e);
    const others = memo[k] < 0 ? list : list.filter(e => (same ? c.part[e] : goes(e)) !== memo[k]), free = others.length ? others : list, out = free.filter(lasts), take = out.length ? out : free;
    for (const e of take) {
      const t = goes(e);
      next.push(find(t, same ? c.part[e] : step ? v : -1, step ? list.find(f => goes(f) === t) : 0)); odds.push(1 / take.length);
    }
    if (!take.length) { next.push(k); odds.push(1); } // nothing moves any more
    off.push(next.length);
  }
  return {n: spot.length, first: Int32Array.from(first), spot, off: Int32Array.from(off), next: Int32Array.from(next), odds: Float64Array.from(odds)};
}

/** The rows read backwards: from[into[k]] up to from[into[k + 1] - 1] lead to k. */
function reverse(n, off, next) {
  const into = new Int32Array(n + 1), from = new Int32Array(next.length);
  for (const t of next) into[t + 1]++;
  for (let k = 0; k < n; k++) into[k + 1] += into[k];
  const top = into.slice();
  for (let k = 0, e = 0; k < n; k++) for (; e < off[k + 1]; e++) from[top[next[e]]++] = k;
  return {into, from};
}

/** The fewest moves from every position to the way out, -1 where it is lost. */
function gaps(c) {
  const {into, from} = reverse(c.n, c.off, c.to), gap = new Int32Array(c.n).fill(-1), todo = [];
  for (let k = 0; k < c.n; k++) if (c.win[k]) { gap[k] = 0; todo.push(k); }
  for (const k of todo) for (let e = into[k]; e < into[k + 1]; e++) if (gap[from[e]] < 0) { gap[from[e]] = gap[k] + 1; todo.push(from[e]); }
  return gap;
}

/** The player who half sees the way, after Jarusek and Pelanek. In a position that is d moves from the way
 *  out every next position has the weight d, and bonus more when it is nearer. So the play is loose far away and
 *  almost straight at the end. A position that has lost the way out is never entered. They found that the mean
 *  number of moves follows the time of people best with a bonus near 25, in three kinds of puzzles. */
function guided(c, bonus = 25, starts = [0]) {
  const gap = gaps(c), name = new Int32Array(c.n), spot = [-1], off = [0, 0], next = [], odds = [];
  for (let k = 0; k < c.n; k++) if (!c.win[k]) { name[k] = spot.length; spot.push(k); }
  for (let i = 1; i < spot.length; i++) {
    const k = spot[i], near = new Set(), weight = v => gap[k] + (gap[v] < gap[k] ? bonus : 0);
    if (gap[k] > 0) for (let e = c.off[k]; e < c.off[k + 1]; e++) if (c.to[e] !== k && gap[c.to[e]] >= 0) near.add(c.to[e]);
    let all = 0; for (const v of near) all += weight(v);
    for (const v of near) { next.push(name[v]); odds.push(weight(v) / all); }
    if (!near.size) { next.push(i); odds.push(1); }
    off.push(next.length);
  }
  return {n: spot.length, first: Int32Array.from(starts, v => name[v]), spot, off: Int32Array.from(off), next: Int32Array.from(next), odds: Float64Array.from(odds)};
}

/** The chance to be out after each number of moves in marks, which ascend. A game begins at any of the starts. */
function within(w, marks) {
  let p = new Float64Array(w.n), q = new Float64Array(w.n);
  const out = [];
  for (const k of w.first) p[k] += 1 / w.first.length;
  for (let t = 0; out.length < marks.length; t++) {
    while (out.length < marks.length && marks[out.length] <= t) out.push(p[0]);
    q.fill(0); q[0] = p[0];
    for (let k = 1, e = 0; k < w.n; k++) { const z = w.off[k + 1], v = p[k]; if (v) for (; e < z; e++) q[w.next[e]] += v * w.odds[e]; else e = z; }
    [p, q] = [q, p];
  }
  return out;
}

/** The same chance for every start of the walk, counted from the last move backwards. */
function everywhere(w, moves) {
  let u = new Float64Array(w.n), v = new Float64Array(w.n);
  u[0] = v[0] = 1;
  for (let t = 0; t < moves; t++) {
    for (let k = 1, e = 0; k < w.n; k++) { const z = w.off[k + 1]; let s = 0; for (; e < z; e++) s += w.odds[e] * u[w.next[e]]; v[k] = s; }
    [u, v] = [v, u];
  }
  return Float64Array.from(w.first, k => u[k]);
}

/** Solve x(k) = b(k) + the mean of x over row k for the cells in order, x = 0 elsewhere. The cells stand
 *  in order of their distance from the way out. Stabilized biconjugate gradients, eased by one sweep away
 *  from the way out and one back. error is the largest amount by which an equation fails in the end. */
function settle(w, order, b, want = 1e-9, most = 4000) {
  const n = w.n, [x, keep, r, h, p, v, t, y, z, g] = Array.from({length: 10}, () => new Float64Array(n)), {off, next, odds} = w;
  const row = (a, k) => { let s = 0; for (let e = off[k]; e < off[k + 1]; e++) s += odds[e] * a[next[e]]; return s; };
  const stay = new Float64Array(n); for (const k of order) { let s = 1; for (let e = off[k]; e < off[k + 1]; e++) if (next[e] === k) s -= odds[e]; stay[k] = s; }
  const dot = (a, c) => { let s = 0; for (const k of order) s += a[k] * c[k]; return s; };
  const times = (a, out) => { for (const k of order) out[k] = a[k] - row(a, k); };
  const ease = (a, out) => { g.fill(0); for (const k of order) g[k] = (a[k] + row(g, k)) / stay[k]; out.fill(0); for (let i = order.length; i--;) { const k = order[i]; out[k] = g[k] + row(out, k) / stay[k]; } };
  const check = () => { let m = 0; times(x, r); for (const k of order) m = Math.max(m, Math.abs(r[k] = b[k] - r[k])); return m; };
  let best = check(), rho = 0;
  for (let i = 1, idle = 0; i <= most && best > want && idle < 9; i++) {
    if (!rho) { p.set(r); for (const k of order) h[k] = r[k] * (1 + idle * k % 7); rho = dot(h, r); } // begin again from what is still wrong
    ease(p, y); times(y, v);
    const alpha = rho / dot(h, v);
    for (const k of order) r[k] -= alpha * v[k];
    ease(r, z); times(z, t);
    const omega = dot(t, r) / (dot(t, t) || 1);
    for (const k of order) { x[k] += alpha * y[k] + omega * z[k]; r[k] -= omega * t[k]; }
    const now = dot(h, r), beta = now / rho * (alpha / omega);
    let size = 0;
    for (const k of order) { p[k] = r[k] + beta * (p[k] - omega * v[k]); size = Math.max(size, Math.abs(r[k])); }
    rho = now;
    if (size > want && size < 1e12 && beta && Number.isFinite(beta) && i % 500) continue;
    const error = check(); rho = 0;
    if (error < best) { idle = error < best / 2 ? 0 : idle + 1; best = error; keep.set(x); } else { idle++; x.set(keep); check(); }
  }
  x.set(keep);
  return {x, error: check()};
}

/** For every start of the walk: ever, the chance to get out at all, and mean, the mean number of moves,
 *  Infinity when ever is below 1. slack is the largest relative error of the means. It is proved, not
 *  guessed: if every equation holds up to e < 1, the true mean lies between x/(1+e) and x/(1-e), since
 *  the inverse of the system has no negative entry. */
function mean(w) {
  const {into, from} = reverse(w.n, w.off, w.next), good = new Uint8Array(w.n), trap = new Uint8Array(w.n);
  const spread = (mark, todo) => { for (const k of todo) for (let e = into[k]; e < into[k + 1]; e++) if (!mark[from[e]]) { mark[from[e]] = 1; todo.push(from[e]); } return todo; };
  good[0] = 1;
  const order = Int32Array.from(spread(good, [0]).slice(1)), lost = [];        // cells from which the way out is open, near ones first
  for (let k = 1; k < w.n; k++) if (!good[k]) { lost.push(k); trap[k] = 1; }
  spread(trap, lost);                                                          // cells from which the way out can be lost
  const b = new Float64Array(w.n).fill(1), {x, error} = settle(w, order, b), ever = new Float64Array(w.first.length).fill(1);
  const means = Float64Array.from(w.first, k => k && trap[k] ? Infinity : x[k]);
  if (lost.length) {
    for (const k of order) { b[k] = 0; for (let e = w.off[k]; e < w.off[k + 1]; e++) if (!w.next[e]) b[k] += w.odds[e]; }
    const u = settle(w, order, b).x;
    w.first.forEach((k, i) => { if (k && trap[k]) ever[i] = Math.min(1, Math.max(0, u[k])); });
  }
  return {mean: means, ever, slack: error < 1 ? error / (1 - error) : Infinity};
}

/** Players who repeat a short rhythm for ever, say left, front, right, back. A beat pushes one part in one
 *  direction all the way; a beat that finds no room is lost. share is the part of all rhythms with at most
 *  `longest` beats that opens the puzzle within each number of beats in marks, ever the part that opens it
 *  at all, and best the quickest one. A rhythm that comes back to a position it began a round in never opens. */
function rhythms(c, longest, marks) {
  const S = Math.max(...c.way) + 1, go = new Int32Array(c.n * S).map((_, i) => i / S | 0), count = marks.map(() => 0), round = new Int32Array(c.n);
  for (let k = 0; k < c.n; k++) for (let e = c.off[k]; e < c.off[k + 1]; e++) if (c.far[e]) go[k * S + c.way[e]] = c.end[e];
  let words = 0, opens = 0, best = null;
  for (let size = 1; size <= longest; size++) for (let code = 0; code < S ** size; code++) {
    const word = Array.from({length: size}, (_, i) => Math.floor(code / S ** i) % S);
    let v = 0, t = 0;
    for (words++; !c.win[v] && round[v] !== words;) { round[v] = words; for (let i = 0; i < size && !c.win[v]; i++, t++) v = go[v * S + word[i]]; }
    if (c.win[v]) { opens++; marks.forEach((m, i) => { if (t <= m) count[i]++; }); if (!best || t < best.beats) best = {beats: t, word}; }
  }
  return {words, share: count.map(v => v / words), ever: opens / words, best};
}

/** One player's answers: the chances within marks, the mean, the chance to get out at all. */
function judge(w, marks) { const m = mean(w); return {within: within(w, marks), mean: m.mean[0], ever: m.ever[0], slack: m.slack}; }

/** Every careless player on one puzzle: {name: {within: [..], mean, ever}}. marks are the numbers of moves. */
function careless(c, {marks = [50, 100, 200], longest = 4, who = players} = {}) {
  const out = {};
  for (const [name, habit] of Object.entries(who)) out[name] = judge(walk(c, habit), marks);
  if (longest) { const r = rhythms(c, longest, marks); out["a short rhythm"] = {within: r.share, mean: NaN, ever: r.ever, best: r.best}; }
  return out;
}

/** What a puzzle reports. shortest: the fewest moves that open it. blind: the mean number of moves of a player
 *  who makes any legal move. luck: the largest chance of any careless player to be out within each number of moves
 *  in marks, and who that is at the last one. effort: the mean of the player who half sees the way. */
function report(c, {marks = [50, 100, 200], longest = 4, bonus = 25} = {}) {
  const all = Object.entries(careless(c, {marks, longest})), last = marks.length - 1, top = all.reduce((a, b) => b[1].within[last] > a[1].within[last] ? b : a);
  return {shortest: c.par, positions: c.n, blind: all[0][1].mean, luck: marks.map((_, i) => Math.max(...all.map(x => x[1].within[i]))), who: top[0], effort: mean(guided(c, bonus)).mean[0]};
}

const pc = v => (100 * v).toFixed(v > 0 && v < .01 ? 2 : 1).padStart(8), whole = v => (Number.isNaN(v) ? "" : v === Infinity ? "never" : v < 1e6 ? v.toFixed(0) : v.toExponential(1)).padStart(9);
/** The answers as a small table. Chances are in percent, the last column is the chance to get out at all. */
function table(title, result, marks = [50, 100, 200]) {
  return [title, `${"".padEnd(32)}${marks.map(m => `${m}`.padStart(8)).join("")}${"mean".padStart(9)}${"ever".padStart(8)}`,
    ...Object.entries(result).map(([n, r]) => `${n.padEnd(32)}${r.within.map(pc).join("")}${whole(r.mean)}${pc(r.ever)}`)].join("\n");
}
/** One puzzle in one line: shortest, positions, blind mean, largest chances, effort, and the luckiest player. */
const line = (name, r) => `${name.padEnd(26)}${`${r.shortest}`.padStart(5)}${`${r.positions}`.padStart(8)}${whole(r.blind)}${r.luck.map(pc).join("")}${whole(r.effort)}  ${r.who}`;
const head = marks => `${"".padEnd(26)}${"short".padStart(5)}${"places".padStart(8)}${"blind".padStart(9)}${marks.map(m => `<=${m}`.padStart(8)).join("")}${"effort".padStart(9)}  luckiest`;

/** Readers: each turns a puzzle of this repository into a chart. */
const read = {
  /** A Landslide box. A move tips one side down; the part that the player remembers is the axis. Rough
   *  tips may stop anywhere. A tip that moves nothing still counts, as nobody can see into a shaken box. */
  landslide(d, rough = false, limit) {
    const R = require("./landslide/rules.js"), b = R.plan(d), reach = rough ? Array.from({length: Math.max(b.w, b.h) - 1}, (_, i) => i + 1) : [99];
    return chart({start: b.start, key: s => R.code(b, s), goal: s => s[0] === b.N, limit,
      moves: s => [0, 1, 2, 3].flatMap(t => reach.map(r => { const to = R.tilt(b, s, t, r); return {to, part: t >> 1, way: t & 1, lead: t === 1 && to[0] > s[0]}; }))});
  },
};

/** The levels that are stored in this repository, one [name, chart] after another. */
const stored = {
  *landslide() {
    const R = require("./landslide/rules.js"), file = require("fs").readFileSync(`${__dirname}/landslide/site/landslide-page.js`, "utf8");
    const levels = R.levels || JSON.parse(/LEVELS=R\.levels\|\|(\[[\s\S]*?\n {2}\]);/.exec(file)[1]);
    for (const [l, list] of levels.entries()) for (const [i, [board]] of list.entries()) yield [`level ${l + 1} box ${i + 1}`, read.landslide(R.parse(board.split("/")))];
  },
};

module.exports = {chart, players, walk, guided, gaps, within, everywhere, settle, mean, rhythms, careless, report, table, line, head, read, stored};

if (require.main === module) {
  const [what, ...rest] = process.argv.slice(2), marks = [50, 100, 200];
  if (stored[what] && !rest.length) {
    console.log(`${what}\n${head(marks)}`);
    for (const [name, c] of stored[what]()) console.log(line(name, report(c, {marks})));
  } else if (what === "landslide") {
    const R = require("./landslide/rules.js"), c = read.landslide(R.parse(rest[0].split("/")));
    console.log(table(`${c.par} tips, ${c.n} positions`, {...careless(c, {marks, longest: 6}), "half sees the way": judge(guided(c), marks)}, marks));
  } else console.log("node lab/careless.js landslide            every stored box, one line each\nnode lab/careless.js landslide \"...AAA/.BBC../...C../..DEEF/.GD..F/.GHHoF>\"   one box in full");
}
