// Checks quick_reset.js against a slow reference: every laying listed, every tilt taken from rules.js, every pair of layings followed.
// Use: node test_quick_reset.js [boxes, 150 unless given]
//      node test_quick_reset.js all 6 3222/3222 from to     every way to fill the lanes, one part of the list in the order of search.js, against the complete search of engine.js
"use strict";
const R = require("./rules.js"), {quick, SIDES, CORNER} = require("./quick_reset.js"), whole = process.argv[2] === "all", boxes = whole ? 0 : +process.argv[2] || 150, die = R.random(7);
let bad = 0, done = 0; const must = (ok, what, x) => { done++; if (!ok && bad++ < 5) console.log("FAIL", what, x === undefined ? "" : JSON.stringify(x)); };

/** The slow reference for one box. Layings are numbered as in quick_reset.js. */
function slow(w, h, slot, x, y, coin) {
  const bars = []; x.forEach((l, r) => l.forEach(n => bars.push({axis: "x", x: 0, y: r, n}))); y.forEach((l, c) => l.forEach(n => bars.push({axis: "y", x: c, y: 0, n})));
  const b = R.plan({w, h, slot, coin: [0, 0], bars}), N = w * h, room = bars.map(p => (p.axis === "x" ? w : h) - p.n + 1), size = room.reduce((a, r) => a * r, 1);
  const open = v => { const c = coin ? Math.floor(v / size) : N, s = [c]; let u = v % size; for (let i = bars.length - 1; i >= 0; i--) { const a = u % room[i]; s[i + 1] = bars[i].axis === "x" ? bars[i].y * w + a : a * w + bars[i].x; u = (u - a) / room[i]; } return s; };
  const shut = s => { let v = coin ? s[0] : 0; bars.forEach((p, i) => { v = v * room[i] + (p.axis === "x" ? s[i + 1] % w : s[i + 1] / w | 0); }); return v; };
  const fits = s => { for (let i = 1; i < bars.length; i++) if (bars[i].axis === bars[i - 1].axis && (bars[i].axis === "x" ? bars[i].y === bars[i - 1].y : bars[i].x === bars[i - 1].x) && s[i + 1] < s[i]) return false; return R.fill(b, s); };
  const all = []; for (let v = 0, top = size * (coin ? N + 1 : 1); v < top; v++) if (fits(open(v))) all.push(v);
  const num = new Map(all.map((v, i) => [v, i])), next = all.map(v => { const s = open(v); return [0,1,2,3].map(t => num.get(shut(R.tilt(b, s, t)))); });
  return {all, num, next, size, N, out: coin ? all.findIndex(v => v >= N * size) : -1};
}
/** Does some word bring all layings together? Every pair is followed backwards from the pairs that are already one. */
function merges({all, next}) { const n = all.length, back = Array.from({length: n}, () => [[], [], [], []]), met = new Uint8Array(n * n), todo = []; next.forEach((r, k) => r.forEach((u, t) => back[u][t].push(k)));
  for (let i = 0; i < n; i++) { met[i * n + i] = 1; todo.push(i * n + i); } for (let i = 0; i < todo.length; i++) { const a = todo[i] / n | 0, b = todo[i] % n; for (let t = 0; t < 4; t++) for (const c of back[a][t]) for (const d of back[b][t]) if (!met[c * n + d]) { met[c * n + d] = 1; todo.push(c * n + d); } } return todo.length === n * n; }
/** Positions from which the coin can leave. */
function frees({all, next, size, N}) { const back = all.map(() => []), ok = new Uint8Array(all.length), todo = []; next.forEach((r, k) => r.forEach(u => back[u].push(k))); all.forEach((v, i) => { if (v >= N * size) { ok[i] = 1; todo.push(i); } }); for (const u of todo) for (const k of back[u]) if (!ok[k]) { ok[k] = 1; todo.push(k); } return ok; }
/** A random way to fill the lanes. */
function fill(lanes, room, bars) { const out = Array.from({length: lanes}, () => []); for (let k = 0; k < bars; k++) { const l = out[die(lanes)], n = 2 + die(Math.min(3, room - 1)); if (l.reduce((a, b) => a + b, n) <= room) l.splice(die(l.length + 1), 0, n); } return out; }

/** Every filling of one part: the answers of quick_reset.js against the complete search of engine.js, and the time that each takes. The times are only shown, nothing hangs on them. */
function census(side, spec, from, to) {
  const {engine, rack, packs, rests} = require("./engine.js"), W = +side, E = engine(W, W, W - 1), G = engine(W, W, W - 1, 18), B = rack(E), Q = quick(W, W, W - 1, 18), [X, Y] = spec.split("/").map(l => packs(W, W, [...l].map(Number))), total = X.length * Y.length, time = {}, c = {}, add = (k, n = 1) => c[k] = (c[k] || 0) + n;
  const clock = (k, f) => { const t = process.hrtime.bigint(), r = f(); time[k] = (time[k] || 0) + Number(process.hrtime.bigint() - t) / 1e6; return r; }, load = (x, y) => { let i = 0, j = 0; x.forEach((l, r) => l.forEach(n => { E.row[i] = r; E.xn[i] = n; E.xf[i] = (1 << n) - 1; E.rx[i++] = W - n + 1; })); y.forEach((l, k) => l.forEach(n => { E.col[j] = k; E.yn[j] = n; E.yf[j] = (1 << n) - 1; E.ry[j++] = W - n + 1; })); E.nx = i; E.ny = j; B.load(); };
  const tip = (v, t) => { B.set(v); B.tip(t, 99); return B.get(); }, push = (set, word) => { for (const ch of word) { const next = new Set(); for (const v of set) next.add(tip(v, SIDES.indexOf(ch))); set = next; } return set; };
  /** Fewest tips that bring every laying to one place. left and back: the layings that a first tip to these sides leaves. */
  const least = (left, back) => { let now = [[left, 2], [push(left, "R"), 2], [back, 0], [push(back, "F"), 0]]; const seen = new Set(); for (let n = 1; now.length; n++) { const next = []; for (const [set, side] of now) { if (set.size === 1) return n; for (const t of [side, side + 1]) { const u = push(set, SIDES[t]), k = side + ":" + [...u].sort((a, b) => a - b); if (!seen.has(k)) { seen.add(k); next.push([u, 2 - side]); } } } now = next; } return 0; };
  let step = 1000003; while (total % step === 0) step += 2;
  for (let k = +from; k < Math.min(+to, total); k++) {
    const id = k * step % total, x = X[id / Y.length | 0], y = Y[id % Y.length]; load(x, y); Q.load(x, y); add("fillings"); const r = clock("quick reset", () => Q.reset()); if (r.why === "no laying") { must(!E.one(), "no laying", id); continue; } must(E.one(), "laying", id); add("laid");
    // The answer of quick_reset.js, proved again with the tips of engine.js from every laying that a first tip to the left leaves.
    const left = new Set(clock("list", () => B.layings())), back = new Set(rests(E, 2, false)), one = CORNER.map((_, i) => Q.rest(i, 2).length === 1); one.forEach((o, i) => { if (o) add("one in corner " + i); }); if (one.every(o => o)) add("one in all corners");
    if (r.word) { must(push(left, r.word).size === 1, "word", id); add("reset"); if (r.corner === undefined) add("reset without a corner"); add("shortest " + least(left, back)); } else add(r.why);
    if (r.why === "two groups") { const [a, b] = r.proof.map(g => new Set(g)); for (const g of [a, b]) for (const v of g) for (let t = 0; t < 4; t++) must(g.has(tip(v, t)), "closed", id); must(![...a].some(v => b.has(v)), "apart", id); }
    if (r.why === "a pair") { const seen = new Set([r.proof.join()]); for (const k of seen) { const [u, v] = k.split(",").map(Number); must(u !== v, "pair", id); for (let t = 0; t < 4; t++) seen.add(tip(u, t) + "," + tip(v, t)); } }
    if (CORNER.some((_, i) => Q.rest(i, 2, true).length === 1)) add("one in a corner with the coin");
    // The reset left, back, right, front, twice; then the coin: a start that is never lost, and no dead end from any handling.
    const end = clock("every", () => push(new Set(rests(E, 2, false)), "RFLBRF")); if (end.size > 1) continue; must(!!r.word, "missed", id); add("twice round"); B.set([...end][0]); E.cup(); E.tip(0, 99); if (E.out()) continue; E.tip(2, 99); if (E.out()) continue; const v = E.get(), d = E.board(); add("coin in");
    const n = clock("flow", () => E.clean([v], 65000)), safe = clock("quick flow", () => Q.sinks([v], 1, true)); must(n && safe, "room", id); must(!E.stuck === !safe.length, "never lost", id); if (E.stuck) continue; add("never lost"); let far = 0; for (let i = 0; i < n; i++) if (E.left[i] > far) far = E.left[i]; if (far >= 6) add("never lost, far");
    G.load(d); const m = clock("free", () => G.clean(rests(E, 2, true), 1.3e5)), traps = clock("quick free", () => Q.sinks(Q.rest(0, Infinity, true), Infinity, true)); must(m && traps, "room", id); const pocket = new Set(); let dead = false; for (let u = 0; u < G.size && G.stuck && !dead; u++) if (G.left[u] < 0 && !pocket.has(G.at[u])) dead = G.linked(G.at[u], pocket);
    must(dead === traps.some(g => G.linked(g[0], new Set())), "dead end", id); if (!traps.length) add("free from everywhere"); if (dead) continue; add("no dead end"); if (far >= 6) add("no dead end, far"); if (one[0]) add("no dead end, one in corner 0"); if (one.some(o => o)) add("no dead end, one in a corner");
  }
  for (const k in time) time[k] = Math.round(time[k]); console.log(JSON.stringify({spec, side: W, total, from: +from, to: Math.min(+to, total), checks: done, wrong: bad, c, time}));
}

const say = {reset: 0, corner: 0, longer: 0, two: 0, pair: 0, none: 0, lost: 0, safe: 0}; let slack = 99, deepest = 0;
for (let k = 0; k < boxes; k++) {
  const w = 3 + die(4), h = 3 + die(4), slot = h - 1, x = fill(h, w, 1 + die(3)), y = fill(w, h, 1 + die(3)), Q = quick(w, h, slot, 15).load(x, y), A = slow(w, h, slot, x, y, false), {all, num, next} = A, box = {w, h, x, y};
  if (!all.length) { say.none++; must(Q.reset().why === "no laying", "no laying", box); continue; }
  // One tilt at a time, then the layings at rest in each corner.
  all.forEach((v, i) => { for (let t = 0; t < 4; t++) must(num.get(Q.run(v, SIDES[t])) === next[i][t], "tilt", [box, v, t]); });
  const rests = CORNER.map(([a, b]) => all.filter((v, i) => next[i][a] === i && next[i][b] === i));
  rests.forEach((r, c) => { must(String(Q.rest(c).sort((a, b) => a - b)) === String(r), "rest", [box, c]); must(Q.rest(c, 1).length === 1, "limit", box); });
  // The rounds are enough from every laying, for either of the two sides first.
  const most = Q.rounds(); CORNER.forEach(([a, b], c) => { for (const [s, t] of [[a, b], [b, a]]) { let now = new Set(all.keys()), n = 0; while ([...now].some(i => next[i][a] !== i || next[i][b] !== i)) { now = new Set([...now].map(i => next[next[i][s]][t])); n++; } must(n <= most, "rounds", [box, c, n, most]); slack = Math.min(slack, most - n); deepest = Math.max(deepest, n); } });
  // The reset: the word works from every laying, or no word does.
  const r = Q.reset(), small = all.length <= 700; if (small) must(!!r.word === merges(A), "reset", [box, r.why]);
  if (r.word) { const end = new Set(all.map(v => Q.run(v, r.word))); must(end.size === 1, "word", [box, r.word]); say.reset++; r.corner === undefined ? say.longer++ : say.corner++; } else r.why === "a pair" ? say.pair++ : say.two++;
  // The coin: resting layings with it inside, and starts that can never be lost.
  if (all.length > 400) continue;
  const C = slow(w, h, slot, x, y, true), ok = frees(C);
  CORNER.forEach(([a, b], c) => must(String(Q.rest(c, Infinity, true).sort((a, b) => a - b)) === String(C.all.filter((v, i) => i < C.out && C.next[i][a] === i && C.next[i][b] === i)), "rest with coin", [box, c]));
  for (let n = 0; n < 12; n++) { const i = die(C.all.length); if (C.all[i] >= C.N * C.size) continue; const seen = new Set([i]); for (const u of seen) C.next[u].forEach(v => seen.add(v)); const safe = [...seen].every(u => ok[u]), s = Q.sinks([C.all[i]], 1, true); must((s.length === 0) === safe, "lost", [box, C.all[i]]); safe ? say.safe++ : say.lost++; if (s.length) must(s[0].every(v => !ok[C.num.get(v)]), "trap", box); }
}
if (whole) census(...process.argv.slice(3)); else console.log(done, "checks,", bad, "wrong;", JSON.stringify(say), "most rounds needed", deepest, "least to spare", slack);
if (bad) process.exit(1);
