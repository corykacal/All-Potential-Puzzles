// Checks quick_reset.js against a slow reference: every laying listed, every tilt taken from rules.js, every pair of layings followed.
// Use: node test_quick_reset.js [boxes, 400 unless given]
"use strict";
const R = require("./rules.js"), {quick, SIDES, CORNER} = require("./quick_reset.js"), boxes = +process.argv[2] || 400, die = R.random(7);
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
console.log(done, "checks,", bad, "wrong;", JSON.stringify(say), "most rounds needed", deepest, "least to spare", slack);
if (bad) process.exit(1);
