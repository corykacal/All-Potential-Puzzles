// Finds Landslide boxes. One set of bars, one direction of the reset, every way to fill the lanes, in a fixed mixed order so that a part is a fair sample.
// Use: node search.js 4322/4322 7 from to file   (bars across/upright, side of the floor, part of the list, JSON with the boxes that pass)
"use strict";
const fs = require("fs"), {L, engine, effort, share, rack, packs, rests, order} = require("./engine.js");
const [spec, W0, from0, to0, keep] = process.argv.slice(2), W = +W0, E = engine(W, W, W - 1), G = engine(W, W, W - 1, 18), B = rack(E), [a, b] = spec.split("/"), X = packs(W, W, [...a].map(Number)), Y = packs(W, W, [...b].map(Number)), total = X.length * Y.length, turn = order.cw, second = turn[1];
const load = (x, y) => { let i = 0, j = 0, s = 1; x.forEach((l, r) => l.forEach(n => { E.row[i] = r; E.xn[i] = n; E.xf[i] = (1 << n) - 1; s *= E.rx[i] = W - n + 1; i++; })); y.forEach((l, c) => l.forEach(n => { E.col[j] = c; E.yn[j] = n; E.yf[j] = (1 << n) - 1; s *= E.ry[j] = W - n + 1; j++; })); E.nx = i; E.ny = j; E.total = s * (W * W + 1); };
const words = ["L"]; for (let i = 0; i < words.length; i++) { const w = words[i]; if (w.length < 6) for (const c of "LR".includes(w[w.length - 1]) ? "BF" : "LR") words.push(w + c); }
let step = 1000003; while (total % step === 0) step += 2;                        // a prime that does not divide the total visits every layout once
const c = {seen: 0, laid: 0, same: 0, inside: 0, flow: 0, every: 0, big: 0, free: 0}, list = [], t0 = Date.now(), to = Math.min(+to0, total);
for (let k = +from0; k < to; k++) {
  const id = k * step % total, pick = L.random(id + 1); c.seen++; load(X[id / Y.length | 0], Y[id % Y.length]); if (!E.one()) continue; c.laid++;
  // Two rounds must lead to a place that a third round leaves alone, and a few loose shakes must not change it.
  B.load(); for (let i = 0; i < 8; i++) B.tip(turn[i & 3], 99); const H = B.get(); for (let i = 0; i < 4; i++) B.tip(turn[i], 99); if (B.get() !== H) continue;
  let same = true; for (let i = 0; i < 40 && same; i++) { B.set(H); for (let j = 0; j < 9; j++) B.tip(pick(4), 1 + pick(W)); for (let j = 0; j < 8; j++) B.tip(turn[j & 3], 99); same = B.get() === H; } if (!same) continue; c.same++; B.set(H);
  E.cup(); const home = E.get(); E.tip(0, 99); if (E.out()) continue; E.tip(second, 99); if (E.out()) continue; c.inside++;
  const v = E.get(), d = E.board(), n = E.clean([v], 20000, 0); if (!n || E.stuck) continue; c.flow++;
  // The complete checks: bars come home from every laying, and side tips free the coin from every position that any handling reaches.
  let now = new Set(rests(E, second, false)); for (let i = 2; i < 8; i++) { const next = new Set(); for (const u of now) { B.set(u); B.tip(turn[i & 3], 99); next.add(B.get()); } now = next; } if (now.size > 1) continue; if ([...now][0] !== H) throw Error("home"); c.every++;
  G.load(d); if (!G.clean(rests(E, second, true), 1.5e5)) { c.big++; continue; } const pocket = new Set(); let dead = false; for (let u = 0; u < G.size && G.stuck && !dead; u++) if (G.left[u] < 0 && !pocket.has(G.at[u])) dead = G.linked(G.at[u], pocket); if (dead) continue; c.free++;
  // Which endings give a start for one of the levels?
  const note = new Map(), marks = {}, die = L.random(id + 2), worst = (u, strokes, most) => { let top = 0; for (let m = 0; m < 16 && top <= most; m++) top = Math.max(top, share(E, u, m, 400, strokes, die)); return top; };
  for (const w of words) { E.set(home); for (const ch of w) E.tip("LRBF".indexOf(ch), 99); if (E.out()) continue; const u = E.get(); let r = note.get(u);
    if (r === undefined) { r = null; E.clean([u], 20000, 0); const par = E.left[0], easy = par < 6; if (par > 2 && share(E, u, 0, 300, easy ? 20 : 150, die) <= (easy ? .25 : .05)) { const e = effort(E); if (e && (easy ? e[1] <= 12 && e[2] <= 40 : e[1] >= 20 && e[1] < 600)) { const top = worst(u, easy ? 20 : 150, easy ? .25 : .05); if (top <= (easy ? .25 : .05)) r = [par, e[0], e[1], e[2], e[3], top, E.size]; } } note.set(u, r); }
    if (r) marks[w] = r; }
  if (Object.keys(marks).length) list.push({id, marks});
}
fs.writeFileSync(keep, JSON.stringify({spec, W, total, from: +from0, to, c, list}));
console.log(spec, W, "of", total, "from", from0, "to", to, JSON.stringify(c), "boxes", list.length, ((Date.now() - t0) / 1000).toFixed(0) + " s");
