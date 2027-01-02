// Use: node search.js cw 4322/4322 7 55000 (direction, bars across/upright, side of the floor, milliseconds).
// For one kit and one direction: layouts whose bars always come home and that never run dead, and how good a start each short ending gives.
"use strict";
const fs = require("fs"), {L, engine, effort, share, rack, packs, rests, order} = require("./engine.js");
const [way, spec, W0, ms0, keep, loose] = process.argv.slice(2), W = +W0, E = engine(W, W, W - 1), G = engine(W, W, W - 1, 18), B = rack(E), [a, b] = spec.split("/"), X = packs(W, W, [...a].map(Number)), Y = packs(W, W, [...b].map(Number)), total = X.length * Y.length, turn = order[way], pick = L.random(11), die = L.random(8), ms = +ms0, t0 = Date.now(), second = turn[1];
const load = (x, y) => { let i = 0, j = 0, s = 1; x.forEach((l, r) => l.forEach(n => { E.row[i] = r; E.xn[i] = n; E.xf[i] = (1 << n) - 1; s *= E.rx[i] = W - n + 1; i++; })); y.forEach((l, c) => l.forEach(n => { E.col[j] = c; E.yn[j] = n; E.yf[j] = (1 << n) - 1; s *= E.ry[j] = W - n + 1; j++; })); E.nx = i; E.ny = j; E.total = s * (W * W + 1); };
const words = ["L"]; for (let i = 0; i < words.length; i++) { const w = words[i]; if (w.length < 6) for (const c of "LR".includes(w[w.length - 1]) ? "BF" : "LR") words.push(w + c); }
const c = {seen: 0, laid: 0, home: 0, flow: 0, every: 0, free: 0}, list = [], tally = {}, had = new Set();
while (Date.now() - t0 < ms) {
  const id = pick(X.length) * Y.length + pick(Y.length); c.seen++; if (had.has(id)) continue; load(X[id / Y.length | 0], Y[id % Y.length]); if (!E.one()) continue; c.laid++;
  B.load(); for (let i = 0; i < 8; i++) B.tip(turn[i & 3], 99); const H = B.get(); for (let i = 0; i < 4; i++) B.tip(turn[i], 99); if (B.get() !== H) continue;
  let same = true; for (let i = 0; i < 40 && same; i++) { B.set(H); for (let j = 0; j < 9; j++) B.tip(pick(4), 1 + pick(W)); for (let j = 0; j < 8; j++) B.tip(turn[j & 3], 99); same = B.get() === H; } if (!same) continue; c.same = (c.same || 0) + 1; B.set(H);
  E.cup(); const home = E.get(); E.tip(0, 99); if (E.out()) continue; E.tip(second, 99); if (E.out()) continue; c.home++; const v = E.get(), d = E.board();
  const n = E.clean([v], 20000, 0); if (!n || E.stuck) continue; c.flow++; let far = 0; for (let i = 0; i < n; i++) far = Math.max(far, E.left[i]); if (far < 6) continue;
  let now = new Set(rests(E, second, false)); for (let i = 2; i < 8; i++) { const next = new Set(); for (const u of now) { B.set(u); B.tip(turn[i & 3], 99); next.add(B.get()); } now = next; } if (now.size > 1) continue; if ([...now][0] !== H) throw Error("home"); c.every++;
  if (!loose) { G.load(d); if (!G.clean(rests(E, second, true), 1.5e5)) { c.big = (c.big || 0) + 1; continue; } const pocket = new Set(); let dead = false; for (let u = 0; u < G.size && G.stuck && !dead; u++) if (G.left[u] < 0 && !pocket.has(G.at[u])) dead = G.linked(G.at[u], pocket); if (dead) continue; } c.free++; had.add(id);
  const note = new Map(), marks = {}; for (const w of words) { E.set(home); for (const ch of w) E.tip("LRBF".indexOf(ch), 99); if (E.out()) continue; const u = E.get(); let r = note.get(u);
    if (r === undefined) { r = null; E.clean([u], 20000, 0); const par = E.left[0]; if (par >= 6 && share(E, u, 0, 300, 150, die, 18) <= .05) { E.clean([u], 20000, 0); const e = effort(E); if (e && e[1] >= 20) { let top = 0; for (let m = 0; m < 16 && top <= .06; m++) top = Math.max(top, share(E, u, m, 400, 150, die)); if (top <= .05) r = {u, par, e, top}; } } note.set(u, r); }
    if (r) marks[w] = r; }
  for (const w in marks) { const e = marks[w].e[1], t = tally[w] ||= [0, 0, 0, 0]; t[e < 60 ? 0 : e < 150 ? 1 : e < 500 ? 2 : 3]++; } if (Object.keys(marks).length) list.push({id, marks});
}
if (keep && keep !== "-") fs.writeFileSync(keep, JSON.stringify(list));
console.log(way, spec, "W", W, "of", total, JSON.stringify(c), "| layouts with a good start within 6 tips", list.length, "| LBRF", (tally.LBRF || []).join("/"), "LBRFLB", (tally.LBRFLB || []).join("/"), "|", Object.entries(tally).sort((a, b) => b[1].reduce((x, y) => x + y) - a[1].reduce((x, y) => x + y) || a[0].length - b[0].length).slice(0, 9).map(x => x[0] + " " + x[1].join("/")).join(", "));
