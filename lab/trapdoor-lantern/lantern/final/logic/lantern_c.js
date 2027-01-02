/* Lantern C "Gemfall": a marble rides in the pocket of a wheel and drops when the next pocket is under it.
   4 wheels x 3 bars, 6 stations, 3 heights, fixed for every level. Seed + level -> layout, proof numbers, path.
   node lantern_c.js --bench | --emit seed level                                                        */
"use strict";
const C = require("./core.js");
const K = 4, J = 3, N = 6, M = 3, SITES = [0, 2, 4], NB = 27, NW = 1296, mod = C.mod;
const P3 = [1, 3, 9], P6 = [1, 6, 36, 216];
const BD = Array.from({ length: NB }, (_, c) => P3.map(p => Math.floor(c / p) % 3));
const WD = Array.from({ length: NW }, (_, c) => P6.map(p => Math.floor(c / p) % 6));
const ALL = (1 << NB) - 1, pop = x => { let c = 0; while (x) { x &= x - 1; c++; } return c; };
const LEVELS = [{ name: "Easy", hands: [6, 8], guard: 4 }, { name: "Medium", hands: [11, 14], guard: 7 }, { name: "Hard", hands: [18, 22], guard: 11 }, { name: "Expert", hands: [27, 99], guard: 16 }];

// legal[wc] = 27-bit set of bar settings allowed beside wheel setting wc
function legality(L) {
  const A = L.solid.map((g, i) => Array.from({ length: N }, (_, w) => { let s = 0; for (let c = 0; c < NB; c++) { let ok = 1; for (let j = 0; j < J; j++) if ((g >> mod(SITES[j] - w, N)) & 1 && (L.teeth[i][j] >> BD[c][j]) & 1) ok = 0; if (ok) s |= 1 << c; } return s; }));
  const legal = new Int32Array(NW); for (let c = 0; c < NW; c++) legal[c] = A[0][WD[c][0]] & A[1][WD[c][1]] & A[2][WD[c][2]] & A[3][WD[c][3]]; return legal;
}
function falls(L) { // next[f*NW+wc] = floor the gem settles on
  const nx = new Int8Array(K * NW); for (let wc = 0; wc < NW; wc++) { const a = L.pocket.map((g, i) => mod(g + WD[wc][i], N)); a.push(L.exit);
    for (let f = K - 1; f >= 0; f--) nx[f * NW + wc] = a[f] !== a[f + 1] ? f : f === K - 1 ? K : nx[(f + 1) * NW + wc]; } return nx; }
// Complete BFS. starts: list of [wc, bc]. hand: one part any distance in one direction counts one.
function bfs(L, { hand = false, starts = [[0, 0]] } = {}) {
  const legal = legality(L), nx = falls(L), D = new Int16Array(K * NW * NB).fill(-1), par = new Int32Array(D.length), q = [];
  for (const [w, b, fl = 0] of starts) { if (!((legal[w] >> b) & 1) || nx[w] !== fl) return { dist: -1 }; const s = (fl * NW + w) * NB + b; D[s] = 0; par[s] = -1; q.push(s); }
  let best = -1, goal = null;
  for (let h = 0; h < q.length; h++) { const s = q[h], f0 = Math.floor(s / (NW * NB)), r = s - f0 * NW * NB, b0 = r % NB, w0 = (r - b0) / NB;
    for (let p = 0; p < K + J; p++) for (let dir = -1; dir <= 1; dir += 2) { let w = w0, b = b0, f = f0;
      for (let k = 0, lim = hand ? (p < K ? 30 : 2) : 1; k < lim; k++) {
        if (p < K) { const d = WD[w][p]; w += (mod(d + dir, N) - d) * P6[p]; } else { const d = BD[b][p - K] + dir; if (d < 0 || d >= M) break; b += dir * P3[p - K]; }
        if (!((legal[w] >> b) & 1)) break; f = nx[f * NW + w];
        if (f === K) { best = D[s] + 1; goal = [s, w * NB + b, p, dir, k + 1]; break; }
        const t = (f * NW + w) * NB + b; if (D[t] < 0) { D[t] = D[s] + 1; par[t] = s; q.push(t); } }
      if (best >= 0) { const st = t => { const f = Math.floor(t / (NW * NB)), r = t % (NW * NB); return [...WD[Math.floor(r / NB)], ...BD[r % NB], f]; };
        const path = []; path.push([...st(goal[1]).slice(0, 7), K]); for (let t = goal[0]; t >= 0; t = par[t]) path.push(st(t)); return { dist: best, path: path.reverse(), seen: q.length, legal }; } } }
  return { dist: -1, seen: q.length, legal };
}
const ri = (r, n) => Math.floor(r() * n), clone = L => ({ solid: [...L.solid], teeth: L.teeth.map(t => [...t]), pocket: [...L.pocket], exit: L.exit });
const TOOTH = [0, 1, 2, 4, 3, 5, 6]; // never a tooth at all three heights: every bar can always clear every rim somewhere
const rim = r => { let g; do g = 1 + ri(r, 62); while (pop(g) < 2); return g; };
function random(r) { return { solid: Array.from({ length: K }, () => rim(r)), teeth: Array.from({ length: K }, () => [0, 0, 0].map(() => TOOTH[ri(r, 7)])), pocket: Array.from({ length: K }, () => ri(r, N)), exit: ri(r, N) }; }
function mutate(r, A) { const L = clone(A); for (let c = 1 + ri(r, 2); c--;) { const i = ri(r, K), x = r(); if (x < .35) { const g = L.solid[i] ^ (1 << ri(r, N)); if (pop(g) >= 2 && pop(g) <= 5) L.solid[i] = g; } else if (x < .8) L.teeth[i][ri(r, J)] = TOOTH[ri(r, 7)]; else if (x < .94) L.pocket[i] = ri(r, N); else L.exit = ri(r, N); } return L; }
const without = (L, kind, i, j, b) => { const A = clone(L); if (kind === "bar") A.teeth.forEach(t => (t[i] = 0)); if (kind === "rim") A.solid[i] = 0; if (kind === "crossing") A.teeth[i][j] = 0; if (kind === "tooth") A.teeth[i][j] &= ~(1 << b); if (kind === "block") A.solid[i] &= ~(1 << j); return A; };
function singles(L) { const o = []; for (let i = 0; i < K; i++) { for (let j = 0; j < J; j++) for (let b = 0; b < M; b++) if ((L.teeth[i][j] >> b) & 1) o.push(["tooth", i, j, b]); for (let s = 0; s < N; s++) if ((L.solid[i] >> s) & 1) o.push(["block", i, s]); } return o; }
// Deleting a feature only enlarges the legal set, so neither distance can grow. Delete all that change nothing.
function prune(L) { const c = bfs(L).dist, h = bfs(L, { hand: true }).dist; for (let again = true; again;) { again = false; for (const x of singles(L)) { const A = without(L, ...x); if (bfs(A).dist === c && bfs(A, { hand: true }).dist === h) { L = A; again = true; break; } } } return L; }
// The lantern turned end for end: same walls, gem loaded through the exit, leaving by the old top hole.
const flip = L => ({ solid: [...L.solid].reverse(), teeth: [...L.teeth].reverse(), pocket: [...L.pocket].reverse(), exit: L.pocket[0], origin: L });
// Everything (wheels, bars) reachable from the start line, and the subset where a gem can be loaded.
function loads(L) { const O = L.origin || L, legal = legality(O), seen = new Uint8Array(NW * NB), q = [0]; seen[0] = 1;
  for (let h = 0; h < q.length; h++) { const b = q[h] % NB, w = (q[h] - b) / NB; for (let p = 0; p < 7; p++) for (let d = -1; d < 2; d += 2) { let W = w, B = b; if (p < K) { const x = WD[w][p]; W += (mod(x + d, N) - x) * P6[p]; } else { const x = BD[b][p - K] + d; if (x < 0 || x > 2) continue; B += d * P3[p - K]; } const t = W * NB + B; if (seen[t] || !((legal[W] >> B) & 1)) continue; seen[t] = 1; q.push(t); } }
  const rev = w => WD[w].reduce((a, x, i) => a + x * P6[K - 1 - i], 0), all = q.map(s => { const b = s % NB, w = (s - b) / NB; return [L.origin ? rev(w) : w, b]; });
  const top = L.origin ? O.exit : O.pocket[0], nx = falls(L), list = all.filter(([w]) => mod(L.pocket[0] + WD[w][0], N) === top);
  return { component: q.length, legalTotal: [...legal].reduce((a, x) => a + pop(x), 0), list, instant: list.filter(([w]) => nx[w] === K).length, open: list.map(([w, b]) => [w, b, nx[w]]) }; }
// Fewest hand moves from ANY loading position (gem may already fall some floors on loading).
function guard(L) { const l = loads(L); if (l.instant) return 0; return bfs(L, { hand: true, starts: l.open }).dist; }
// Climb: first reach the hand-move band, then make more parts necessary and give every floor its own moment.
const floors = P => new Set(P.slice(1).map((s, k) => s[7] > P[k][7] ? s[7] : 0).filter(Boolean)).size;
function score(L, { hands: [lo, hi], guard: g0 }) { const h = bfs(L, { hand: true }); if (h.dist < 0) return -1; if (h.dist > hi) return Math.max(0, hi - (h.dist - hi)); if (h.dist < lo) return h.dist;
  const c = bfs(L).dist; let need = 0; for (let j = 0; j < J; j++) if (bfs(without(L, "bar", j)).dist < c) need++; for (let i = 0; i < K; i++) if (bfs(without(L, "rim", i)).dist < c) need++;
  const v = lo + need + floors(h.path); if (need + floors(h.path) < J + K + K) return v;
  return v + Math.min(g0, guard(L)) + Math.min(g0, guard(flip(L))); }
function accept(L, lev) { const c = bfs(L).dist, h = bfs(L, { hand: true }); if (h.dist < lev.hands[0] || h.dist > lev.hands[1]) return false;
  for (let i = 0; i < K; i++) if (pop(L.solid[i]) < 1 || pop(L.solid[i]) > 5 || L.teeth[i].every(t => !t)) return false;
  for (let j = 0; j < J; j++) if (L.teeth.filter(t => t[j]).length < 2) return false;
  if (floors(h.path) < K || guard(L) < lev.guard || guard(flip(L)) < lev.guard) return false; // the gem visits every floor
  for (let j = 0; j < J; j++) if (bfs(without(L, "bar", j)).dist >= c) return false;
  for (let i = 0; i < K; i++) if (bfs(without(L, "rim", i)).dist >= c) return false; return true; }
function generate(seed, level) { const lev = LEVELS[level], r = C.rng(Math.imul(seed, 2654435761) ^ (level * 7907)), [lo, hi] = lev.hands; let tries = 0;
  const full = lo + J + K + K + 2 * lev.guard;
  for (let restart = 0; restart < 400; restart++) { let A = random(r), a = -1;
    for (let it = 0, stale = 0; it < 1500 && stale < 300; it++, stale++) { tries++; const B = a < 0 ? random(r) : mutate(r, A), b = score(B, lev);
      if (b < a) continue; if (b > a) stale = 0; A = B; a = b;
      if (a >= full) { const Q = prune(A); if (accept(Q, lev)) return finish(Q, seed, level, tries); } } }
  throw new Error("no board for seed " + seed); }
function finish(L, seed, level, tries) { const c = bfs(L), h = bfs(L, { hand: true }); return { name: "Lantern C", seed, level, levelName: LEVELS[level].name, n: N, m: M, sites: SITES, ...L, top: L.pocket[0], start: { w: [0, 0, 0, 0], b: [0, 0, 0] }, clicks: c.dist, hands: h.dist, tries, clickPath: c.path, handPath: h.path }; }
function report(L) { const l = loads(L), each = A => loads(A).open.map(s => bfs(A, { hand: true, starts: [s] }).dist).sort((a, b) => a - b), ds = each(L), rs = each(flip(L));
  // choice: at each click of the shortest route, how many different parts could move
  const legal = l && legality(L), choice = L.clickPath.slice(0, -1).map(s => { let n = 0; for (let p = 0; p < 7; p++) { let ok = 0; for (let d = -1; d < 2; d += 2) { const q = s.slice(0, 7); q[p] = p < K ? mod(q[p] + d, N) : q[p] + d; if (p >= K && (q[p] < 0 || q[p] > 2)) continue; if ((legal[q[0] + 6 * q[1] + 36 * q[2] + 216 * q[3]] >> (q[4] + 3 * q[5] + 9 * q[6])) & 1) ok = 1; } n += ok; } return n; });
  const rem = {}; for (let j = 0; j < J; j++) { const A = without(L, "bar", j); rem["bar" + j] = [bfs(A).dist, bfs(A, { hand: true }).dist]; } for (let i = 0; i < K; i++) { const A = without(L, "rim", i); rem["rim" + i] = [bfs(A).dist, bfs(A, { hand: true }).dist]; }
  const cross = L.teeth.map((t, i) => t.map((x, j) => x ? [bfs(without(L, "crossing", i, j)).dist, bfs(without(L, "crossing", i, j), { hand: true }).dist] : null));
  const idle = singles(L).filter(x => { const A = without(L, ...x); return bfs(A).dist === L.clicks && bfs(A, { hand: true }).dist === L.hands; }).length;
  const at = P => { const o = []; P.forEach((s, k) => { while (o.length < s[7]) o.push(k); }); return o; };
  return { component: l.component, legal: l.legalTotal, loadStates: l.list.length, straightThrough: l.instant, loadHands: [ds[0], ds[ds.length >> 1], ds.at(-1)], flippedLoadHands: [rs[0], rs[rs.length >> 1], rs.at(-1)], movablePartsMean: +(choice.reduce((a, x) => a + x, 0) / choice.length).toFixed(2), removal: rem, crossing: cross, features: singles(L).length, idleFeatures: idle, gemDropsAtHand: at(L.handPath), gemDropsAtClick: at(L.clickPath) }; }
module.exports = { generate, guard, flip, legality, bfs, report, loads, without, singles, LEVELS, K, J, N, M, SITES };
if (require.main === module) { const a = process.argv;
  if (a[2] === "--emit") { const L = generate(+a[3], +a[4]); console.log(JSON.stringify({ ...L, report: report(L) })); }
  else for (let lv = 0; lv < 4; lv++) for (let s = 1; s <= +(a[3] || 5); s++) { const t = Date.now(), L = generate(s, lv), ms = Date.now() - t, R = report(L); console.log(L.levelName.padEnd(7), "s" + s, L.clicks + "c", L.hands + "h", ms + "ms", "drops@hand", R.gemDropsAtHand.join(","), "load", R.loadHands.join("-"), "flipped", R.flippedLoadHands.join("-"), "choice", R.movablePartsMean, "comp", R.component, "bars", [0, 1, 2].map(j => R.removal["bar" + j].join("/")).join(" "), "rims", [0, 1, 2, 3].map(j => R.removal["rim" + j].join("/")).join(" "), "idle", R.idleFeatures + "/" + R.features); } }
