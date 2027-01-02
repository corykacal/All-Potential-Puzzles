/* Lantern C "Gemfall": a marble rides in the pocket of a wheel and drops when the next wheel's pocket comes under it.
   4 wheels x 3 bars, 6 stations, 3 heights, the same for every level. Seed + level -> layout, proof numbers, shortest solution.
     node lantern_c.js --bench [seeds] | --emit seed level          in a page: Gemfall.generate(seed, level)

   RULES    solid[i] bit q: rim i is solid at site q. teeth[i][j] bit h: bar j has a tooth inside rim i while it stands at height h.
            Turning wheel i by w brings rim site p-w under place p; bar j stands at place 2j. A tooth may not meet a solid site.
            The marble on floor f drops when pocket[f]+w[f] = pocket[f+1]+w[f+1] (mod 6), from floor 3 when pocket[3]+w[3] = exit.
            One hand move = one part, one direction, any distance. The marble drops in passing and the same move may go on.
   PACING   Counted over ALL shortest solutions: no floor takes more than 40% of the hand moves or fewer than lev.floor, and two
            drops are never closer than lev.apart moves, wherever the marble lands. Every tooth and every rim block that is left
            matters: take any single one away and the lantern opens in fewer hand moves.
   ARGUED ON PAPER (the searches below and check.py confirm the first one board by board)
    1. Nobody gets stuck. The walls ignore the marble and every slide can be slid back, so play stays inside one connected set of
       settings that is the same on every floor. If the exit could be reached at all, that set holds every alignment, so from any
       setting on any floor the marble can still be brought down. A dropped marble never climbs, and never needs to.
    2. Holding the marble up by tilting does not help: play from a lower floor needs a subset of the alignments still ahead.
    3. Parts between stations do not help. A tooth and a block touch within a = 3/4 station on both axes, so all parts can be rounded
       to stations about one common pivot anywhere in the open interval (1-a, a). A drop needs two pockets within d of each other and
       spoils at most d of the pivots. Three wheel-to-wheel drops leave a good pivot while 3d < 2a-1, that is d < 10 degrees;
       the printed pocket allows about 3.                                                                                          */
(function () {
"use strict";
const K = 4, J = 3, N = 6, M = 3, SITES = [0, 2, 4], NB = 27, NW = 1296, S = NW * NB, CAP = 2400;
// floor: fewest moves a floor may take. apart: two drops are at least this many moves from each other (1 = never in the same setting).
// use: fewest moves per part. rooms: most settings that may be connected. The rest limits dull play on the printed solution:
// shares of retraced, shuttling and one-click moves, times the same part moves twice running, longest stretch without a choice, mean choice.
const LEVELS = [
  { name: "Easy", hands: [8, 12], floor: 2, apart: 1, use: 0, rooms: 250, retraced: .2, shuttle: .5, clicks1: .9, again: 2, forced: 3, choice: 1.5 },
  { name: "Medium", hands: [13, 16], floor: 2, apart: 2, use: 1, rooms: 300, retraced: .1, shuttle: .4, clicks1: .6, again: 1, forced: 2, choice: 2 },
  { name: "Hard", hands: [19, 22], floor: 3, apart: 3, use: 1, rooms: 300, retraced: .1, shuttle: .4, clicks1: .6, again: 1, forced: 2, choice: 2 },
  { name: "Expert", hands: [25, 30], floor: 3, apart: 3, use: 2, rooms: 300, retraced: .1, shuttle: .4, clicks1: .6, again: 1, forced: 2, choice: 2 }];
const BUDGET = [10000, 10000, 10000, 10000]; // boards looked at per seed; a count, never a clock
const CHANGED = 6; // teeth or blocks by which a varied board should differ from its core
// Solved boards from a long search, 24 octal digits each: 4 rims (2 digits), 12 tooth sets, 4 pocket steps. A seed takes one
// of them, walks away from it through other boards that meet the same targets, and turns or mirrors the lantern; if the walk finds
// nothing in the budget it uses the core itself. Every two cores differ in at least 8 teeth or blocks, whatever the start pose, mirror or bar order, and in the shape of the solution.
const CORES = [
  ["141570401006213164014012", "620614062125412015214534", "551114442032351461011225", "716203224203424113402305", "141651401031652160131135", 
   "664470101446432344033354", "632207024521342231611244", "144643405023426351023352", "035403202151226151023542", "422222510013360404413031", 
   "111413040141622351412020", "623051300141642131045530", "334641504143424350035354", "601151300120152131644131", "510616102551021231141331"],
  ["362241065663024112014444", "630444062321414411442120", "711316120524343411253312", "364431105262012502511440", "744211033664014100111041", 
   "171112442234553121041131", "744422413264410320151512", "177050024632163051153553", "634443062543014231032334", "634154122164211411011334", 
   "475022606651031021102241", "472216404255523640132230", "710345240562310215601313", "742354411064342412132110", "742241143025546234011151", 
   "631264066300541401633011", "471116606054215033564340", "474442504263410310114354", "634144402544231201035545", "744441115603632304542435", 
   "471150704630543205141510", "747044161446321031415311", "715011604643102331441311", "634212224320410633545535", "714442426343454031402212", 
   "364231415602312102502240", "631444026161450611332240", "411444036531201456363411", "636143160122362655412453", "662211303442304533242534"],
  ["176022302430320345542530", "331132062304231443412420", "634412126303435441441214", "631616446542033205251104", "664422412624213164414220", 
   "141130324416333221441421", "740650435242431312123250", "631616224343211434561130", "177060114233225540543031", "364411413263414120411154", 
   "474344300212302615563220", "740322613604114504322243", "471441224623214361541354", "331144414142233652133203", "634414224143652234121443", 
   "414470702215611562164032", "604403223666634111141531", "411232064530313243621120", "362211303245122614501544", "741170442446145301232425", 
   "543030034431342344132233", "031134166364333445411221", "175023602432614341165440", "132260144413123261414441", "634307700342436611521423", 
   "741103121446232355161410", "441170221226533245241125", "464470222436451321322211", "301103145526212333641220", "471170444422313165465411", 
   "475044034631341212561454", "666261113204504524512420"],
  ["170643226221242531045412", "474334222214323463441220", "366007115405342232433204", "641114445226130613641514", "174134222016133245661320", 
   "741461113425232142144202", "173060224235343423041110", "634411066221422151052434", "602230143544344123633450", "171614224054233443323030", 
   "740360413244111326432010", "662222033603444124331311", "634434606303415422341213", "177060446033424341253045", "111141222636654551324224", 
   "324146345126114013663422", "472211410231564052562412", "361107301246152634141434", "414434414563463624313222", "171622434233045142631520", 
   "474470300232632305542204", "746106033604523244332250", "474422414223612162161502", "711134072322415242412353", "174470112233640544121230", 
   "034414226533631244142440", "310306442126533225641150", "170606226013446235361020", "744134033204323444533330"]];

// ---------- tables. wheel setting c = w0+6w1+36w2+216w3, bar setting b = b0+3b1+9b2, state = 27c+b
const P6 = [1, 6, 36, 216], P3 = [1, 3, 9], MUL = P6.map(x => 27 * x), mod = (a, n) => ((a % n) + n) % n;
const pop = x => { let c = 0; while (x) { x &= x - 1; c++; } return c; };
const DIG = new Uint8Array(NW * K), HOT = new Int32Array(NW), OFF = new Uint8Array(NW * K), BD = new Uint8Array(NB * J);
for (let c = 0; c < NW; c++) { for (let i = 0; i < K; i++) { DIG[c * K + i] = Math.floor(c / P6[i]) % N; HOT[c] |= 1 << (N * i + DIG[c * K + i]); }
  for (let f = 0; f < K; f++) OFF[c * K + f] = f < 3 ? (DIG[c * K + f] - DIG[c * K + f + 1] + N) % N : DIG[c * K + 3]; } // OFF = step that decides a drop
for (let c = 0; c < NB; c++) for (let j = 0; j < J; j++) BD[c * J + j] = Math.floor(c / P3[j]) % M;
// For a set m of allowed wheel positions: clicks free upward / downward from w, and the list of other positions one turn can reach.
const UP = new Uint8Array(384), DN = new Uint8Array(384), ARCN = new Uint8Array(384), ARCP = new Int8Array(384 * 5);
for (let m = 0; m < 64; m++) for (let w = 0; w < N; w++) { const x = m * N + w, seen = [w]; let k = 0; while (k < 5 && (m >> ((w + k + 1) % N)) & 1) k++; UP[x] = k;
  k = 0; while (k < 5 && (m >> ((w - k + 11) % N)) & 1) k++; DN[x] = k;
  for (const [n, d] of [[UP[x], 1], [DN[x], 5]]) for (let q = 1; q <= n; q++) { const v = (w + q * d) % N; if (!seen.includes(v)) { ARCP[x * 5 + seen.length - 1] = v - w; seen.push(v); } } ARCN[x] = seen.length - 1; }
const BADW = new Uint8Array(64 * J); // wheel positions that put a solid site beside bar j
for (let g = 0; g < 64; g++) for (let j = 0; j < J; j++) for (let w = 0; w < N; w++) if ((g >> mod(SITES[j] - w, N)) & 1) BADW[g * J + j] |= 1 << w;
function rng(seed) { let s = seed >>> 0; return () => { s = s + 0x6D2B79F5 | 0; let t = Math.imul(s ^ s >>> 15, 1 | s); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }

// ---------- plain solver: complete breadth-first search, used for every number that is reported
function legality(L) { // legal[c] = 27-bit set of bar settings allowed beside wheel setting c
  const legal = new Int32Array(NW).fill((1 << NB) - 1); for (let i = 0; i < K; i++) for (let w = 0; w < N; w++) { let ok = 0;
    for (let b = 0; b < NB; b++) { let bad = 0; for (let j = 0; j < J; j++) if ((L.solid[i] >> mod(SITES[j] - w, N)) & 1 && (L.teeth[i][j] >> BD[b * J + j]) & 1) bad = 1; if (!bad) ok |= 1 << b; }
    for (let c = 0; c < NW; c++) if (DIG[c * K + i] === w) legal[c] &= ok; } return legal; }
function falls(L) { // next[f*NW+c] = floor on which the marble comes to rest
  const nx = new Int8Array(K * NW); for (let c = 0; c < NW; c++) { const a = L.pocket.map((g, i) => mod(g + DIG[c * K + i], N)); a.push(L.exit);
    for (let f = K - 1; f >= 0; f--) nx[f * NW + c] = a[f] !== a[f + 1] ? f : f === K - 1 ? K : nx[(f + 1) * NW + c]; } return nx; }
// starts: list of [c, b, floor]. hand: one part any distance counts one; otherwise every station counts one. below: give up at this length.
function bfs(L, { hand = false, starts = [[0, 0, 0]], below = Infinity } = {}) {
  const legal = legality(L), nx = falls(L), D = new Int16Array(K * S).fill(-1), par = new Int32Array(K * S), q = [];
  for (const [w, b, fl = 0] of starts) { if (!((legal[w] >> b) & 1) || nx[w] !== fl) return { dist: -1, seen: 0, legal }; const s = fl * S + w * NB + b; D[s] = 0; par[s] = -1; q.push(s); }
  const show = (t, f) => { const r = t % S, b = r % NB, c = (r - b) / NB; return [...DIG.subarray(c * K, c * K + K), ...BD.subarray(b * J, b * J + J), f === undefined ? Math.floor(t / S) : f]; };
  for (let h = 0; h < q.length; h++) { const s = q[h], f0 = Math.floor(s / S), r = s - f0 * S, b0 = r % NB, w0 = (r - b0) / NB; if (D[s] + 1 >= below) break;
    for (let p = 0; p < K + J; p++) for (let dir = -1; dir <= 1; dir += 2) { let w = w0, b = b0, f = f0;
      for (let k = 0, lim = hand ? (p < K ? 11 : 2) : 1; k < lim; k++) {
        if (p < K) { const d = DIG[w * K + p]; w += (mod(d + dir, N) - d) * P6[p]; } else { const d = BD[b * J + p - K] + dir; if (d < 0 || d >= M) break; b += dir * P3[p - K]; }
        if (!((legal[w] >> b) & 1)) break; f = nx[f * NW + w];
        if (f === K) { const path = [show(w * NB + b, K)]; for (let t = s; t >= 0; t = par[t]) path.push(show(t)); return { dist: D[s] + 1, path: path.reverse(), seen: q.length, legal }; }
        const t = f * S + w * NB + b; if (D[t] < 0) { D[t] = D[s] + 1; par[t] = s; q.push(t); } } } }
  return { dist: -1, seen: q.length, legal }; }
const without = (L, kind, i, j, b) => { const A = { ...L, solid: [...L.solid], teeth: L.teeth.map(t => [...t]) }; if (kind === "bar") A.teeth.forEach(t => (t[i] = 0)); if (kind === "rim") A.solid[i] = 0;
  if (kind === "crossing") A.teeth[i][j] = 0; if (kind === "tooth") A.teeth[i][j] &= ~(1 << b); if (kind === "block") A.solid[i] &= ~(1 << j); return A; };
function singles(L) { const o = []; for (let i = 0; i < K; i++) { for (let j = 0; j < J; j++) for (let b = 0; b < M; b++) if ((L.teeth[i][j] >> b) & 1) o.push(["tooth", i, j, b]); for (let s = 0; s < N; s++) if ((L.solid[i] >> s) & 1) o.push(["block", i, s]); } return o; }

// ---------- fast engine for the search: the connected wheel and bar settings as a small graph, then values backward from the exit
const allowed = new Uint8Array(K * NB), wall = new Int32Array(NB), slot = new Uint16Array(S), node = new Int32Array(CAP), adjAt = new Int32Array(CAP + 1), adj = new Uint16Array(CAP * 26), offs = new Uint8Array(CAP * K);
let size = 0;
function walls(h) { for (let b = 0; b < NB; b++) { let all = 0; for (let i = 0; i < K; i++) { let bad = 0; for (let j = 0; j < J; j++) if ((h.teeth[i][j] >> BD[b * J + j]) & 1) bad |= BADW[h.solid[i] * J + j]; allowed[i * NB + b] = 63 & ~bad; all |= (63 & ~bad) << (N * i); } wall[b] = all; } return !(HOT[0] & ~wall[0]); }
function build(limit) { for (let k = 0; k < size; k++) slot[node[k]] = 0; size = 1; node[0] = 0; slot[0] = 1; let e = 0;
  const visit = t => { if (!slot[t]) { if (size === limit) return false; node[size] = t; slot[t] = ++size; } adj[e++] = slot[t] - 1; return true; };
  for (let q = 0; q < size; q++) { const s = node[q], b = s % NB, c = (s - b) / NB, h = HOT[c]; adjAt[q] = e;
    for (let i = 0; i < K; i++) { const x = allowed[i * NB + b] * N + DIG[c * K + i]; for (let k = 0; k < ARCN[x]; k++) if (!visit(s + ARCP[x * 5 + k] * MUL[i])) return 0; }
    for (let j = 0; j < J; j++) { const p = P3[j], at = BD[b * J + j]; for (let y = at + 1, d = p; y < M && !(h & ~wall[b + d]); y++, d += p) if (!visit(s + d)) return 0; for (let y = at - 1, d = p; y >= 0 && !(h & ~wall[b - d]); y--, d += p) if (!visit(s - d)) return 0; } }
  adjAt[size] = e; for (let q = 0; q < size; q++) { const c = (node[q] / NB) | 0; for (let f = 0; f < K; f++) offs[q * K + f] = OFF[c * K + f]; } return size; }
// left[f][k] = hand moves left with the marble on floor f in setting k; order[f] = settings by that value; first[f][o] = value on arriving at floor f through step o
const grid = (n, T, m) => Array.from({ length: n }, () => new T(m)), left = grid(K, Uint8Array, CAP), order = grid(K, Uint16Array, CAP), first = grid(K, Uint8Array, N);
const left3 = grid(N, Uint8Array, CAP), order3 = grid(N, Uint16Array, CAP), first3 = grid(N, Uint8Array, N);
function last(o) { const D = left3[o], L = order3[o], m = first3[o]; m.fill(255); D.fill(255, 0, size); let c = 0; for (let k = 0; k < size; k++) if (offs[k * K + 3] === o) { D[k] = 0; L[c++] = k; }
  for (let h = 0; h < c; h++) { const u = L[h], t = D[u] + 1; for (let e = adjAt[u]; e < adjAt[u + 1]; e++) if (D[adj[e]] === 255) { D[adj[e]] = t; L[c++] = adj[e]; } }
  for (let h = 0; h < c; h++) { const q = offs[L[h] * K + 2]; if (m[q] === 255) m[q] = D[L[h]]; } return c > 0; }
// Floor f from floor f+1 through step o. A turn that carries the marble through the drop and goes on costs nothing extra (second part of the loop).
function flow(f, o, src, Ls) { const D = left[f], L = order[f]; D.fill(255, 0, size); let c = 0, h = 0, p = 0, t; while (p < size && offs[Ls[p] * K + f] !== o) p++; if (p === size) return false; t = src[Ls[p]];
  const put = v => { if (D[v] === 255) { D[v] = t; L[c++] = v; } };
  for (; ; t++) { for (; p < size && src[Ls[p]] === t; p++) { const a = Ls[p]; if (offs[a * K + f] !== o) continue; put(a); const s = node[a], b = s % NB, wc = (s - b) / NB;
      for (let i = f; i <= f + 1; i++) { const w = DIG[wc * K + i], x = allowed[i * NB + b] * N + w, u = UP[x], v = DN[x]; if (!u || !v) continue; const at = k => slot[s + ((w + k + N) % N - w) * MUL[i]] - 1; let lo = 0, hi = 0;
        for (let k = 1; k <= v && !lo; k++) if (src[at(-k)] === t - 1) lo = 1; for (let k = 1; k <= u && !hi; k++) if (src[at(k)] === t - 1) hi = 1;
        if (lo) for (let k = 1; k <= u; k++) put(at(k)); if (hi) for (let k = 1; k <= v; k++) put(at(-k)); } }
    while (h < c && D[L[h]] < t) { const u = L[h++]; for (let e = adjAt[u]; e < adjAt[u + 1]; e++) put(adj[e]); }
    if (c === size) break; }
  if (f) { const m = first[f]; m.fill(255); for (let q = 0; q < size; q++) { const k = offs[L[q] * K + f - 1]; if (m[k] === 255) m[k] = D[L[q]]; } } return true; }
// near[f][o] = steps of drop f+1 that lie fewer than r hand moves from some place where drop f can happen through step o
const near = grid(3, Uint8Array, N), NA = grid(2, Int32Array, CAP);
function spacing(r) { let A = NA[0], C = NA[1]; for (let k = 0; k < size; k++) A[k] = 1 << offs[k * K + 1] | 64 << offs[k * K + 2] | 4096 << offs[k * K + 3];
  for (let d = 1; d < r; d++) { for (let k = 0; k < size; k++) { let m = A[k]; for (let e = adjAt[k]; e < adjAt[k + 1]; e++) m |= A[adj[e]]; C[k] = m; } [A, C] = [C, A]; }
  for (const x of near) x.fill(0); for (let k = 0; k < size; k++) for (let f = 0; f < 3; f++) near[f][offs[k * K + f]] |= (A[k] >> (N * f)) & 63; }
// All shortest solutions from setting k0: least and most hand moves per floor, how many there are, and the one with fewest clicks.
const F4 = K * CAP, cl = new Uint16Array(F4), pa = new Int32Array(F4), lo = new Uint8Array(F4), hi = new Uint8Array(F4), wy = new Float64Array(F4), seen = new Uint8Array(F4), qu = new Int32Array(F4);
function shortest(k0, step) { const total = left[0][k0], mn = [99, 99, 99, 99], mx = [0, 0, 0, 0]; let n = 0, clicks = 1e9, gu = -1, gs = 0, ways = 0; qu[n++] = k0; seen[k0] = 1; cl[k0] = 0; pa[k0] = -1; lo[k0] = hi[k0] = 0; wy[k0] = 1;
  const span = (f, a, b) => { if (a < mn[f]) mn[f] = a; if (b > mx[f]) mx[f] = b; };
  for (let h = 0; h < n; h++) { const u = qu[h], f = (u / CAP) | 0, k = u - f * CAP, R = left[f][k], now = total - R + 1, s = node[k], b = s % NB, c = (s - b) / NB;
    const put = (v, g, kk) => { const id = g * CAP + v; let a = lo[u], z = hi[u]; if (g !== f) { span(f, now - z, now - a); for (let y = f + 1; y < g; y++) mn[y] = 0; a = z = now; }
      if (!seen[id]) { seen[id] = 1; qu[n++] = id; cl[id] = cl[u] + kk; pa[id] = u; lo[id] = a; hi[id] = z; wy[id] = wy[u]; }
      else { wy[id] += wy[u]; if (cl[u] + kk < cl[id]) { cl[id] = cl[u] + kk; pa[id] = u; } if (a < lo[id]) lo[id] = a; if (z > hi[id]) hi[id] = z; } };
    for (let i = 0; i < K; i++) { const w = DIG[c * K + i], x = allowed[i * NB + b] * N + w, live = i === f || i === f + 1;
      for (let dir = 1; dir >= -1; dir -= 2) { const run = UP[x] === 5 ? (live ? 11 : 5) : dir > 0 ? UP[x] : DN[x]; let g = f;
        for (let q = 1; q <= run; q++) { const t = s + ((w + dir * q + 12) % N - w) * MUL[i], v = slot[t] - 1; if (live) while (g < K && offs[v * K + g] === step[g]) g++;
          if (g === K) { if (R === 1) { ways += wy[u]; span(f, now - hi[u], now - lo[u]); for (let y = f + 1; y < K; y++) mn[y] = 0; if (cl[u] + q < clicks) { clicks = cl[u] + q; gu = u; gs = t; } } break; }
          if (left[g][v] === R - 1 && (g > f || q < N)) put(v, g, q); } } }
    for (let j = 0; j < J; j++) { const p = P3[j], at = BD[b * J + j]; for (let y = at + 1, d = p; y < M && !(HOT[c] & ~wall[b + d]); y++, d += p) { const v = slot[s + d] - 1; if (left[f][v] === R - 1) put(v, f, y - at); } for (let y = at - 1, d = p; y >= 0 && !(HOT[c] & ~wall[b - d]); y--, d += p) { const v = slot[s - d] - 1; if (left[f][v] === R - 1) put(v, f, at - y); } } }
  const path = [[gs, K]]; for (let u = gu; u >= 0; u = pa[u]) path.push([node[u % CAP], (u / CAP) | 0]); for (let q = 0; q < n; q++) seen[qu[q]] = 0;
  return { hands: total, min: mn, max: mx, clicks, ways, path: path.reverse() }; }
// How a solution feels: moves that undo or repeat an earlier one, parts that shuttle, one-click moves, and stretches without a choice.
function feel(path) { const m = path.length - 1, share = [0, 0, 0, 0, 0, 0, 0], from = share.map(() => -1), edges = []; let one = 0, retraced = 0, shuttles = 0, again = 0, forced = 0, run = 0, choice = 0, prev = -1, pf = 0;
  for (let q = 0; q < m; q++) { const s = path[q][0], t = path[q + 1][0], f = path[q][1], b = s % NB, c = (s - b) / NB, b2 = t % NB, c2 = (t - b2) / NB; let p = prev, a = 0, z = 0;
    for (let i = 0; i < K; i++) if (DIG[c * K + i] !== DIG[c2 * K + i]) { p = i; a = DIG[c * K + i]; z = DIG[c2 * K + i]; } for (let j = 0; j < J; j++) if (BD[b * J + j] !== BD[b2 * J + j]) { p = K + j; a = BD[b * J + j]; z = BD[b2 * J + j]; }
    share[p]++; const d = Math.abs(a - z), e = s < t ? s * S + t : t * S + s; if (d === 1 || (p < K && d === 5)) one++; if (edges.includes(e)) retraced++; edges.push(e); if (from[p] === z) shuttles++; from[p] = a; if (p === prev) again++;
    let n = 0; for (let i = 0; i < K; i++) { const x = allowed[i * NB + b] * N + DIG[c * K + i]; if (!(i === prev && pf === f) && UP[x] + DN[x]) n++; }
    for (let j = 0; j < J; j++) { const y = BD[b * J + j]; if (!(K + j === prev && pf === f) && ((y < 2 && !(HOT[c] & ~wall[b + P3[j]])) || (y > 0 && !(HOT[c] & ~wall[b - P3[j]])))) n++; }
    choice += n; run = n < 2 ? run + 1 : 0; if (run > forced) forced = run; prev = p; pf = f; }
  return { share, oneClick: one, retraced, shuttles, samePartAgain: again, longestForced: forced, choice: choice / m }; }

// ---------- the search
const over = (x, m) => (x > m ? x - m : 0), copy = h => ({ solid: [...h.solid], teeth: h.teeth.map(t => [...t]) }), TOOTH = [0, 1, 2, 4, 3, 5, 6]; // never a tooth at all three heights
const fix = h => { for (let i = 0; i < K; i++) for (let j = 0; j < J; j++) if ((h.solid[i] >> SITES[j]) & 1) h.teeth[i][j] &= 6; return h; }; // bars start down beside open or toothless places
function cost(a, x, lev) { const H = a.hands; let c = 4 * over(lev.hands[0], H) + 4 * over(H, lev.hands[1]); for (let f = 0; f < K; f++) c += 2 * over(lev.floor, a.min[f]) + 1.5 * over(a.max[f], Math.floor(.4 * H));
  for (const n of x.share) c += over(lev.use, n); return c + 12 * over(x.retraced / H, lev.retraced) + over(x.samePartAgain, lev.again) + 6 * over(x.shuttles / H, lev.shuttle) + 5 * over(x.oneClick / H, lev.clicks1); }
// Shape of a solution: moves per part on each floor, whatever the order of moves or bars. Shapes under 4 apart play alike, so a
// seed's board must keep that distance from every core but its own.
const PERM = [[0, 1, 2], [1, 2, 0], [2, 0, 1], [0, 2, 1], [2, 1, 0], [1, 0, 2]], APART = 4; let avoid = [];
const shape = path => { const m = new Uint8Array(28); for (let q = 0; q + 1 < path.length; q++) { const s = path[q][0], t = path[q + 1][0], b = s % NB, e = t % NB, c = (s - b) / NB, d = (t - e) / NB; for (let i = 0; i < K; i++) if (DIG[c * K + i] !== DIG[d * K + i]) m[path[q][1] * 7 + i]++; for (let j = 0; j < J; j++) if (BD[b * J + j] !== BD[e * J + j]) m[path[q][1] * 7 + K + j]++; } return m; };
const unlike = (a, b, cap = 99) => { let w = 0; for (let f = 0; f < 28; f += 7) for (let i = 0; i < K; i++) w += Math.abs(a[f + i] - b[f + i]); if (w >= cap) return cap; let best = cap; // wheels first: they never swap places
  for (const p of PERM) { let d = w; for (let f = 0; f < 28; f += 7) for (let j = 0; j < J; j++) d += Math.abs(a[f + K + j] - b[f + K + p[j]]); if (d < best) best = d; } return best; };
const crowd = path => { let m = 0; const a = shape(path); for (const b of avoid) m = Math.max(m, APART - unlike(a, b, APART)); return m; };
const step = [0, 0, 0, 0], kept = grid(3, Uint8Array, N); let top, leaves, want, rule;
const miss = x => (x < rule.floor ? 2 * (rule.floor - x) : over(x, Math.floor(.4 * rule.hands[1])));
// Choose the pocket steps floor by floor from the bottom, then every start with all bars down. top = best board seen for this hardware.
function descend(f, base, c0) { const m = kept[f]; m.set(f === 2 ? first3[step[3]] : first[f + 1]); let bo = -1, bv = 1e9, bm = 0;
  for (let o = f ? 0 : 1; o < N; o++) { if (m[o] === 255) continue; const n = m[o] - base, ms = miss(n) + ((near[f][o] >> step[f + 1]) & 1 ? 3 : 0), v = ms + .01 * Math.abs(n - want[f + 1]); if (v < bv) { bv = v; bo = o; bm = ms; } }
  if (bo < 0 || (c0 + bm > 0 && 20 + c0 + bm >= top.c)) return; step[f] = bo; const r3 = f === 2; flow(f, bo, r3 ? left3[step[3]] : left[f + 1], r3 ? order3[step[3]] : order[f + 1]);
  if (f) return descend(f - 1, m[bo], c0 + bm); const B = left[0];
  for (let k = 0; k < size; k++) { if (node[k] % NB || offs[k * K] === step[0]) continue; const H = B[k], c1 = c0 + bm + miss(H - m[bo]) + over(rule.hands[0], H) + over(H, rule.hands[1]);
    if (c1 > 0) { if (20 + c1 < top.c) top = { c: 20 + c1, start: node[k], step: [...step] }; continue; } if (leaves-- <= 0) continue;
    left[3].set(left3[step[3]].subarray(0, size)); const a = shortest(k, step), c = Math.min(19, cost(a, feel(a.path), rule) + .75 * crowd(a.path)); if (c < top.c) top = { c, start: node[k], step: [...step] }; if (c === 0) return; } }
function evaluate(h, lev, limit) { if (!walls(h) || !build(lev.rooms)) return null; spacing(lev.apart); rule = lev; leaves = 12; const none = { c: limit }; top = none; const q = [];
  for (let o = 0; o < N; o++) { if (!last(o)) continue; let v = 99; for (let p = 0; p < N; p++) { const n = first3[o][p]; if (n < 255) v = Math.min(v, miss(n) + ((near[2][p] >> o) & 1 ? 3 : 0) + .01 * Math.abs(n - want[3])); } q.push([v, o]); }
  q.sort((a, b) => a[0] - b[0] || a[1] - b[1]); for (const [, o] of q.slice(0, 2)) { step[3] = o; descend(2, 0, 0); if (top.c <= 0) break; } return top === none ? null : top; }
// The same hardware seen from another start: turn every rim so that the start reads zero again.
function rebase(h, s, d) { const c = (s / NB) | 0, w = i => DIG[c * K + i], A = copy(h); A.solid = h.solid.map((g, i) => (g << w(i) | g >> (N - w(i))) & 63); return [A, d.map((o, f) => mod(f < 3 ? o - w(f) + w(f + 1) : o - w(3), N))]; }
// Full judgement of a finished board by all shortest solutions; 0 = meets every target of its level.
function judge(h, d, lev) { if (!walls(h) || !build(CAP)) return { c: 99 }; spacing(lev.apart); if (!last(d[3])) return { c: 99 }; left[3].set(left3[d[3]].subarray(0, size)); order[3].set(order3[d[3]].subarray(0, size));
  for (let f = 2; f >= 0; f--) if (!flow(f, d[f], left[f + 1], order[f + 1])) return { c: 99 }; const a = shortest(0, d), x = feel(a.path); let c = cost(a, x, lev) + .6 * over(x.longestForced, lev.forced) + over(lev.choice, x.choice);
  for (let f = 0; f < 3; f++) if ((near[f][d[f]] >> d[f + 1]) & 1) c += 3; for (let j = 0; j < J; j++) if (!h.teeth.some(t => t[j])) c += 3; for (let i = 0; i < K; i++) if (!h.solid[i] || h.teeth[i].every(t => !t)) c += 3; return { ...a, c, feel: x }; }
// pocket steps -> pocket positions (g = where the first pocket stands, free to choose)
const markers = (d, g = 0) => { const p = [g]; for (let f = 0; f < 3; f++) p.push((p[f] + d[f]) % N); return { pocket: p, exit: (p[3] + d[3]) % N }; };
// Drop every tooth and block whose loss leaves the hand minimum alone. Loss never lengthens a solution, so one pass is enough.
function prune(h, d, H, ri) { let A = { ...copy(h), ...markers(d) }; const f = singles(A); for (let k = f.length - 1; k > 0; k--) { const q = ri(k + 1); [f[k], f[q]] = [f[q], f[k]]; }
  for (const x of f) { const B = without(A, ...x); if (bfs(B, { hand: true, below: H }).dist < 0) A = B; } return { solid: A.solid, teeth: A.teeth }; }
const rim = ri => { let g; do g = 1 + ri(62); while (pop(g) < 2); return g; };
function mutate(h, r, ri) { const B = copy(h); for (let c = 1 + ri(2); c--;) { const i = ri(K), x = r(); if (x < .3) { const g = B.solid[i] ^ 1 << ri(N), n = pop(g); if (n >= 1 && n <= 5) B.solid[i] = g; } else if (x < .42) { const g = B.solid[i], k = 1 + ri(5); B.solid[i] = (g << k | g >> (N - k)) & 63; } else B.teeth[i][ri(J)] = TOOTH[ri(7)]; } return fix(B); }
// Another bar order: bar j goes to place p[j]. Even orders turn the lantern, odd ones also mirror it, so nothing about the play changes.
function turn(h, d, p) { const odd = PERM.indexOf(p) > 2, A = { solid: h.solid.map(g => { let s = 0; for (let q = 0; q < N; q++) if ((g >> q) & 1) s |= 1 << mod(odd ? 2 * p[0] - q : q + 2 * p[0], N); return s; }), teeth: h.teeth.map(t => { const u = [0, 0, 0]; t.forEach((x, j) => (u[p[j]] = x)); return u; }) };
  return [A, odd ? d.map(o => (N - o) % N) : d]; }
const core = z => { const v = [...z].map(Number); return { solid: [0, 2, 4, 6].map(k => v[k] * 8 + v[k + 1]), teeth: [8, 11, 14, 17].map(k => v.slice(k, k + 3)), step: v.slice(20) }; };
// Teeth and blocks by which two boards differ at least, over bar order, mirror and every separate turn of each wheel, so the same
// hardware with another start or other pockets counts as 0.
const differ = (a, b) => { let best = 99; for (const p of PERM) { const [A] = turn(a, [0, 0, 0, 0], p); let d = 0; for (let i = 0; i < K; i++) { let m = 9; for (let k = 0; k < N; k++) m = Math.min(m, pop(A.solid[i] ^ ((b.solid[i] << k | b.solid[i] >> (N - k)) & 63))); d += m; for (let j = 0; j < J; j++) d += pop(A.teeth[i][j] ^ b.teeth[i][j]); } best = Math.min(best, d); } return best; };
const tests = [], coreTests = level => tests[level] || (tests[level] = CORES[level].map(z => { const b = core(z), y = judge(b, b.step, LEVELS[level]); return [shape(y.path), y.min]; })), coreShapes = level => coreTests(level).map(x => x[0]), coreFloors = level => coreTests(level).map(x => x[1]);
function search(seed, level) { const lev = LEVELS[level], r = rng(Math.imul(seed, 2654435761) ^ (level * 7907 + 1)), ri = n => Math.floor(r() * n), T = CORES[level], at = (seed >>> 0) % T.length, home = core(T[at]); let used = 0; avoid = coreShapes(level).filter((_, k) => k !== at);
  // Walk from the core through boards that all meet the targets, letting idle teeth and blocks pile up; then strip what is idle in
  // random order. What is left is often quite different hardware. Full tests are charged to the same count as quick looks.
  want = coreFloors(level)[at]; let A = copy(home), d = home.step, best = null;
  const test = () => { used += 250; const H = bfs({ ...A, ...markers(d) }, { hand: true }).dist, h = prune(A, d, H, ri), y = judge(h, d, lev), far = differ(h, home); if (y.c === 0 && y.hands === H && !crowd(y.path) && (!best || far > best.far)) best = { h, d, y, far }; };
  for (let since = 0; used < BUDGET[level] && !(best && best.far >= CHANGED); since++) { used++; const B = mutate(A, r, ri), b = evaluate(B, lev, .4 * r()); if (!b) continue; [A, d] = rebase(B, b.start, b.step); if (b.c <= 0 && since >= 400) { since = 0; test(); } }
  return best && best.far > 0 ? { ...best, used, made: "varied", ri } : { h: home, d: home.step, y: judge(home, home.step, lev), far: 0, used, made: "core", ri }; }
function generate(seed, level) { const z = search(seed, level), lev = LEVELS[level], first = z.ri(6); let h, d, y;
  // A random bar order. Ties between equally short solutions can fall differently there; then the next order is taken, and the original one always passes.
  for (let k = 0; k < 7 && !(y && y.c === 0); k++) { [h, d] = turn(z.h, z.d, k < 6 ? PERM[(first + k) % 6] : PERM[0]); y = judge(h, d, lev); }
  const { pocket, exit } = markers(d, z.ri(N)), L = { solid: h.solid, teeth: h.teeth, pocket, exit }, c = bfs(L);
  if (y.c !== 0 || bfs(L, { hand: true }).dist !== y.hands) throw new Error("board failed its own check, seed " + seed + " level " + level);
  const handPath = y.path.map(([s, f]) => { const b = s % NB, w = (s - b) / NB; return [...DIG.subarray(w * K, w * K + K), ...BD.subarray(b * J, b * J + J), f]; });
  return { name: "Lantern C", seed, level, levelName: lev.name, n: N, m: M, sites: SITES, ...L, top: pocket[0], start: { w: [0, 0, 0, 0], b: [0, 0, 0] }, clicks: c.dist, hands: y.hands, tries: z.used, clickPath: c.path, handPath, made: z.made }; }

// ---------- the report
const steps = L => L.pocket.map((g, i) => mod((i < 3 ? L.pocket[i + 1] : L.exit) - g, N));
const flip = L => ({ solid: [...L.solid].reverse(), teeth: [...L.teeth].reverse(), pocket: [...L.pocket].reverse(), exit: L.pocket[0], origin: L }); // the lantern end for end, loaded through the exit
function loads(L) { const O = L.origin || L, legal = legality(O), nx = falls(L), rev = w => P6.reduce((a, x, i) => a + DIG[w * K + i] * P6[K - 1 - i], 0), at = L.origin ? O.exit : O.pocket[0]; // every setting reachable from the start, and those in which a marble can be put in
  const q = [0], had = new Uint8Array(S); had[0] = 1; for (let h = 0; h < q.length; h++) { const b = q[h] % NB, w = (q[h] - b) / NB; for (let p = 0; p < 7; p++) for (let d = -1; d < 2; d += 2) { let W = w, B = b; if (p < K) { const x = DIG[w * K + p]; W += (mod(x + d, N) - x) * P6[p]; } else { const x = BD[b * J + p - K] + d; if (x < 0 || x > 2) continue; B += d * P3[p - K]; } const t = W * NB + B; if (had[t] || !((legal[W] >> B) & 1)) continue; had[t] = 1; q.push(t); } }
  const list = q.map(s => { const b = s % NB, w = (s - b) / NB; return [L.origin ? rev(w) : w, b]; }).filter(([w]) => mod(L.pocket[0] + DIG[w * K], N) === at);
  return { component: q.length, legalTotal: [...legal].reduce((a, x) => a + pop(x), 0), list, instant: list.filter(([w]) => nx[w] === K).length, open: list.map(([w, b]) => [w, b, nx[w]]) }; }
function guard(L) { const l = loads(L); return l.instant ? 0 : bfs(L, { hand: true, starts: l.open }).dist; }
// Signed clicks of each hand move: wheels + = towards higher places, bars + = up.
function moves(L) { const legal = legality(L), nx = falls(L), code = s => [s[0] + 6 * s[1] + 36 * s[2] + 216 * s[3], s[4] + 3 * s[5] + 9 * s[6]]; return L.handPath.slice(1).map((t, k) => { const s = L.handPath[k]; let best = null;
  for (let p = 0; p < 7; p++) for (const dir of [1, -1]) { const q = [...s]; for (let n = 1; n <= (p < K ? 11 : 2); n++) { q[p] = p < K ? mod(q[p] + dir, N) : q[p] + dir; if (q[p] < 0 || (p >= K && q[p] > 2)) break; const [c, b] = code(q); if (!((legal[c] >> b) & 1)) break; q[7] = nx[q[7] * NW + c]; if (q.join() === t.join() && (!best || n < Math.abs(best[1]))) best = [p, dir * n]; if (q[7] === K) break; } } return best; }); }
function report(L) { const lev = LEVELS[L.level], d = steps(L), y = judge(L, d, lev), l = loads(L), each = A => loads(A).open.map(s => bfs(A, { hand: true, starts: [s] }).dist).sort((a, b) => a - b), ds = each(L), rs = each(flip(L)), both = A => [bfs(A).dist, bfs(A, { hand: true }).dist];
  let stuck = 0, far = 0, apart = 0; for (let f = 0; f < K; f++) for (let k = 0; k < size; k++) if (left[f][k] === 255) stuck++; else far = Math.max(far, left[f][k]); // every setting, marble on every floor
  for (let r = 1, bad = 0; r < 20; r++) { spacing(r); for (let f = 0; f < 3; f++) bad |= (near[f][d[f]] >> d[f + 1]) & 1; if (bad) break; apart = r; }
  const legal = l && legality(L), choice = L.clickPath.slice(0, -1).map(s => { let n = 0; for (let p = 0; p < 7; p++) { let ok = 0; for (let e = -1; e < 2; e += 2) { const q = s.slice(0, 7); q[p] = p < K ? mod(q[p] + e, N) : q[p] + e; if (p >= K && (q[p] < 0 || q[p] > 2)) continue; if ((legal[q[0] + 6 * q[1] + 36 * q[2] + 216 * q[3]] >> (q[4] + 3 * q[5] + 9 * q[6])) & 1) ok = 1; } n += ok; } return n; });
  const removal = {}; for (let j = 0; j < J; j++) removal["bar" + j] = both(without(L, "bar", j)); for (let i = 0; i < K; i++) removal["rim" + i] = both(without(L, "rim", i));
  const crossing = L.teeth.map((t, i) => t.map((x, j) => (x ? both(without(L, "crossing", i, j)) : null))), idle = singles(L).filter(x => bfs(without(L, ...x), { hand: true }).dist === L.hands).length;
  const at = P => { const o = []; P.forEach((s, k) => { while (o.length < s[7]) o.push(k); }); return o; };
  return { component: l.component, legal: l.legalTotal, loadStates: l.list.length, straightThrough: l.instant, loadHands: [ds[0], ds[ds.length >> 1], ds.at(-1)], flippedLoadHands: [rs[0], rs[rs.length >> 1], rs.at(-1)], movablePartsMean: +(choice.reduce((a, x) => a + x, 0) / choice.length).toFixed(2), removal, crossing, features: singles(L).length, idleFeatures: idle, gemDropsAtHand: at(L.handPath), gemDropsAtClick: at(L.clickPath),
    floorHandsMin: y.min, floorHandsMax: y.max, largestFloorShare: +(Math.max(...y.max) / L.hands).toFixed(3), shortestSolutions: y.ways, dropsApartAtLeast: apart, stuckStates: stuck, farthestFromExit: far, movesPerPart: y.feel.share, oneClickMoves: y.feel.oneClick, retracedMoves: y.feel.retraced, shuttleMoves: y.feel.shuttles, samePartAgain: y.feel.samePartAgain, longestForced: y.feel.longestForced, choiceMean: +y.feel.choice.toFixed(2), moves: moves(L) }; }
const api = { search, shape, unlike, differ, generate, report, guard, flip, legality, bfs, loads, without, singles, judge, steps, core, turn, LEVELS, CORES, BUDGET, K, J, N, M, SITES };
if (typeof module !== "undefined" && module.exports) { module.exports = api;
  if (require.main === module) { const a = process.argv;
    if (a[2] === "--emit") { const L = generate(+a[3], +a[4]); console.log(JSON.stringify({ ...L, report: report(L) })); }
    else for (let lv = 0; lv < 4; lv++) for (let s = 1; s <= +(a[3] || 5); s++) { const t = Date.now(), L = generate(s, lv), ms = Date.now() - t, R = report(L);
      console.log(L.levelName.padEnd(7), "s" + s, L.hands + " hands", L.clicks + " clicks", ms + " ms", L.made, "floors", R.floorHandsMin.map((x, f) => (x === R.floorHandsMax[f] ? x : x + "-" + R.floorHandsMax[f])).join(" "), "apart", R.dropsApartAtLeast, "retraced", R.retracedMoves, "forced", R.longestForced, "choice", R.choiceMean, "settings", R.component, "idle", R.idleFeatures + "/" + R.features, "stuck", R.stuckStates); } } }
else globalThis.Gemfall = api;
})();
