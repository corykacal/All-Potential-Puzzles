/* Can resting a wheel between clicks beat a lantern board? Exact search, hand moves.
   node offstation.js layout.json... [--a 3/4] [--d 1/4]
   Board: {n,m,sites[J],solid[K],teeth[K][J],pocket[K],exit,start:{w,b}} as in lantern/final/logic.
   A wheel turned to x touches station w only when |x-w| < a. The marble falls when two pockets are within d.
   Every limit is a multiple of 1/q station, so the best motion can be taken on that lattice (edge_retract.md, part B).
   Bars are kept at their stations: rounding a bar never blocks anything and never adds a hand move. */
"use strict";
const gcd = (a, b) => b ? gcd(b, a % b) : a, frac = t => { const [p, q = 1] = String(t).split("/").map(Number), g = gcd(p, q); return [p / g, q / g]; };

function search(L, a = "3/4", d = "0", limit = 200) {
  const [ap, aq] = frac(a), [dp, dq] = frac(d), q = aq * dq / gcd(aq, dq), A = ap * q / aq, D = dp * q / dq;
  const n = L.n, m = L.m || 3, K = L.solid.length, J = L.sites.length, N = n * q, B = m ** J, mod = (x, y) => ((x % y) + y) % y;
  if (N ** K * B * K > 1.2e10) throw Error("lattice too fine for this search");
  // free[i][x] = bit set of bar settings beside wheel i at tick x
  const bad = (i, j, w, b) => (L.solid[i] >> mod(L.sites[j] - w, n)) & (L.teeth[i][j] >> b) & 1, digit = (c, j) => Math.floor(c / m ** j) % m;
  const free = L.solid.map((_, i) => Int32Array.from({ length: N }, (_, x) => {
    const k = Math.floor(x / q), r = x - k * q, on = []; if (r < A) on.push(k); if (r && q - r < A) on.push((k + 1) % n);
    let s = 0; for (let c = 0; c < B; c++) { let ok = 1; for (const w of on) for (let j = 0; j < J; j++) if (bad(i, j, w, digit(c, j))) ok = 0; if (ok) s |= 1 << c; } return s; }));
  const P = L.pocket.map(v => v * q), E = L.exit * q, W = Array.from({ length: K }, (_, i) => N ** i * B), F = N ** K * B;
  const close = x => { x = mod(x, N); return x <= D || N - x <= D; };
  const th = new Int32Array(K), fall = f => { while (f < K && close(th[f] + P[f] - (f + 1 < K ? th[f + 1] + P[f + 1] : E))) f++; return f; };
  const bits = new Uint32Array(Math.ceil(F * K / 32)), fresh = t => { const i = Math.floor(t / 32), m = 1 << t % 32; if (bits[i] & m) return false; bits[i] |= m; states++; return true; }; let front = [], k = 0, states = 0;
  L.start.w.forEach((w, i) => th[i] = w * q);
  const c0 = L.start.b.reduce((s, b, j) => s + b * m ** j, 0), f0 = fall(0); if (f0 === K) return { hands: 0, states: 1 };
  const s0 = f0 * F + th.reduce((s, x, i) => s + x * W[i], 0) + c0; fresh(s0); front.push(s0);
  while (front.length && k < limit) { k++; const next = [];
    for (const s of front) { const f = Math.floor(s / F); let r = s - f * F; const c = r % B; r = (r - c) / B; for (let i = 0; i < K; i++) { th[i] = r % N; r = (r - th[i]) / N; }
      for (let i = 0; i < K; i++) { const home = th[i]; for (const g of [1, -1]) { let x = home, h = f, t = s;
        for (let step = 0; step < N * K; step++) { const y = mod(x + g, N); if (!(free[i][y] >> c & 1)) break; t += (y - x) * W[i]; th[i] = x = y; const h2 = fall(h); if (h2 === K) return { hands: k, states }; t += (h2 - h) * F; h = h2; if (fresh(t)) next.push(t); }
        th[i] = home; } }
      let all = -1; for (let i = 0; i < K; i++) all &= free[i][th[i]];
      for (let j = 0; j < J; j++) { const u = m ** j, b = digit(c, j); for (const g of [1, -1]) for (let y = b + g; y >= 0 && y < m; y += g) { const e = c + (y - b) * u; if (!(all >> e & 1)) break; const t = s - c + e; if (fresh(t)) next.push(t); } } }
    front = next; }
  return { hands: null, states };
}
module.exports = { search };
if (require.main === module) { const fs = require("fs"), v = process.argv.slice(2), opt = (k, z) => { const i = v.indexOf(k); return i < 0 ? z : v.splice(i, 2)[1]; }, a = opt("--a", "3/4"), d = opt("--d", "1/4");
  for (const p of v) { const L = JSON.parse(fs.readFileSync(p)), t = Date.now(), s = search(L, "1", "0"), o = search(L, a, d); console.log(p.split("/").pop().padEnd(20), `stations ${s.hands} (file ${L.hands})`, `off-station a=${a} d=${d}: ${o.hands}`, o.hands < s.hands ? "BEATEN by " + (s.hands - o.hands) : "holds", `${o.states} poses ${Date.now() - t} ms`); } }
