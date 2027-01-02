/* Lantern C core: complete solvers for wheels (cyclic) crossed by bars (linear). Plain JS, no deps.
   Board: {n,m,K,J,sites[J],solid[K] bitmask of blocked rim sites, teeth[K][J] bitmask of bar heights
   whose tooth sits in rim i, pocket[K], top, exit, start:{w,b}}
   Turning wheel i by w brings rim site (s-w) mod n under the fixed bearing s.
   A crossing collides iff the tooth is in the rim AND the rim is solid there. */
"use strict";
function rng(seed) { let a = seed >>> 0; return () => { a = (a + 0x6d2b79f5) >>> 0; let t = a; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
const mod = (a, n) => ((a % n) + n) % n;
// Every crossing as an n*m forbid table. `tables` may be supplied directly for other candidates.
function tablesOf(L) {
  if (L.tables) return L.tables;
  return L.solid.map((g, i) => L.sites.map((s, j) => {
    const t = new Uint8Array(L.n * L.m);
    for (let w = 0; w < L.n; w++) for (let b = 0; b < L.m; b++) t[w * L.m + b] = (g >> mod(s - w, L.n)) & (L.teeth[i][j] >> b) & 1;
    return t;
  }));
}
/* mode: "carry"  gem rides in a pocket, drops when the next pocket is under it
         "shaft"  gem drops in a fixed shaft when wheel f's pocket reaches bearing `top`
         "bar"    win when bar 0 reaches its highest position (it lifts out)  */
function model(L, mode) {
  const { n, m, K, J } = L, F = mode === "bar" ? 1 : K;
  const radix = [...Array(K).fill(n), ...Array(J).fill(m), F], P = K + J, mult = []; let size = 1;
  for (const r of radix) { mult.push(size); size *= r; }
  const T = tablesOf(L), dig = new Int32Array(P + 1);
  const read = s => { for (let p = 0; p <= P; p++) { dig[p] = s % radix[p]; s = (s - dig[p]) / radix[p]; } return dig; };
  const legal = d => { for (let i = 0; i < K; i++) for (let j = 0; j < J; j++) if (T[i][j][d[i] * m + d[K + j]]) return false; return true; };
  // neighbours touch only the crossings of the moved part, both end stations legal (crossbar: 1/2<a<1)
  const okPart = (d, p) => { if (p < K) { for (let j = 0; j < J; j++) if (T[p][j][d[p] * m + d[K + j]]) return false; } else for (let i = 0; i < K; i++) if (T[i][p - K][d[i] * m + d[p]]) return false; return true; };
  const fall = d => { // returns floor after gravity; F means out
    let f = d[P]; if (mode === "bar") return d[K] === m - 1 ? 1 : 0;
    while (f < F) {
      if (mode === "shaft") { if (mod(L.pocket[f] + d[f], n) !== L.top) break; }
      else { const a = mod(L.pocket[f] + d[f], n), b = f + 1 < K ? mod(L.pocket[f + 1] + d[f + 1], n) : L.exit; if (a !== b) break; }
      f++;
    } return f; };
  return { n, m, K, J, F, P, radix, mult, size, read, legal, okPart, fall, dig, L };
}
const enc = (M, d) => { let s = 0; for (let p = 0; p <= M.P; p++) s += d[p] * M.mult[p]; return s; };
// Complete BFS. hand=false: one click = one station. hand=true: one move = one part, any distance one way.
function solve(L, mode, { hand = false, start, full = false } = {}) {
  const M = model(L, mode), { P, radix, mult, K } = M;
  const d0 = [...(start || L.start).w, ...(start || L.start).b, 0];
  if (!M.legal(d0)) return null;
  const f0 = M.fall(d0); if (f0) return null; // gem must be resting in the top wheel
  const s0 = enc(M, d0), dist = new Int32Array(M.size).fill(-1), par = new Int32Array(M.size), via = new Int8Array(M.size);
  let q = [s0], best = -1, last = -1, ways = new Float64Array(M.size), goalWays = 0; dist[s0] = 0; ways[s0] = 1; let goal = null, reached = 1;
  for (let h = 0; h < q.length; h++) {
    const s = q[h]; if (best >= 0 && dist[s] >= best && !full) break;
    for (let p = 0; p < P; p++) for (let dir = -1; dir <= 1; dir += 2) {
      const d = M.read(s); let t = s;
      const lim = hand ? (p < K ? M.n * (M.F + 1) : M.m) : 1;
      for (let k = 0; k < lim; k++) {
        const old = d[p]; let nw = old + dir;
        if (p < K) nw = mod(nw, M.n); else if (nw < 0 || nw >= M.m) break;
        d[p] = nw; if (!M.okPart(d, p)) break;
        const of = d[P], f = M.fall(d); t += (nw - old) * mult[p];
        if (f >= M.F) { if (best < 0) { best = dist[s] + 1; goal = { s, p, dir, k: k + 1, d: [...d] }; } if (dist[s] + 1 === best) goalWays += ways[s]; break; }
        d[P] = f; t += (f - of) * mult[P];
        if (dist[t] < 0) { dist[t] = dist[s] + 1; par[t] = s; via[t] = (p + 1) * dir; q.push(t); reached++; ways[t] = ways[s]; }
        else if (dist[t] === dist[s] + 1) ways[t] += ways[s];
      }
    }
  }
  const path = [];
  if (goal) { for (let s = goal.s; s !== s0; s = par[s]) path.push([Math.abs(via[s]) - 1, Math.sign(via[s]), [...M.read(s)]]); path.reverse(); path.push([goal.p, goal.dir, goal.d.slice(0, P).concat(M.F)]); }
  return { dist: best, path, ways: goalWays, reached, M, all: full ? dist : null };
}
module.exports = { rng, mod, tablesOf, model, solve, enc };
