/* Gemfall rules and solver. A state is [w0, w1, w2, w3, b0, b1, b2, floor]: turn of each floor, height of each bar, and where
   the marble is. Floor 0 is the top one, 4 means out of the door, -1 means waiting in the roof, on top of floor 0.
   A tooth level with a floor may not share a place with a raised part of its rim. */
const G = (() => {
  "use strict";
  const K = 4, J = 3, N = 6, M = 3, mod = (a, n) => ((a % n) + n) % n;
  const clash = (L, i, j, w, b) => ((L.teeth[i][j] >> b) & 1) && ((L.solid[i] >> mod(L.sites[j] - w, N)) & 1);
  // Every floor and bar that meet when part p (0-3 floors, 4-6 bars) stands as s says.
  function clashes(L, s, p) {
    const out = [];
    for (let i = 0; i < K; i++) for (let j = 0; j < J; j++)
      if ((p === i || p === K + j) && clash(L, i, j, mod(s[i], N), s[K + j])) out.push({ i, j, tooth: s[K + j], site: mod(L.sites[j] - s[i], N) });
    return out;
  }
  const hole = (L, s, f) => f < 0 ? L.top : f < K ? mod(L.pocket[f] + s[f], N) : L.exit;
  const fall = (L, s, f) => { while (f < K && hole(L, s, f) === hole(L, s, f + 1)) f++; return f; };
  const code = s => ((((((((s[7] + 1) * 6 + s[0]) * 6 + s[1]) * 6 + s[2]) * 6 + s[3]) * 3 + s[4]) * 3 + s[5]) * 3 + s[6]);
  const back = c => { const s = new Array(8); for (let p = 6; p >= 0; p--) { const r = p < K ? N : M; s[p] = c % r; c = (c - s[p]) / r; } s[7] = c - 1; return s; };
  // Complete breadth-first search. One move = one part, any distance one way; the marble may drop in passing.
  function solve(L, from) {
    const s0 = from.map((v, p) => (p < K ? mod(v, N) : v)), seen = new Int32Array(6 * 1296 * 27).fill(-1), via = new Int16Array(seen.length), q = [code(s0)];
    if (s0[7] >= K) return { dist: 0, moves: [] };
    seen[q[0]] = q[0];
    for (let h = 0; h < q.length; h++) for (let p = 0; p < K + J; p++) for (let dir = -1; dir <= 1; dir += 2) {
      const s = back(q[h]);
      for (let k = 1; k <= 30; k++) {
        s[p] += dir; if (p < K) s[p] = mod(s[p], N); else if (s[p] < 0 || s[p] >= M) break;
        if (clashes(L, s, p).length) break;
        s[7] = fall(L, s, s[7]); const t = code(s);
        if (seen[t] < 0) { seen[t] = q[h]; via[t] = (p * 64 + k) * dir; q.push(t); }
        if (s[7] < K) continue;
        const moves = [];
        for (let x = t; x !== q[0]; x = seen[x]) { const v = Math.abs(via[x]); moves.push({ p: v >> 6, dir: Math.sign(via[x]), k: v & 63 }); }
        return { dist: moves.length, moves: moves.reverse() };
      }
    }
    return null;
  }
  return { K, J, N, M, mod, clash, clashes, hole, fall, solve };
})();
if (typeof module !== "undefined") module.exports = G;
