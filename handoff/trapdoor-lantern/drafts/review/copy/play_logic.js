/* Gemfall rules. State: [w0,w1,w2,w3, b0,b1,b2, floor]. Floor 4 means the marble is out.
   A tooth at stop b stands in the plane of a wheel; it may not share a place with a rim block. */
const G = (() => {
  "use strict";
  const K = 4, J = 3, N = 6, M = 3, mod = (a, n) => ((a % n) + n) % n;
  const clash = (L, i, j, w, b) => ((L.teeth[i][j] >> b) & 1) && ((L.solid[i] >> mod(L.sites[j] - w, N)) & 1);
  // every wheel/bar pair in which part p (0-3 wheels, 4-6 bars) is stopped by something
  const clashes = (L, s, p) => { const o = []; for (let i = 0; i < K; i++) for (let j = 0; j < J; j++) if ((p === i || p === K + j) && clash(L, i, j, mod(s[i], N), s[K + j])) o.push({ i, j, tooth: s[K + j], site: mod(L.sites[j] - s[i], N) }); return o; };
  const hole = (L, s, f) => f < K ? mod(L.pocket[f] + s[f], N) : L.exit;
  const fall = (L, s, f) => { while (f < K && hole(L, s, f) === hole(L, s, f + 1)) f++; return f; };
  const code = s => ((((((s[7] * 6 + s[0]) * 6 + s[1]) * 6 + s[2]) * 6 + s[3]) * 3 + s[4]) * 3 + s[5]) * 3 + s[6];
  const back = c => { const s = new Array(8); for (let p = 6; p >= 0; p--) { const r = p > 3 ? 3 : 6; s[p] = c % r; c = (c - s[p]) / r; } s[7] = c; return s; };
  // Complete breadth-first search. One move = one part, any distance one way. Returns {dist, first:{p,dir,k}, moves}.
  function solve(L, from) {
    const seen = new Int32Array(5 * 1296 * 27).fill(-1), via = new Int16Array(seen.length), s0 = from.map((v, p) => (p < 4 ? mod(v, N) : v)), q = [code(s0)]; seen[q[0]] = q[0];
    if (s0[7] >= K) return { dist: 0, moves: [] };
    for (let h = 0; h < q.length; h++) { const c = q[h];
      for (let p = 0; p < K + J; p++) for (let dir = -1; dir <= 1; dir += 2) { const s = back(c);
        for (let k = 1; k <= 30; k++) {
          s[p] += dir; if (p < K) s[p] = mod(s[p], N); else if (s[p] < 0 || s[p] >= M) break;
          if (clashes(L, s, p).length) break;
          s[7] = fall(L, s, s[7]); const t = code(s);
          if (seen[t] < 0) { seen[t] = c; via[t] = (p * 64 + k) * dir; q.push(t); }
          if (s[7] === K) { const moves = []; for (let x = t; x !== q[0]; x = seen[x]) { const v = Math.abs(via[x]); moves.push({ p: v >> 6, dir: Math.sign(via[x]), k: v & 63 }); } moves.reverse(); return { dist: moves.length, moves }; }
        } } }
    return null;
  }
  return { K, J, N, M, mod, clash, clashes, hole, fall, solve };
})();
if (typeof module !== "undefined") module.exports = G;
