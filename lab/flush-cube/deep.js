// How long can a puzzle with three bars get? The same search effort for two and
// for three directions. A search only finds examples, so each number is a lower
// bound and not a proof.
//
//   node lab/flush-cube/deep.js STOPS MODE [seeds] [steps]
//
//   cube    three directions: a free table for each of the three pairs
//   same    two directions: two bars are parallel and stick out on the same side,
//           so the rule between them sees only the difference of their stops
//   across  two directions: the parallel bars stick out on opposite sides,
//           so the rule between them sees only the sum of their stops
//
// The goal is all bars at stop 0. Prints the longest shortest solution for each seed.
"use strict";
const R = require("../flush-drawers/rules.js");
const [, , stops = 4, mode = "cube", seeds = 6, steps = 30000] = process.argv, m = +stops, N = m ** 3;
const ok = new Uint8Array(N), far = new Int16Array(N), queue = new Int16Array(N);

/** Pushes from the farthest position to the goal, plus a fraction that grows with the reachable positions and stays below one. */
function depth() {
  if (!ok[0]) return -1;
  far.fill(-1); far[0] = 0; queue[0] = 0;
  let count = 1;
  for (let i = 0; i < count; i++) for (const w of [m * m, m, 1]) {
    const s = queue[i], at = (s / w | 0) % m;
    for (const d of [-1, 1]) for (let v = at + d, u = s + d * w; v >= 0 && v < m && ok[u]; v += d, u += d * w) {
      if (far[u] < 0) { far[u] = far[s] + 1; queue[count++] = u; }
    }
  }
  return far[queue[count - 1]] + count / Math.max(1000, N + 1);
}

function search(seed) {
  const dice = R.random(seed * 7919 + m), free = n => Uint8Array.from({length: n}, () => +(dice(100) < 75));
  // Bars x and z both cross bar y. The third table is the one between x and z.
  const tables = [free(m * m), free(m * m), mode === "cube" ? free(m * m) : new Uint8Array(2 * m - 1).fill(1)], [a, b, c] = tables;
  const third = mode === "cube" ? (x, z) => z * m + x : mode === "same" ? (x, z) => z - x + m - 1 : (x, z) => z + x;
  const score = () => {
    for (let x = 0, s = 0; x < m; x++) for (let y = 0; y < m; y++) for (let z = 0; z < m; z++) ok[s++] = a[x * m + y] & b[y * m + z] & c[third(x, z)];
    return depth();
  };
  let now = score(), best = now;
  for (let t = 0; t < steps; t++) {
    const table = tables[dice(3)], k = dice(table.length), heat = 1.2 * (1 - t / steps) + .05;
    table[k] ^= 1;
    const next = score();
    if (next >= now || next > 0 && R.ln((dice(1e6) + 1) / 1e6) < .693 * (next - now) / heat) now = next; else table[k] ^= 1;
    best = Math.max(best, now);
  }
  return Math.floor(best);
}
console.log(m + " stops, " + mode + ": " + Array.from({length: +seeds}, (_, k) => search(k + 1)).join(" "));
