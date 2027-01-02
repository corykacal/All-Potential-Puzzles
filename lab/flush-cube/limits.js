// What a third direction adds, settled by trying every design of three bars with three stops.
// node limits.js flat       two bars slide in x, one in y: all 8,126,464 designs
// node limits.js cube [k]   one bar per direction, part k of 0..7. Turned and mirrored copies are
//                           tried once: 4,845,964 designs stand for all 2^27 = 134,217,728
//
// Two bars that cross can carry any table of allowed stops. Two bars that run
// side by side touch in the same way whenever they move together, so their table
// depends only on the difference of their stops. Printed: for every kind of home
// (how many of the three bars rest at their middle stop) the most pushes any
// design can ask for, and one design that needs them.
"use strict";
const M = 3, ALL = 2 ** 27 - 1, bit = (x, y, z) => 1 << (x * 9 + y * 3 + z);

/** mask[t] = positions allowed by table t, when where(x, y, z) says which cell of the table they use. */
function masks(size, where) {
  const one = new Int32Array(size);
  for (let x = 0; x < M; x++) for (let y = 0; y < M; y++) for (let z = 0; z < M; z++) one[where(x, y, z)] |= bit(x, y, z);
  const out = new Int32Array(2 ** size);
  for (let t = 1; t < out.length; t++) { const low = 31 - Math.clz32(t & -t); out[t] = out[t & t - 1] | one[low]; }
  return out;
}
const XY = masks(9, (x, y) => x * 3 + y), YZ = masks(9, (x, y, z) => y * 3 + z), ZX = masks(9, (x, y, z) => z * 3 + x);
const DIFF = masks(5, (x, y, z) => z - x + 2);

// Positions from which a step up or down along each axis stays on the board
const room = [0, 1, 2].map(axis => {
  let up = 0, down = 0;
  for (let x = 0; x < M; x++) for (let y = 0; y < M; y++) for (let z = 0; z < M; z++) {
    const v = [x, y, z][axis];
    if (v < M - 1) up |= bit(x, y, z);
    if (v > 0) down |= bit(x, y, z);
  }
  return {up, down};
});
const [UX, UY, UZ] = room.map(r => r.up), [DX, DY, DZ] = room.map(r => r.down);

/** Most pushes from a home to any position it can reach. A push may run over several stops. */
function farthest(ok, home) {
  let seen = home, front = home, depth = 0;
  for (;;) {
    let a = (front & UX) << 9 & ok, out = a | (a & UX) << 9;
    a = (front & DX) >>> 9 & ok; out |= a | (a & DX) >>> 9;
    a = (front & UY) << 3 & ok; out |= a | (a & UY) << 3;
    a = (front & DY) >>> 3 & ok; out |= a | (a & DY) >>> 3;
    a = (front & UZ) << 1 & ok; out |= a | (a & UZ) << 1;
    a = (front & DZ) >>> 1 & ok; out |= a | (a & DZ) >>> 1;
    front = out & ok & ~seen;
    if (!front) return depth;
    seen |= front; depth++;
  }
}
const count = v => { v -= v >>> 1 & 0x55555555; v = (v & 0x33333333) + (v >>> 2 & 0x33333333); return Math.imul(v + (v >>> 4) & 0x0f0f0f0f, 0x01010101) >>> 24; };

const kind = Array.from({length: 27}, (_, s) => +((s / 9 | 0) === 1) + +((s / 3 | 0) % 3 === 1) + +(s % 3 === 1));
const best = [0, 0, 0, 0], proof = [null, null, null, null];
let tried = 0;
function test(ok, name) {
  tried++;
  const size = count(ok);
  if (size <= Math.min(...best)) return;
  for (let s = 0; s < 27; s++) if (ok >>> s & 1 && size > best[kind[s]]) {
    const d = farthest(ok, 1 << s);
    if (d > best[kind[s]]) { best[kind[s]] = d; proof[kind[s]] = {tables: name(), home: [s / 9 | 0, (s / 3 | 0) % 3, s % 3]}; }
  }
}

/** A table after turning its first or second axis round, or swapping them. */
const turn = (t, f) => { let r = 0; for (let u = 0; u < 3; u++) for (let v = 0; v < 3; v++) if (t >> u * 3 + v & 1) { const [a, b] = f(u, v); r |= 1 << a * 3 + b; } return r; };

function flat() {
  for (let a = 0; a < 512; a++) for (let b = 0; b < 512; b++) for (let t = 1; t < 32; t++)
    test(XY[a] & YZ[b] & DIFF[t], () => ({xy: a, yz: b, difference: t}));
}
/** Turning a bar round, or renaming the bars, gives the same puzzle. So the first table can be
 *  taken smallest among its turns, and no later table may turn into something smaller. */
function cube(part) {
  const small = Array.from({length: 512}, (_, t) => {
    let low = t;
    for (const swap of [0, 1]) for (const i of [0, 1]) for (const j of [0, 1])
      low = Math.min(low, turn(t, (u, v) => { const a = i ? 2 - u : u, b = j ? 2 - v : v; return swap ? [b, a] : [a, b]; }));
    return low;
  });
  const flipZ = Array.from({length: 512}, (_, t) => turn(t, (u, v) => [u, 2 - v]));
  const firsts = small.map((low, t) => low === t ? t : -1).filter(t => t >= 0);
  firsts.forEach((a, k) => {
    if (k % 8 !== part) return;
    for (let b = 0; b < 512; b++) if (small[b] >= a && b <= flipZ[b]) for (let c = 0; c < 512; c++) if (small[c] >= a)
      test(XY[a] & YZ[b] & ZX[c], () => ({xy: a, yz: b, zx: c}));
  });
}

module.exports = {XY, YZ, ZX, DIFF, farthest, best, proof, flat, cube, tried: () => tried};
if (require.main === module) {
  const [what = "flat", part = "0"] = process.argv.slice(2);
  what === "flat" ? flat() : cube(+part);
  console.log(JSON.stringify({what, part: what === "flat" ? undefined : +part, tried, best, proof}));
}
