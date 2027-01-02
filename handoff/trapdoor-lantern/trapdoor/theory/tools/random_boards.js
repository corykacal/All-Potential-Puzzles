// Random lantern boards in the real rim-and-tooth format: does resting between stations beat the station minimum?
// node random_boards.js wheels seconds seed d
"use strict";
const { search } = require("../offstation.js");
const K = +process.argv[2], secs = +process.argv[3], seed = +process.argv[4] || 1, d = process.argv[5] || "1/4"; let a = seed >>> 0;
const rnd = () => { a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }, ri = n => Math.floor(rnd() * n);
const TOOTH = [0, 1, 2, 4, 3, 5, 6], t0 = Date.now(); let n = 0, same = 0, beat = 0, route = 0, none = 0; const show = [];
while (Date.now() - t0 < secs * 1000) {
  const L = { n: 6, m: 3, sites: [0, 2, 4], solid: Array.from({ length: K }, () => 1 + ri(62)), teeth: Array.from({ length: K }, () => [0, 0, 0].map(() => TOOTH[ri(7)])), pocket: Array.from({ length: K }, () => ri(6)), exit: ri(6), start: { w: Array(K).fill(0), b: [0, 0, 0] } };
  let bad = L.pocket[0] === (K > 1 ? L.pocket[1] : L.exit); for (let i = 0; i < K; i++) for (let j = 0; j < 3; j++) if ((L.solid[i] >> L.sites[j]) & L.teeth[i][j] & 1) bad = true; if (bad) continue;
  const s = search(L, "1", "0"); if (s.hands !== null && s.hands < 5) continue; if (s.states > 6000) continue; n++;
  const o = search(L, "3/4", d); if (s.hands === null) { if (o.hands !== null) { route++; show.push([null, o.hands, L]); } else none++; } else if (o.hands < s.hands) { beat++; show.push([s.hands, o.hands, L]); } else same++; }
console.log({ K, d, n, same, none, beat, route }); for (const x of show.sort((p, q) => q[0] - p[0]).slice(0, 4)) console.log(JSON.stringify(x));
