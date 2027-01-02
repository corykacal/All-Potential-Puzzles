// Lantern: off-station search at d = 1/4 over a pool of boards.  node pool.js ../../../lantern/final/logic/wip/pool2.jsonl 200
"use strict";
const { search } = require("../offstation.js"), fs = require("fs");
const lines = fs.readFileSync(process.argv[2], "utf8").trim().split("\n").slice(+process.argv[4] || 0, (+process.argv[4] || 0) + +process.argv[3]);
let holds = 0, beat = 0, bad = 0; const t0 = Date.now(), out = [];
for (const l of lines) { const z = JSON.parse(l), p = [0]; for (let f = 0; f < 3; f++) p.push((p[f] + z.d[f]) % 6);
  const L = { n: 6, m: 3, sites: [0, 2, 4], solid: z.h.solid, teeth: z.h.teeth, pocket: p, exit: (p[3] + z.d[3]) % 6, start: { w: [0, 0, 0, 0], b: [0, 0, 0] } };
  const s = search(L, "1", "0").hands, o = search(L, "3/4", "1/4").hands; if (s !== z.H) bad++; if (o < s) { beat++; out.push([z.s, s, o]); } else holds++;
  if (Date.now() - t0 > 100000) { console.log("time"); break; } }
console.log({ holds, beat, stationMismatch: bad, ms: Date.now() - t0 }, JSON.stringify(out));
