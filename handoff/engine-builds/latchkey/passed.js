// Finds plates that a leaning key cannot cheat on. The list in latchkey.js came from here.
//
//   node lab/engine/latchkey/passed.js [levels] [first] [gap]
//
// levels is the order of work, such as 2231. Each makes one new plate, the search number going up from first. A list
// such as 3:1,2:7 names the search number to begin at for each. Plates on
// which the key could wobble past two walls in the keyhole are skipped. On every other plate a loose key leans and wanders
// everywhere (lean.js). Prints PASS or FAIL, level, moves, the plate as text, the search number, and what the test saw.
"use strict";
require("../load.js"); require("./latchkey.js");
const {lean}=require("./lean.js");
const [order="2231",first=1,gap=.6]=process.argv.slice(2),L=globalThis.Latchkey,list=[],next=[+first,+first,+first,+first]; let skipped=0;
for (const word of order.includes(":")?order.split(","):[...order]) { const [level,at]=word.split(":").map(Number),[M,aim]=L.levels[level]; if (at!==undefined) next[level]=at;
  for (;;) { const n=next[level]++,b=L.search(M,aim,n*4+level,M>3?30000:8000); if (b.start<0 || L.wobbles(b)) { skipped++; continue; } list.push({...b,level,n}); break; } }
console.log("made "+list.length+" plates, skipped "+skipped);
lean(list,+gap,{each:(r,b)=>console.log([r.ok?"PASS":"FAIL",b.level,L.solve(b).moves,L.write(b),b.n,r.error||JSON.stringify({finished:r.finished,rule:r.rule,steps:r.steps,stops:r.ruleStops,reached:r.reached,missed:r.missed,forbidden:r.forbidden.length,sooner:r.sooner,highest:r.highest,lean:r.lean,poses:r.poses,seconds:r.seconds})].join(" "))});
