// Proves every stored start shortest with the separate full search in second.js.
// node lab/engine/roundblock/prove.js      a few minutes, and up to 1.5 GB for the board with the most freedom
"use strict";
const assert=require("node:assert"),{load}=require("../load.js"),{outward}=require("./second.js");
load(__dirname,{level:0}); const R=globalThis.Roundblock;
const lay=i=>{ const p=R.places[i],[hx,hy]=p.hinge,a=p.turn; return [hx+3.5,hy+3.5,Math.round(-Math.sin(a)),Math.round(Math.cos(a))]; };
const only=process.argv[2];
if (!only) for (const h of Object.keys(R.table)) require("node:child_process").execFileSync(process.execPath,[__filename,h],{stdio:"inherit"});
for (const [h,list] of Object.entries(R.table)) {
  if (only!==h) continue;
  const walls=new Set((h==="-"?[]:h.split(",")).flatMap(s=>R.streets[s].cells.map(c=>(c%7+.5)+","+(Math.floor(c/7)+.5)))), most=Math.max(...list.map(e=>e[0])), t=Date.now(), ahead=h==="-"?3:2, r=outward(walls,most-ahead);
  for (const [d,start] of list) assert.equal(r.distance(start.map(lay),ahead),d,"start "+start+" with hedges "+h);
  const n={}; for (const e of list) n[e[0]]=(n[e[0]]||0)+1;
  console.log("ok  hedges on streets "+h+": "+list.length+" starts are shortest ("+Object.entries(n).map(([d,k])=>k+" of "+d).join(", ")+" moves), "+r.count+" positions searched, "+((Date.now()-t)/1000).toFixed(0)+" s");
}
