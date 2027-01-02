// Flower Bed, checked a second way. node lab/engine/roundblock/test.js
// second.js knows the rule from the README alone. prove.js uses it on every stored start.
"use strict";
const assert=require("node:assert"),{load,rigOf}=require("../load.js"),{steps,under,goal,key,outward}=require("./second.js");
const say=t=>console.log("ok  "+t);
// Every position one move away, in the second model.
function ways(s,walls) {
  const out=[];
  s.forEach((p,m)=>{
    const shut=new Set([...walls,...s.flatMap((r,k)=>k===m?[]:under(r).map(String))]),seen=new Set([String(p)]),list=[p];
    for (const r of list) for (const n of steps(r)) if (!seen.has(String(n)) && !under(n).some(c=>shut.has(String(c)))) { seen.add(String(n)); list.push(n); }
    for (const n of list.slice(1)) { const t=s.slice(); t[m]=n; out.push(key(t)); }
  });
  return out;
}
let R; const lay=i=>{ const p=R.places[i],[hx,hy]=p.hinge,a=p.turn; return [hx+3.5,hy+3.5,Math.round(-Math.sin(a)),Math.round(Math.cos(a))]; };
const wallsOf=layout=>new Set(layout.hedges.flatMap(h=>R.streets[h].cells.map(c=>(c%7+.5)+","+(Math.floor(c/7)+.5))));
let first;
for (const [level,seed] of [[0,42],[0,7],[0,123],[1,42],[1,7],[2,42],[2,7],[3,42],[3,7]]) {
  const {result}=load(__dirname,{seed,level}),rig=rigOf(result); R=globalThis.Roundblock; const walls=wallsOf(result.layout); first||=result;
  let s=rig.start; for (const id of rig.solution) {
    const m=rig.moves(s).find(m=>m.id===id); assert(m,"step "+id+" is legal");
    const mine=new Set(rig.moves(s).map(m=>key(m.to.map(lay)))), other=new Set(ways(s.map(lay),walls));
    assert.deepEqual([...mine].sort(),[...other].sort(),"both models allow the same moves"); s=m.to;
  }
  assert(rig.won(s) && key(s.map(lay))===key(goal)); assert(!rig.won(rig.start));
  const proof=level===0?outward(walls,rig.solution.length-2).distance(rig.start.map(lay),2):null; if (proof!==null) assert.equal(proof,rig.solution.length);
  say("level "+level+" seed "+seed+": "+rig.solution.length+" moves replayed, both models allow the same moves all the way"+(proof===null?"":", and no shorter way exists"));
}
// A case that must fail: without going straight over a crossing no petal ever changes its block.
assert.equal(outward(wallsOf(first.layout),99,false).distance(first.layout.start.map(lay)),null); say("with the straight way over shut, the start cannot be solved");
