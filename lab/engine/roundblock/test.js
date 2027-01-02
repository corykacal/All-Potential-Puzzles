// Flower Bed, checked a second way. node lab/engine/roundblock/test.js
// The solver here is written from the README alone: petals are points with a
// direction on a drawn town, and every step is worked out from the drawing.
"use strict";
const assert=require("node:assert"),{load,rigOf}=require("../load.js");
const say=t=>console.log("ok  "+t), q=JSON.stringify;
// A petal is [x,y,dx,dy]: the middle of its flat side in street widths from the
// lower left corner of the town, and the way its round side points.
const block=(x,y)=>x>0&&y>0&&x<7&&y<7&&x%3>1&&y%3>1;
const under=([x,y,dx,dy])=>[-1,1].map(s=>[x+dx/2+s*Math.abs(dy)/2,y+dy/2+s*Math.abs(dx)/2]);   // middles of its two squares
const clear=(p,wall,others)=>under(p).every(([x,y])=>x>0&&y>0&&x<7&&y<7&&!block(x,y)&&!wall.has(x+","+y)&&!others.has(x+","+y));
function steps(p,over=true) {
  const [x,y,dx,dy]=p,out=[],ax=Math.abs(dy),ay=Math.abs(dx);
  for (const s of [-1,1]) {
    const n=[x+s*ax,y+s*ay,dx,dy],back=m=>[-1,1].some(k=>block(m[0]-dx/2+k*ax/2,m[1]-dy/2+k*ay/2)),here=block(x-dx/2+s*ax/2,y-dy/2+s*ay/2);
    if (back(n) && (over || here)) out.push(n);               // straight on, still leaning on something
    if (!here && block(x-dx/2-s*ax/2,y-dy/2-s*ay/2)) out.push([x,y,s*ax,s*ay]); // the block ends here: swing round its corner
  }
  return out;
}
const spotKey=p=>p.join(":"), name=s=>[s.slice(0,4),s.slice(4)].map(k=>k.map(spotKey).sort().join(" ")).join(" | ");
function ways(s,wall,over) {
  const out=[];
  s.forEach((p,m)=>{
    const others=new Set(s.flatMap((r,k)=>k===m?[]:under(r).map(String))),seen=new Map([[spotKey(p),p]]),list=[p];
    for (const r of list) for (const n of steps(r,over)) if (!seen.has(spotKey(n)) && clear(n,wall,others)) { seen.set(spotKey(n),n); list.push(n); }
    for (const n of list.slice(1)) { const t=s.slice(); t[m]=n; out.push(t); }
  });
  return out;
}
const flower=(bx,by)=>[[bx,by-1,0,-1],[bx,by+1,0,1],[bx-1,by,-1,0],[bx+1,by,1,0]], goal=[...flower(2,2),...flower(5,5)];
function fewest(start,wall,{over=true,cap=3e5}={}) {
  if (name(start)===name(goal)) return 0;
  const seen=[new Map([[name(start),0]]),new Map([[name(goal),0]])], edge=[[start],[goal]];
  for (let d=1;edge[0].length&&edge[1].length;d++) {
    const k=edge[0].length<=edge[1].length?0:1,next=[];
    for (const s of edge[k]) for (const t of ways(s,wall,over)) { const n=name(t); if (seen[k].has(n)) continue; seen[k].set(n,1); if (seen[1-k].has(n)) return d; next.push(t); }
    if (seen[0].size+seen[1].size>cap) return null;
    edge[k]=next;
  }
  return Infinity;
}
const R=globalThis.Roundblock||(load(__dirname,{level:0}),globalThis.Roundblock);
const lay=i=>{ const p=R.places[i],[hx,hy]=p.hinge,a=p.turn; return [hx+3.5,hy+3.5,Math.round(-Math.sin(a)),Math.round(Math.cos(a))]; };
const walls=layout=>new Set(layout.hedges.flatMap(h=>R.streets[h].cells.map(c=>(c%7+.5)+","+(Math.floor(c/7)+.5))));
for (const [level,seed] of [[0,42],[0,7],[1,42],[2,42],[3,42]]) {
  const {result}=load(__dirname,{seed,level}),rig=rigOf(result),wall=walls(result.layout);
  let s=rig.start; for (const id of rig.solution) {
    const m=rig.moves(s).find(m=>m.id===id); assert(m,"step "+id+" is legal");
    assert(ways(s.map(lay),wall,true).some(t=>name(t)===name(m.to.map(lay))),"the second model also allows "+id); s=m.to;
  }
  assert(rig.won(s) && name(s.map(lay))===name(goal)); assert(!rig.won(rig.start));
  if (level===0) assert.equal(fewest(rig.start.map(lay),wall),rig.solution.length);
  say("level "+level+" seed "+seed+": "+rig.solution.length+" moves replayed in both models"+(level?"":" and proved shortest"));
}
{ // A case that must fail: without going straight over a crossing no petal ever changes block.
  const {result}=load(__dirname,{seed:42,level:0});
  assert.equal(fewest(result.layout.start.map(lay),walls(result.layout),{over:false}),Infinity); say("with the straight way over shut, the start cannot be solved");
}
