// Tests for CAGEBALL. Plain Node: node lab/engine/cageball/test.js
// The second solver is written from the rules in README.md: chunks are points that
// fall until nothing moves. It shares no code with the solver in cageball.js.
"use strict";
const assert=require("node:assert/strict"),{load,rigOf}=require("../load.js");
const C=()=>globalThis.PuzzleCheck,t0=Date.now();
const places=["000","100","010","110","001","101","011","111","200"],sides={"+x":[1,0,0],"-x":[-1,0,0],"+y":[0,1,0],"-y":[0,-1,0],"+z":[0,0,1],"-z":[0,0,-1]};
function shutSet(ids) { // "x01" joins 001 and 101, "y11" joins 101 and 111
  const s=new Set(); for (const [a,side,level] of ids) { const u=a==="x"?"0"+side+level:side+"0"+level,v=a==="x"?"1"+side+level:side+"1"+level; s.add(u+v); s.add(v+u); } return s;
}
function fall(where,side,shut) { // where: place -> chunk number
  const w=new Map(where),d=sides[side]; let moved=true,any=false;
  while (moved) { moved=false; for (const [place,chunk] of [...w]) {
    const to=[...place].map((c,i)=>+c+d[i]).join("");
    if (!places.includes(to) || w.has(to) || shut.has(place+to)) continue;
    if (to==="200" && place!=="100" || place==="200" && to!=="100") continue;
    w.delete(place); w.set(to,chunk); moved=any=true;
  } }
  return any?w:null;
}
const name=w=>places.map(p=>w.has(p)?w.get(p):"-").join(""),whole=w=>name(w)==="01234567-";
const open=state=>new Map(state.flatMap((c,i)=>c<0?[]:[[places[i],c]]));
function solve(state,ids,cap=1e6) { // fewest tips, or null when the ball can never be made
  const shut=shutSet(ids),first=open(state),seen=new Set([name(first)]); let now=[first],n=0;
  while (now.length) {
    if (now.some(whole)) return n;
    const next=[]; for (const w of now) for (const s in sides) { const u=fall(w,s,shut); if (u && !seen.has(name(u))) { seen.add(name(u)); next.push(u); } }
    now=next; n++; if (seen.size>cap) break;
  }
  return null;
}
let cases=0;
for (const [level,seed] of [[0,1],[1,42],[2,7],[3,3],[3,99]]) {
  const {result:r}=load(__dirname,{level,seed}),rig=rigOf(r),{shut,start}=r.layout;
  assert.equal(solve(start,shut),r.metric[0],"both solvers agree on level "+level+" seed "+seed);
  const ways=shutSet(shut); let w=open(start);
  for (const id of rig.solution) { w=fall(w,id,ways); assert(w,"a tip in the solution moves something"); }
  assert(whole(w),"the solution makes the ball");
  w=open([0,1,2,3,4,5,6,7,-1]); for (const id of r.mix) w=fall(w,id,ways); assert.equal(name(w),name(open(start)),"the setup tips lead to the start");
  let s=rig.start; for (const id of rig.solution) s=rig.moves(s).find(m=>m.id===id).to; assert(rig.won(s));
  cases++;
}
// Must fail: two chunks swapped. Half of all arrangements can never be put right, so build it solved.
assert.equal(solve([1,0,2,3,4,5,6,7,-1],[]),null,"two swapped chunks can never be put right");
// Loose chunks. Chunk 1 stands in cell 0, the cell beside it is empty, the rest are packed round it.
// Random leans and shifts on the real meshes: an open way lets it through, a rib never does, whatever the lean.
function lean(ids,far) {
  const r=globalThis.PuzzleLab.engines.cageball.build({ribs:0,tips:6,clearance:.55},0,1),M=globalThis.CageballMesh,G=globalThis.PuzzleGeometry,p=M.pitch(.55);
  const mesh=M.cage(.55,ids.map(id=>M.doors.find(d=>d.id===id))),cage={name:"Cage",v:mesh.v,f:mesh.f},goal=rigOf(r).built().map(C().world),one=goal.find(q=>q.name==="Chunk 1");
  const others=goal.filter(q=>["Chunk 3","Chunk 4","Chunk 5","Chunk 6"].includes(q.name)),rand=globalThis.PuzzleLab.random(5),u=()=>rand(100001)/50000-1;
  let free=0,most=0;
  for (let k=0;k<260;k++) {
    const axis=[u(),u(),u()],angle=(k%13)*.5*Math.PI/180,pose={rotate:angle,axis,pivot:[p/2,p/2,p/2],dx:far*p,dy:.9*u(),dz:.9*u()};
    if ([cage,...others].every(q=>!C().overlap(q,one,pose,{tol:.05}))) { free++; most=Math.max(most,angle*180/Math.PI); }
  }
  return {free,most};
}
const way=lean([],.5),rib=[.15,.3,.5].map(f=>lean(["x00"],f));
assert(way.free>0,"an open way lets a leaning chunk through"); assert(rib.every(q=>q.free===0),"no lean gets a chunk past a rib");
console.log("ok  "+cases+" puzzles solved twice, one impossible ball refused, loosest fit: a chunk half-way across can lean "+way.most.toFixed(1)+" degrees (6 was the most tried), ribs hold in "+3*260+" leaning tries, "+(Date.now()-t0)+" ms");
