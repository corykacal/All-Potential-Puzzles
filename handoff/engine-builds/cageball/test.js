// Tests for CAGEBALL. Plain Node: node lab/engine/cageball/test.js
// The second solver is written from the rules in README.md: chunks are points that
// fall until nothing moves. It shares no code with the solver in cageball.js.
"use strict";
const assert=require("node:assert/strict"),{load,rigOf}=require("../load.js");
const C=()=>globalThis.PuzzleCheck,t0=Date.now();
const places=["000","100","010","110","001","101","011","111","200"],sides={"+x":[1,0,0],"-x":[-1,0,0],"+y":[0,1,0],"-y":[0,-1,0],"+z":[0,0,1],"-z":[0,0,-1]};
function fall(where,side) { // where: place -> chunk number. Null when nothing moves.
  const w=new Map(where),d=sides[side]; let moved=true,any=false;
  while (moved) { moved=false; for (const [place,chunk] of [...w]) {
    const to=[...place].map((c,i)=>+c+d[i]).join("");
    if (!places.includes(to) || w.has(to)) continue;
    w.delete(place); w.set(to,chunk); moved=any=true;
  } }
  return any?w:null;
}
const name=w=>places.map(p=>w.has(p)?w.get(p):"-").join(""),ball="01234567-";
const open=state=>new Map(state.flatMap((c,i)=>c<0?[]:[[places[i],c]]));
// Every arrangement that falling can reach from a first one, and the fewest tips back to it.
function survey(state) {
  const all=[open(state)],ids=new Map([[name(all[0]),0]]),back=[[]];
  for (let i=0;i<all.length;i++) for (const s in sides) {
    const w=fall(all[i],s); if (!w) continue;
    const k=name(w); let j=ids.get(k); if (j===undefined) { ids.set(k,j=all.length); all.push(w); back.push([]); }
    back[j].push(i);
  }
  const home=all.map(()=>-1),queue=[0]; home[0]=0;
  for (const j of queue) for (const i of back[j]) if (home[i]<0) { home[i]=home[j]+1; queue.push(i); }
  return {ids,home};
}
const good=survey([0,1,2,3,4,5,6,7,-1]),sum=good.home.reduce((a,b)=>a+b,0);
assert.equal(good.ids.size,22680); assert(good.home.every(n=>n>=0),"there is a way home from every arrangement");
assert.equal(Math.max(...good.home),20); assert.equal((sum/22680).toFixed(1),"14.1");

let cases=0;
for (const [level,seed] of [[0,1],[1,42],[2,7],[3,3],[3,99]]) {
  const {result:r}=load(__dirname,{level,seed}),rig=rigOf(r),start=r.layout.start;
  assert.equal(good.home[good.ids.get(name(open(start)))],r.metric[0],"both solvers agree on level "+level+" seed "+seed);
  assert.deepEqual([r.count,r.far,r.average.toFixed(1)],[22680,20,"14.1"],"both solvers count the same arrangements");
  let w=open(start); for (const id of rig.solution) { w=fall(w,id); assert(w,"a tip in the solution moves something"); }
  assert.equal(name(w),ball,"the solution makes the ball");
  w=open([0,1,2,3,4,5,6,7,-1]); for (const id of r.mix) w=fall(w,id); assert.equal(name(w),name(open(start)),"the setup tips lead to the start");
  let s=rig.start; for (const id of rig.solution) s=rig.moves(s).find(m=>m.id===id).to; assert(rig.won(s));
  cases++;
}
// Must fail: two chunks swapped. Half of all arrangements can never be put right, so build it solved.
assert(!survey([1,0,2,3,4,5,6,7,-1]).ids.has(ball),"two swapped chunks can never be put right");
// Real meshes at the loosest gap. Chunk 1 is half-way between two cells with its neighbours packed round it.
// Some leans must fit, or it would jam, and a chunk pushed 2 mm into the floor must not.
const r=globalThis.PuzzleLab.engines.cageball.build({tips:6,clearance:.55},0,1),p=globalThis.CageballMesh.pitch(.55);
const world=rigOf(r).built().map(C().world),one=world.find(q=>q.name==="Chunk 1"),near=world.filter(q=>["Cage","Chunk 3","Chunk 4","Chunk 5","Chunk 6"].includes(q.name));
const rand=globalThis.PuzzleLab.random(5),u=()=>rand(100001)/50000-1,fits=pose=>near.every(q=>!C().overlap(q,one,pose,{tol:.05}));
let free=0,most=0;
for (let k=0;k<72;k++) {
  const lean=k%12*.5,pose={rotate:lean*Math.PI/180,axis:[u(),u(),u()],pivot:[p/2,p/2,p/2],dx:p/2,dy:.7*u(),dz:.7*u()};
  if (fits(pose)) { free++; most=Math.max(most,lean); }
}
assert(free>0,"a chunk half-way across has room to move"); assert(!fits({dx:p/2,dz:-2}),"the floor holds a chunk half-way across");
console.log("ok  22680 arrangements counted twice, "+cases+" puzzles solved twice, one impossible ball refused, "+free+" of 72 leaning poses half-way across fit, the most "+most+" degrees, "+(Date.now()-t0)+" ms");
