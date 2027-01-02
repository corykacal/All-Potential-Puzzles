// Tests for Deadlock. The second solver works from drawings of the plates: it lifts a
// copy of each plate as unit cubes in space and floods over single steps, not slides.
//   node lab/engine/deadlock/test.js
"use strict";
const assert=require("node:assert"),{load,rigOf}=require("../load.js"),{engine}=load(__dirname,{level:0});
const D=globalThis.Deadlock,M=globalThis.DeadlockMesh,N=9;
let count=0; const ok=(v,t)=>{ count++; assert.ok(v,t); };

// ---- a second model, in space ----------------------------------------------
// A plate is a set of unit cubes. Red stands in the plane y=0, Blue in x=0, z is up.
// turn: quarter turns to the left, seen from the plate's printed top.
function cubes(rows,turn,plane) {
  return rows.flatMap((r,j)=>[...r].flatMap((c,i)=>{
    if (c!=="#") return [];
    let u=i-4,v=4-j; for (let k=0;k<turn;k++) [u,v]=[-v,u];
    return [plane==="red"?[u,0,v]:[0,u,v]];
  }));
}
function space(pair,turnA,turnB) {
  const red=cubes(pair.A,turnA,"red"),code=(x,y,z)=>((x+40)*100+y+40)*100+z+40,blue=new Set(cubes(pair.B,turnB,"blue").map(c=>code(...c))),memo=new Map();
  const clash=([a,b,c])=>{ const k=code(a,b,c); if (!memo.has(k)) memo.set(k,red.some(([x,y,z])=>x+a===0 && blue.has(code(0,y+b,z+c)))); return memo.get(k); };
  return {clash,away:m=>Math.abs(m[0])>4||Math.abs(m[1])>4||Math.abs(m[2])>8};
}
// Slides counted as turns of direction: cost 1 for a new direction, 0 to keep going.
function fewest(S,from) {
  const best=new Map(),heads=[[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]];
  let now=[[from,-1]],cost=0; best.set(from.join()+":-1",0);
  while (now.length) {
    const next=[];
    for (let i=0;i<now.length;i++) {
      const [m,h]=now[i]; if (S.away(m)) return cost;
      heads.forEach((d,k)=>{ const t=m.map((x,j)=>x+d[j]); if (S.clash(t)) return; const key=t.join()+":"+k; if (best.has(key)) return; if (k===h) { best.set(key,cost); now.push([t,k]); } else next.push([t,k]); });
    }
    cost++; now=[]; for (const [t,k] of next) { const key=t.join()+":"+k; if (!best.has(key)) { best.set(key,cost); now.push([t,k]); } }
  }
  return Infinity;
}
const shift=([q,r,s])=>[-(q-4),r-4,s];

for (const [i,pair] of D.library.entries()) {
  for (const [k,l] of D.locks(pair).entries()) {
    const S=space(pair,l.L.turnA,l.L.turnB);
    ok(!S.clash(shift(l.start)),"pair "+i+" lock "+k+" starts in a clash");
    ok(fewest(S,shift(l.start))===l.deep,"pair "+i+" lock "+k+": the second solver disagrees");
  }
  // Turning a plate over mirrors the lock, so the count stays.
  const over=rows=>rows.map(r=>[...r].reverse().join("")),a=D.locks(pair)[0].deep;
  ok(D.locks({...pair,A:over(pair.A)})[0].deep===a,"a plate turned over should give a mirrored lock");
}
// Replays.
for (const level of [0,1]) for (const seed of [42,0,7]) {
  const {result}=load(__dirname,{level,seed}),rig=rigOf(result); let s=rig.start;
  for (const id of rig.solution) { const m=rig.moves(s).find(m=>m.id===id); ok(m,"step "+id+" is not legal"); s=m.to; }
  ok(rig.won(s),"the solution does not free the plates"); ok(rig.solution.length===result.difficulty.value,"the solution is not the shortest");
}
// Must fail: a closed ring round a closed ring never comes apart.
const ring=[".........",".........","..#####..","..#...#..","..#...#..","..#...#..","..#####..",".........","........."];
ok(!space({A:ring,B:ring},0,0).clash(shift([3,3,2])),"the linked rings must fit");
ok(fewest(space({A:ring,B:ring},0,0),shift([3,3,2]))===Infinity,"two linked rings must stay linked");
ok(!D.distances(D.lock({A:ring,B:ring},0,0)).D.has(D.key([3,3,2])),"the first solver must agree");
console.log("deadlock: "+count+" checks passed");
