// node lab/shape-snake/test_motion.js [samples per move, default 120]
// Replays SnakeMotion.pose with separate collision code: full 3D separating
// axes between every two cubes, plus a check that the cord line holds.
"use strict";
const fs=require("fs"), path=require("path"), assert=require("assert");
require("./snake-motion.js");
const M=globalThis.SnakeMotion, N=+process.argv[2]||120, LIMIT=2e-3;

const col=(R,i)=>[R[i],R[i+3],R[i+6]], dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
function penetration(A,B) {        // >0 if two unit cubes overlap
  const d=[B.t[0]-A.t[0],B.t[1]-A.t[1],B.t[2]-A.t[2]];
  if (dot(d,d)>3.0001) return -1;
  const a=[0,1,2].map(i=>col(A.R,i)), b=[0,1,2].map(i=>col(B.R,i)), axes=[...a,...b];
  for (const u of a) for (const v of b) {
    const c=[u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]], n=Math.hypot(...c);
    if (n>1e-6) axes.push(c.map(x=>x/n));
  }
  let least=Infinity;
  for (const x of axes) {
    let r=0; for (const v of a) r+=Math.abs(dot(x,v)); for (const v of b) r+=Math.abs(dot(x,v));
    least=Math.min(least,r/2-Math.abs(dot(x,d)));
    if (least<0) return least;
  }
  return least;
}
// Returns null or a description of the first fault.
function replay(entry,moves,samples=N) {
  const n=entry.turns.length, out=entry.brick.slice(1).map((p,i)=>p.map((v,k)=>v-entry.brick[i][k]));
  const turn=(R,v)=>[0,3,6].map(i=>R[i]*v[0]+R[i+1]*v[1]+R[i+2]*v[2]);
  const expect=(list,cells)=>list.every((c,i)=>c.t.every((v,k)=>Math.abs(v-cells[i][k])<1e-9));
  if (!expect(M.pose(entry,moves,0,0),entry.brick)) return "start";
  let last=null, worst=0;
  for (let s=0;s<moves.length;s++) for (let q=0;q<=samples;q++) {
    const pose=M.pose(entry,moves,s,q/samples), m=moves[s];
    if (last) for (let i=0;i<n;i++) {        // no jumps between samples
      const jump=Math.hypot(...pose[i].t.map((v,k)=>v-last[i].t[k]));
      if (jump>Math.max(0.5,180/samples)||q===0&&jump>1e-9) return `jump at ${s}`;
      if (q===0&&pose[i].R.some((v,k)=>Math.abs(v-last[i].R[k])>1e-9)) return `twist jump at ${s}`;
    }
    last=pose;
    for (const c of pose) for (let i=0;i<3;i++) for (let j=0;j<3;j++)
      if (Math.abs(dot(col(c.R,i),col(c.R,j))-(i===j))>1e-9) return `not rigid at ${s}`;
    for (let i=0;i+1<n;i++) {                // cord leaves and enters in one line
      const a=turn(pose[i].R,out[i]), b=turn(pose[i+1].R,out[i]);
      const d=pose[i+1].t.map((v,k)=>v-pose[i].t[k]), gap=dot(d,a);
      if (Math.hypot(...a.map((v,k)=>v-b[k]))>1e-9||Math.hypot(...d.map((v,k)=>v-gap*a[k]))>1e-9) return `cord bent at ${s}`;
      const allow=m.type==="swivel"&&m.joint===i?m.s:0;
      if (gap<1-1e-9||gap>1+allow+1e-9) return `cord stretched at ${s}`;
    }
    for (let i=0;i<n;i++) for (let j=i+1;j<n;j++) {
      const p=penetration(pose[i],pose[j]); worst=Math.max(worst,p);
      if (p>LIMIT) return `cubes ${i} and ${j} collide in move ${s}`;
    }
  }
  if (!expect(M.pose(entry,moves,moves.length),entry.target)) return "finish";
  replay.worst=Math.max(replay.worst,worst);
  return null;
}
replay.worst=0;

// A string found with pair_probe.cpp (joint search of the heart and the brick).
const own={id:"probe",...{"turns":"ECCCCCCCSCCCCCSCCCCCCCCCCCCCCCCCCCCE","target":[[1,0,3],[1,0,2],[2,0,2],[2,1,2],[3,1,2],[3,1,3],[2,1,3],[2,0,3],[3,0,3],[4,0,3],[4,0,4],[3,0,4],[3,1,4],[4,1,4],[4,1,3],[4,1,2],[4,0,2],[3,0,2],[3,0,1],[3,1,1],[2,1,1],[2,1,0],[2,0,0],[2,0,1],[1,0,1],[1,1,1],[1,1,2],[0,1,2],[0,0,2],[0,0,3],[0,1,3],[1,1,3],[1,1,4],[1,0,4],[0,0,4],[0,1,4]],"brick":[[3,1,0],[2,1,0],[2,0,0],[3,0,0],[3,0,1],[2,0,1],[2,0,2],[3,0,2],[3,1,2],[3,2,2],[2,2,2],[2,1,2],[1,1,2],[1,1,1],[2,1,1],[3,1,1],[3,2,1],[3,2,0],[2,2,0],[2,2,1],[1,2,1],[1,2,0],[0,2,0],[0,1,0],[1,1,0],[1,0,0],[0,0,0],[0,0,1],[1,0,1],[1,0,2],[0,0,2],[0,1,2],[0,1,1],[0,2,1],[0,2,2],[1,2,2]]}};
const file=path.join(__dirname,"catalog.json");
let list=fs.existsSync(file)?JSON.parse(fs.readFileSync(file,"utf8")):[];
if (!Array.isArray(list)) list=list.entries||list.snakes||Object.values(list);
list=[own,...list.filter(e=>e&&e.turns&&e.brick&&e.target)];

for (const e of list) for (const via of ["short","flat"]) {
  const r=M.analyse(e,{via});
  if (!r.moves) { console.log(`${e.id} ${via}: ${r.state} (brick ${r.brick}, target ${r.target})`); assert(e!==own); continue; }
  assert.strictEqual(r.stretch,1);
  assert(r.openMoves>=r.least.open&&r.closeMoves>=r.least.close);
  assert(M.verify(e,r.moves).ok);
  assert.strictEqual(replay(e,r.moves),null);
  const pulls=r.moves.filter(m=>m.s).length;
  console.log(`${e.id} ${via}: open ${r.openMoves} (min to that fold ${r.least.open}), close ${r.closeMoves} (min ${r.least.close}), ${pulls} need a pull of 1`);
  if (e===own) {
    // Bad moves: take away one needed pull, or swivel a buried joint.
    const i=r.moves.findIndex(m=>m.s), bad=r.moves.map((m,k)=>k===i?{...m,s:0}:m);
    assert.deepStrictEqual(M.verify(e,bad).step,i);
    assert.match(String(replay(e,bad)),new RegExp(`collide in move ${i}$`));
    const j=[...Array(35).keys()].find(j=>j>10&&M.stretch(e.brick,j,1,1)<0);
    const buried=[{type:"swivel",phase:"open",joint:j,k:1,s:1,side:"end"},...r.moves];
    assert.strictEqual(M.verify(e,buried).step,0);
    assert.match(String(replay(e,buried)),/collide in move 0$/);
    console.log("  rejected a missing pull and a buried joint, by both checkers");
  }
}
// The fast planner test and the slow 3D test agree on single moves.
{
  const moves=M.plan(own), seen=[0,0];
  for (let s=0;s<moves.length;s+=3) {
    const cells=M.pose(own,moves,s).map(c=>c.t);
    const mid=cells[18], p=cells.map(v=>v.map((x,k)=>x-mid[k])), e={turns:own.turns,brick:p,target:p};
    for (let j=1;j<35;j+=2) for (const k of [1,-1,2]) for (const pull of [0,1]) {
      const fast=M.stretch(p,j,k,pull,0,pull)===pull;
      const m=[{type:"swivel",joint:j,k,s:pull,side:"end"}];
      const slow=!/collide/.test(String(replay(e,m,90)));
      assert.strictEqual(fast,slow,`disagree: step ${s} joint ${j} k ${k} pull ${pull}`);
      seen[+fast]++;
    }
  }
  console.log(`single moves: ${seen[1]} legal and ${seen[0]} illegal, both checkers agree`);
}
// No pull at all: list every fold reachable from the heart or the brick.
{
  const flat=M.runs(own.turns).map(()=>0);
  for (const round of [0,0.1]) {
    const r=M.unfold(own.turns,own.brick,flat,{max:0,round,width:1e9,depth:200});
    assert.strictEqual(r.state,"locked"); assert.strictEqual(r.seen,1);
  }
  assert.throws(()=>M.plan(own,{max:0}),/Locked/);
  console.log("with no pull the brick is locked, sharp or rounded 0.1");
}
console.log(`deepest overlap seen ${replay.worst.toExponential(1)} cube`);
