// node test_slider_clearance.js
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","core","sliders"]) require("./docs/"+name+".js");
const {hasSealedColumn,solve}=PuzzleLab.engines.sliders;

// Both orders use seven cells in a column of eight. Only the second order
// can leave the fourth cell empty without a pair of bars passing each other.
const trapped={bars:[["x",3,2],["y",2,2],["y",2,2],["y",2,3]],start:[0,0,2,4]};
const free={bars:[["x",3,2],["y",2,3],["y",2,2],["y",2,2]],start:[0,0,3,5]};
assert.equal(hasSealedColumn(8,trapped.bars,trapped.start),true);
assert.equal(solve(8,trapped),undefined);
assert.equal(hasSealedColumn(8,free.bars,free.start),false);
assert.equal(solve(8,free).length,8);
// A starts beyond the sealed column and has a clear path to the rim.
const behind={...trapped,start:[3,0,2,4]};
assert.equal(hasSealedColumn(8,behind.bars,behind.start),false);
assert.equal(solve(8,behind).length,3);

// Independently try every legal single-cell slide in an isolated column.
// Record every row that can ever be empty, without assuming a split.
function reachableGaps(n,lengths,start) {
  const queue=[start], seen=new Set([start.join("")]);
  const full=(1<<n)-1;
  let gaps=0;
  for (const positions of queue) {
    const bits=positions.map((x,i)=>((1<<lengths[i])-1)<<x);
    const occupied=bits.reduce((a,b)=>a|b,0);
    gaps|=full^occupied;
    for (let i=0;i<bits.length;i++) for (const d of [-1,1]) {
      const moved=d<0?bits[i]>>1:bits[i]<<1;
      if ((d<0 && !positions[i]) || (moved&~full) || (moved&(occupied^bits[i]))) continue;
      const next=positions.slice();
      next[i]+=d;
      const key=next.join("");
      if (!seen.has(key)) {seen.add(key); queue.push(next);}
    }
  }
  return gaps;
}

let checks=0;
function place(n,first=0,lengths=[],positions=[]) {
  const gaps=reachableGaps(n,lengths,positions);
  // Sampling may place vertical bars in any order. Supply them bottom first.
  const bars=[["x",0,2],...lengths.map(len=>["y",n-1,len]).reverse()];
  const start=[0,...positions.slice().reverse()];
  for (let row=0;row<n;row++) {
    bars[0][1]=row;
    assert.equal(hasSealedColumn(n,bars,start),!(gaps&(1<<row)));
    checks++;
  }
  for (let t=first;t<n;t++) for (let len=2;len<=4 && t+len<=n;len++)
    place(n,t+len,[...lengths,len],[...positions,t]);
}
for (let n=4;n<=9;n++) place(n);

// Freeze a pre-change wide Expert recipe from a batch containing jams.
const r=PuzzleLab.generate("sliders",3,1,42,{side:7,count:17,long:3,blocked:3},"none");
assert.equal(r.diagrams[0],["MMOGLL.","IIOGHH.","PPBG...","AABF.DC","NN.FEDC","JJ.FE.K","..QQE.K"].join("\n"));
assert.equal(r.path.map(([id,d])=>id+d[0]).join(" "),"Bd Bd Ar Cu Cu Dd Ql Fd Ar Ar Ar Ar");
console.log("Sliders clearance passed",checks,"column and row checks plus seed replay.");
