// node test_ferry_levels.js — independent unit-slide checks for both Ferry rules.
"use strict";
const assert=require("node:assert/strict");
for(const name of ["geometry","core","ferry","corners","forms","options"]) require("./docs/"+name+".js");
const key=PuzzleLab.engines.ferry, gap=PuzzleCorners, lid=PuzzleForms.engine("ferry","gate");

// Work directly from the printed arrangement. For key boards, lift P by
// starting with just the sliders. Try each whole piece in every direction,
// without the generators' type encoding, reverse search or sample limits.
function shortest({packing,side:n=5,goal}) {
  const cells=mask=>Array.from({length:n*n},(_,i)=>i).filter(i=>Math.floor(mask/2**i)%2);
  const target=cells(goal),start=packing.map(cells);
  const id=rows=>rows.map(row=>row.join(",")).sort().join("|");
  const seen=new Set([id(start)]),queue=[[start,0]];
  for(const [rows,d] of queue) {
    const grid=Array(n*n).fill(-1);
    rows.forEach((row,k)=>row.forEach(i=>grid[i]=k));
    if(target.every(i=>grid[i]===-1)) return d;
    for(const [k,row] of rows.entries()) for(const shift of [1,-1,n,-n]) {
      const moved=row.map(i=>i+shift);
      if(moved.some((i,j)=>i<0 || i>=n*n || Math.abs(i%n-row[j]%n)>1 ||
          (grid[i]!==-1 && grid[i]!==k))) continue;
      const next=rows.slice();
      next[k]=moved;
      const code=id(next);
      if(!seen.has(code)) { seen.add(code); queue.push([next,d+1]); }
    }
  }
  throw Error("The target is unreachable.");
}

const levels=[0,1,2,3];
function series(engine,seed,settings={},verify=false) {
  const scores=levels.map(level=>{
    for(const size of [0,1,2]) assert.deepEqual(engine.defaults(level,size),engine.defaults(0,size));
    const params={...engine.defaults(level,1),...settings};
    const result=engine.build(params,level,seed);
    const {difficulty,path,metric}=result;
    assert.deepEqual(difficulty,{value:path.length,unit:"slides",metric:"Shortest solution"});
    assert.equal(metric[0],path.length);
    if(engine===gap && params.side===6 && params.count===20) {
      const lengths=result.layout.packing.map(mask=>mask.toString(2).replaceAll("0","").length);
      assert.deepEqual([1,2,3,4].map(k=>lengths.filter(n=>n===k).length),[9,8,2,1]);
    }
    if(engine===lid && params.kit!=="Generated") assert.equal(result.layout.goal,103);
    if(verify) assert.equal(shortest(result.layout),path.length);
    return path.length;
  });
  assert.ok(scores.every((value,i)=>!i || value>=scores[i-1]));
  return scores;
}

for(const engine of [gap,key,lid]) {
  for(const seed of [0,1,2,3,7,9,42,99,10101,314159,999999]) {
    const scores=series(engine,seed,{},[0,9,42,999999].includes(seed));
    assert.equal(new Set(scores).size,4);
    const pinned=series(engine,seed,{minimum:scores[1],maximum:scores[1]});
    assert.deepEqual(pinned,levels.map(()=>scores[1]));
  }
}
// Seed zero also provides the reserve batch for unusually sparse samples.
const scores=gap.distances({side:6,count:20},0,0);
assert.ok(scores.length>=4);
for(const kit of ["Bend","Beam","Generated"]) {
  const settings={kit,side:7,count:9};
  const scores=series(key,42,settings,true);
  assert.equal(new Set(scores).size,4);
}
for(const kit of ["Ferry","Bend","Beam"]) for(const packing of ["One","Any"]) {
  const settings={kit,packing};
  assert.equal(new Set(series(lid,42,settings,true)).size,4);
  const {options}=PuzzleOptions.editor(lid,1,1,42,settings);
  const starts=key.catalog(kit).filter(a=>a.goal===103 && (packing==="Any" || a.count===1));
  const distances=[...new Set(starts.map(a=>a.path.length))].sort((a,b)=>a-b);
  assert.deepEqual(options.minimum,distances);
  assert.deepEqual(options.maximum,distances);
}
// A constrained board may offer fewer than four verified distances.
const custom={side:4,count:6};
const offered=gap.distances(custom,0,0);
const used=series(gap,0,custom,true);
assert.equal(new Set(used).size,Math.min(4,offered.length));
assert.ok(used.every(d=>offered.includes(d)));
console.log("Ferry fixed-size levels, shortest paths and custom limits passed.");
