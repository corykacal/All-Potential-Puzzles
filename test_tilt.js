// node test_tilt.js. Compare with forward search on physical runs.
"use strict";
const assert=require("node:assert/strict");
for (const file of ["geometry","core","tilt-mesh","tilt","options"]) require("./docs/"+file);
// Pin the entire version 1 catalog, including saved links without a layout.
const tilt=PuzzleLab.engines.tilt.legacy;
const generate=(family,level,size,seed,p={},mark="none")=>
  PuzzleLab.generate(family,level,size,seed,p,mark,undefined,true);
const base=generate("tilt",1,1,42,{},"none"), {rooms,goal}=base.layout;

// Find maximal runs by splitting rows and columns at walls. A tilt picks
// one of the two ends, including when the puck is already blocked.
const stops=rooms.map(rows=>{
  const result={};
  for (const vertical of [true,false]) for (let i=0;i<5;i++) {
    const indices=Array.from({length:5},(_,j)=>vertical?5*j+i:5*i+j);
    const lane=indices.map(k=>rows[Math.floor(k/5)][k%5]).join("");
    for (const m of lane.matchAll(/\.+/g)) {
      const run=indices.slice(m.index,m.index+m[0].length);
      const [a,b]=vertical?"UD":"LR";
      for (const k of run) Object.assign(result[k]??={},{[a]:run[0],[b]:run.at(-1)});
    }
  }
  return result;
});
function move(pos,d) {
  return pos.map((cell,i)=>stops[i][cell][d]);
}
function search(start) {
  const first={pos:start,d:0,count:1};
  const seen=new Map([[start.join(),first]]);
  for (const from of seen.values()) for (const d of "DLRU") {
    const pos=move(from.pos,d), key=pos.join(), old=seen.get(key);
    if (!old) seen.set(key,{pos,d:from.d+1,count:from.count});
    else if (old.d===from.d+1) old.count+=from.count;
  }
  return seen;
}

// Every error from a generated start stays in this set. Check a way
// out from all 1,630 states, including positions with some rings covered.
const reachable=search(goal), counts=new Map();
assert.equal(reachable.size,1630);
for (const {pos} of reachable.values()) {
  for (const d of "LRUD") assert.deepEqual(tilt.slide(pos,d),move(pos,d));
  const path=tilt.solve(pos);
  assert.deepEqual(path.reduce(move,pos),goal);
  if (pos.some((x,i)=>x===goal[i]) || path.length<4 || path.length>18) continue;
  counts.set(path.length,(counts.get(path.length)||0)+1);
}
assert.equal([...counts.values()].reduce((a,b)=>a+b),985);
assert.throws(()=>tilt.solve([0,0,0,0]),/settled/);
assert.throws(()=>generate("tilt",1,1,0,{tilts:4,routes:"2"}),/available route/);
assert.throws(()=>generate("tilt",1,1,0,{tilts:19}),/Shortest solution/);
for (const [level,d] of [4,8,12,18].entries())
  assert.equal(generate("tilt",level,1,42,{},"none").difficulty.value,d);

let checked=0;
for (let tilts=4;tilts<=18;tilts++) {
  const editor=PuzzleOptions.editor(tilt,1,1,42,{tilts});
  for (const routes of editor.options.routes) {
    const p={tilts,routes};
    const seed=tilt.nextSeed(p,42,42);
    const a=generate("tilt",1,1,42,p,"none"), b=generate("tilt",1,1,seed,p,"none");
    assert.notDeepEqual(a.layout.start,b.layout.start);
    assert.deepEqual(generate("tilt",1,1,seed,b.recipe.params,"none").recipe,b.recipe);
    for (const r of [a,b]) {
      const {start}=r.layout, seen=search(start), end=seen.get(goal.join());
      assert.ok(start.every((p,i)=>p!==goal[i]));
      assert.equal(seen.size,reachable.size);
      assert.equal(end.d,tilts);
      assert.equal(end.count,r.secondary[0]);
      if (routes!=="Any") assert.equal(end.count,Number(routes));
      const times=goal.map((_,skip)=>Array.from(seen.values()).find(
        s=>goal.every((x,i)=>i===skip || s.pos[i]===x)).d);
      assert.equal(r.trio,Math.max(...times));
      if (tilts===18) assert.ok(r.trio<tilts);
      assert.deepEqual(r.path.reduce(move,start),goal);
      assert.equal(r.path.length,tilts);
      checked++;
    }
  }
}
console.log("Tilt",reachable.size,"recoverable states, 985 starts,",checked,"forward route and omission checks.");
