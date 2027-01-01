// Run with node test_breakwater_levels.js. No disk output or network.
"use strict";
const assert=require("node:assert/strict");
for (const file of ["geometry","core","breakwater"]) require("./docs/"+file+".js");
const E=PuzzleLab.engines.breakwater;
const levels=[0,1,2,3];

// Independently build the forward graph using just the player controls.
// A predecessor can play into the goal even if the reverse move is illegal.
// First enumerate connected boards with the Free rule to avoid losing them.
const distances=new Map();
function shortest(goal,n,guard) {
  const key=goal+guard;
  if (distances.has(key)) return distances.get(key);
  const incoming=new Map([[goal,[]]]);
  for (const id of incoming.keys()) {
    const open=E.frame(id,n,false).legal;
    const legal=guard?E.frame(id,n,true).legal:open;
    for (const [x,y] of open) {
      const next=E.flip(id,n,x,y);
      if (!incoming.has(next)) incoming.set(next,[]);
      if (legal.some(([a,b])=>x===a && y===b)) incoming.get(next).push(id);
    }
  }
  const scores=new Map([[goal,0]]);
  for (const [id,d] of scores) {
    for (const prev of incoming.get(id)) if (!scores.has(prev)) scores.set(prev,d+1);
  }
  distances.set(key,scores);
  return scores;
}

// For the large boards, use vertical domino crossings along each horizontal
// grid boundary. Every flip changes two adjacent crossings by the same sign.
// The net signed flips at each square therefore have a unique solution.
// A route of the sum of their absolute values cannot be beaten.
function lowerBound({start,goal,n}) {
  let bound=0;
  for (let y=0;y<n-1;y++) {
    let last=0;
    for (let x=0;x<n;x++) {
      const i=x+y*n;
      last=Number(goal[i]==="V")-Number(start[i]==="V")-last;
      bound+=Math.abs(last);
    }
    assert.equal(last,0);
  }
  return bound;
}

function verify(r,guard) {
  const {layout,path,difficulty}=r;
  const {n,start,goal}=layout;
  assert.deepEqual(difficulty,{value:path.length,unit:"flips",metric:"Shortest solution"});
  let id=start;
  for (const [x,y] of path) {
    assert.ok(E.frame(id,n,guard).legal.some(([a,b])=>a===x && b===y));
    id=E.flip(id,n,x,y);
  }
  assert.equal(id,goal);
  assert.ok(E.frame(id,n,guard).open.length);
  if (n<=7) {
    const scores=shortest(goal,n,guard);
    assert.equal(path.length,scores.get(start));
    assert.equal(r.secondary[0],scores.size);
  } else assert.equal(path.length,lowerBound(layout));
}

const observed=levels.map(()=>new Set()), starts=levels.map(()=>new Set());
const defaults=E.defaults(1,1);
const goalPatterns=new Set();
assert.equal(defaults.board,"7 × 7");
for (let seed=0;seed<64;seed++) {
  const results=levels.map(level=>{
    assert.deepEqual(E.defaults(level,1),defaults);
    const r=E.build(defaults,level,seed);
    verify(r,true);
    goalPatterns.add(r.layout.goal);
    assert.equal(r.secondary[0],2442);
    observed[level].add(r.path.length);
    starts[level].add(r.layout.start);
    return r;
  });
  const lengths=results.map(r=>r.path.length);
  for (const [level,r] of results.entries()) {
    assert.equal(r.layout.goal,results[0].layout.goal);
    assert.deepEqual(r.levelCounts,lengths);
    assert.equal(r.difficultyNote,"");
    if (level) assert.ok(lengths[level-1]<lengths[level]);
  }
}
const bands=observed.map(s=>[Math.min(...s),Math.max(...s)]);
assert.ok(goalPatterns.size>=2);
assert.deepEqual(bands,[[2,5],[6,10],[11,14],[15,19]]);
assert.ok(starts.every(s=>s.size>=10));
console.log("Breakwater 7 × 7 shortest flips over 64 seeds",bands,"distinct starts",starts.map(s=>s.size));

// A seed chooses the same goal orientation for all levels and both rules.
// Seed 3 turns the diagrams by a quarter turn relative to seed 0.
// Check each advertised cap, including fallback routes for narrow filters.
for (const n of [5,7,9,11,13]) for (const targetExits of ["One","Two"]) {
  const goals=new Set();
  const farGoals=new Set();
  for (const rule of ["Protected","Free"]) {
    const p={...defaults,board:n+" × "+n,targetExits,rule};
    const guard=rule==="Protected";
    const cap=E.limits(p).maximum.max;
    const far=E.build({...p,minimum:cap,maximum:cap},3,0);
    farGoals.add(far.layout.goal);
    verify(far,guard);
    assert.equal(far.path.length,cap);
    assert.ok(far.difficultyNote);
    assert.equal(E.frame(far.layout.goal,n,guard).open.length,targetExits==="One"?1:2);
    if (n<=7) assert.equal(Math.max(...shortest(far.layout.goal,n,guard).values()),cap);
    const counts=levels.map(level=>{
      const r=E.build(p,level,3);
      verify(r,guard);
      goals.add(r.layout.goal);
      return r.path.length;
    });
    for (const level of [1,2,3]) assert.ok(counts[level]>counts[level-1]);
  }
  assert.equal(goals.size,1);
  assert.equal(farGoals.size,1);
  assert.notEqual([...goals][0],[...farGoals][0]);
}
for (const rule of ["Protected","Free"]) {
  const p={...defaults,board:"Turn the Tide",rule};
  const ref=E.build(p,1,42);
  verify(ref,rule==="Protected");
  assert.equal(ref.path.length,rule==="Protected"?8:6);
  assert.deepEqual(E.build(p,3,111).layout,ref.layout);
}
for (const maximum of [5,6,7,8]) {
  const requested={...defaults,minimum:5,maximum};
  const lengths=levels.map(level=>{
    const r=E.build(requested,level,1);
    assert.equal(Boolean(r.difficultyNote),maximum<8);
    return r.path.length;
  });
  assert.deepEqual([...new Set(lengths)],Array.from({length:maximum-4},(_,i)=>5+i));
}
assert.throws(()=>E.build({...defaults,minimum:8,maximum:7},1,42),/Minimum flips/);
assert.throws(()=>E.build({...defaults,minimum:20},1,42),/up to 19 flips/);
const standard=PuzzleLab.generate("breakwater",2,1,42,{},"none");
const otherFit=PuzzleLab.generate("breakwater",2,0,42,{pitch:28,post:70,gap:0.6,rise:16},"none");
assert.deepEqual(otherFit.layout,standard.layout);
assert.deepEqual(otherFit.path,standard.path);
console.log("Rotated goal diagrams, directed shortest paths, certified large boards and range limits passed.");
