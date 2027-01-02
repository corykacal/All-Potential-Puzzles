// Shared additive checks for Toggles. See research/spaces/row_trades.md.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","lettering","engrave","core","toggles"]) require("./docs/"+name+".js");
const engine=PuzzleLab.engines.toggles;
const weights=[[2,2,2,1,1,4],[2,2,2,3,3,0]];
const caps={Open:[12,12],Shell:[11,12],Restricted:[6,6]};
const positions=Array.from({length:64},(_,s)=>s);
const inward=s=>weights[0].map((_,i)=>(s>>i)&1);
const sum=xs=>xs.reduce((x,y)=>x+y,0);
function byEye(s,rule) {
  const pegs=inward(s), a=sum(pegs.slice(0,3)), b=sum(pegs.slice(3));
  if (a+b===0) return false;
  if (rule==="Shell") return a+b<6;
  if (rule==="Restricted" && a && b) return a===1 && b===1;
  return true;
}
function withinCaps(s,rule) {
  const pegs=inward(s);
  return weights.every((w,j)=>sum(w.map((x,i)=>x*pegs[i]))<=caps[rule][j]);
}

// A single cap accepting both full rows cannot reject both mixed triples.
// The pairs contribute the same total for *any* choice of weights.
const mixed=[0b001011,0b110100], full=[0b000111,0b111000];
const incidence=pair=>inward(pair[0]).map((x,i)=>x+inward(pair[1])[i]);
assert.deepEqual(incidence(mixed),incidence(full));
for (const s of full) assert.ok(byEye(s,"Restricted"));
for (const s of mixed) {
  assert.ok(!byEye(s,"Restricted"));
  for (const bit of [1,2,4,8,16,32]) if (s&bit) assert.ok(byEye(s^bit,"Restricted"));
}

for (const [rule,n,count] of [["Open",63,684],["Shell",62,648],["Restricted",23,36]]) {
  // Nonempty is a separate condition. The downward closed families
  // represented by the upper bounds all include the empty support.
  const passes=positions.map(s=>withinCaps(s,rule));
  assert.equal(passes[0],true);
  const legal=passes.map((pass,s)=>s!==0 && pass);
  assert.equal(legal.filter(Boolean).length,n);
  for (const s of positions) {
    assert.equal(legal[s],byEye(s,rule),rule+" visual check at "+s);
    assert.equal(legal[s],engine.legal(s,rule),rule+" solver check at "+s);
    if (!legal[s]) {
      assert.throws(()=>engine.solve(rule,42,s),/legal peg/);
      continue;
    }
    // Every accepted prefix can still finish in six, even if the player
    // chose an opening different from the saved solution.
    const hint=engine.solve(rule,42,s);
    let current=s;
    for (const i of hint.path) {
      assert.ok((current^full[1])&(1<<i),"Hint repeats an already turned tile");
      current^=1<<i;
      assert.ok(legal[current]);
    }
    assert.equal(current,full[1]);
  }
  // Every six-turn finish turns each tile once. Include invalid orders.
  let total=0, wins=0;
  function visit(s,left,ok) {
    if (!left) {
      assert.equal(s,full[1]);
      total++;
      if (ok) wins++;
      return;
    }
    for (let bit=1;bit<=left;bit*=2) if (left&bit)
      visit(s^bit,left^bit,ok && legal[s^bit]);
  }
  visit(full[0],63,true);
  assert.equal(total,720);
  assert.equal(wins,count);
  assert.equal(engine.solve(rule).count,wins);
  const r=PuzzleLab.generate("toggles",1,1,42,{rule});
  const simple=engine.byEye(r);
  assert.equal(simple.walkthrough.length,7);
  assert.deepEqual(simple.walkthrough.map(s=>s.state),r.layout.states);
  assert.ok(simple.walkthrough.every(s=>s.parts.length===7 && !s.check));
  assert.ok(r.walkthrough.some(s=>s.check),"Full-kit playback still includes a bar check");
  for (let step=1;step<=6;step++) {
    const raised=engine.pose(simple,step,.5).filter(p=>p.center[2]>14);
    assert.deepEqual(raised.map(p=>p.name),[r.parts[r.path[step-1]+1].name]);
  }
}
console.log("Toggles agrees by sight, shared readings and solver for 64 positions and 720 orders per rule.");
