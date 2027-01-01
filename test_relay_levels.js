// Run node test_relay_levels.js from the repository root. No files are written.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","core","wire","relay","relay-motion","options"])
  require("./docs/"+name+".js");
const engine=PuzzleLab.engines.relay;

// Independent pocket graph for two rails. The hub is 0, the four sectors
// are 1–4, and 5 is outside. Expand all reachable pockets one crossing at a time.
function shortest(cuts) {
  const gates=[[0,1],[0,2],[0,3],[0,4],[1,5],[2,5],[3,5],[4,5],[4,1],[1,2],[2,3],[3,4]];
  const reached=new Set([1]);
  for (let distance=1;distance<=5;distance++) {
    const next=new Set();
    for (const i of cuts) {
      const [a,b]=gates[i];
      if (reached.has(a)) next.add(b);
      if (reached.has(b)) next.add(a);
    }
    if (next.has(5)) return distance;
    for (const cell of next) reached.add(cell);
  }
  assert.fail("No route from the starting pocket to outside");
}
const counts={};
for (const {cuts,score} of engine.catalog(2,4)) {
  const n=shortest(cuts);
  assert.equal(n,score[0]);
  assert.equal(n,engine.solve(engine.model(),cuts).route.length);
  counts[n]=(counts[n]||0)+1;
}
assert.deepEqual(counts,require("./Relay/design.json").search.min_crossing_histogram);

for (let level=0;level<4;level++) {
  const n=level+2;
  for (let size=0;size<3;size++) {
    const params=engine.defaults(level,size);
    assert.deepEqual(params,{rails:2,sectors:4,crossings:n,rank:0,pitch:[18,22,27][size]});
    assert.deepEqual(PuzzleOptions.editor(engine,level,size,42,{},false).params,params);
  }
  for (const seed of [42,999999]) {
    const result=PuzzleLab.generate("relay",level,1,seed,{},"none");
    assert.equal(result.layout.cuts.length,5);
    assert.equal(shortest(result.layout.cuts),n);
    assert.deepEqual(result.difficulty,{value:n,unit:"crossings",metric:"Shortest solution"});
    assert.deepEqual(result.parts[0].size,[96,96,7.5]);
  }
}

// A manual route length overrides the preset. A pinned rank ignores the seed.
const manual={rails:3,sectors:4,crossings:9,rank:1};
const custom=PuzzleLab.generate("relay",0,1,91,manual,"none");
assert.deepEqual(custom.layout.cuts,require("./Switchback/design.json").cuts);
assert.equal(custom.difficulty.value,9);
console.log("Relay shortest paths, fixed frame dimensions and expert route selection passed.");
