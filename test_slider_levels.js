// node test_slider_levels.js. Re-solve the selected boards by forward BFS,
// independently of the multi-source search that builds the challenge deck.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","core","sliders","options"]) require("./docs/"+name+".js");
const engine=PuzzleLab.engines.sliders;
const bands=[[4,7],[12,17],[25,32],[42,52]];
const starts=bands.map(()=>new Set());
const generate=(level,size,seed,p={})=>PuzzleLab.generate("sliders",level,size,seed,p,"none");
const reference=generate(0,1,42);

function replay({layout:{side,bars,start},path}) {
  const pos=start.slice();
  function check() {
    const used=new Set();
    bars.forEach(([axis,lane,len],i)=>{
      assert.ok(pos[i]>=0 && pos[i]+len<=side);
      for (let t=pos[i];t<pos[i]+len;t++) {
        const cell=axis==="x"?lane*side+t:t*side+lane;
        assert.ok(!used.has(cell));
        used.add(cell);
      }
    });
  }
  check();
  for (const [id,dir] of path) {
    const i=id.charCodeAt(0)-65;
    assert.notEqual(pos[0],side-2);
    assert.ok((bars[i][0]==="x"?["left","right"]:["up","down"]).includes(dir));
    pos[i]+=dir==="right"||dir==="down"?1:-1;
    check();
  }
  assert.equal(pos[0],side-2);
}

for (const seed of [0,1,2,3,12,17,42,57,123,997,8128,999999]) {
  const scores=[];
  for (const [level,[low,high]] of bands.entries()) {
    const r=generate(level,1,seed), {layout,path}=r;
    assert.equal(r.reusable,true);
    assert.equal(layout.side,6);
    assert.deepEqual(layout.bars,reference.layout.bars);
    assert.equal(layout.start[0],reference.layout.start[0]);
    // Compare actual local part geometry, including all five rim notches.
    for (const [i,p] of r.parts.entries()) {
      assert.deepEqual(p.v,reference.parts[i].v);
      assert.deepEqual(p.f,reference.parts[i].f);
    }
    const shortest=engine.solve(layout.side,layout).length;
    assert.equal(shortest,path.length);
    assert.ok(shortest>=low && shortest<=high);
    assert.deepEqual(r.difficulty,{value:shortest,unit:"slides",metric:"Shortest solution"});
    assert.equal(r.metric[0],shortest);
    replay(r);
    scores.push(shortest);
    starts[level].add(layout.start.join());
    const {params}=PuzzleOptions.editor(engine,level,1,seed);
    assert.deepEqual(engine.build(params,level,seed).layout,layout);
  }
  assert.ok(scores.every((n,i)=>!i || n>scores[i-1]));
  if (seed===42) console.log("Sliders seed 42 shortest slides",scores.join(", "));
}
for (const seen of starts) assert.ok(seen.size>=8);
for (let level=0;level<4;level++) {
  const small=generate(level,0,42), large=generate(level,2,42);
  assert.deepEqual(small.layout,large.layout);
  assert.deepEqual(small.path,large.path);
  assert.ok(small.parts[0].size[0]<large.parts[0].size[0]);
}
// Explicit constraints override the default bands. A custom inventory still
// uses the separate seeded sampler and its board-specific search.
for (const d of [4,12,26,43,52]) {
  const r=generate(0,1,42,{minimum:d,maximum:d});
  assert.equal(r.path.length,d);
  assert.equal(engine.solve(6,r.layout).length,d);
}
const custom=generate(1,1,42,{side:4,count:4,long:0});
assert.equal(custom.reusable,false);
assert.equal(custom.layout.side,4);
replay(custom);
console.log("Sliders levels, shortest paths, identical parts and overrides passed.");
