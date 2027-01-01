// Exercise the editor against all reachable sweep counts, including
// recipe replay after changing the width and hence the search space.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","core","options","quilt-search","quilt-mesh","quilt-motion","quilt"])
  require("./docs/"+name+".js");
const engine=PuzzleLab.engines.quilt;
for (const cols of [3,4]) for (const sweeps of ["Neighbors","Single"]) {
  const shape={cols,sweeps};
  const edit=PuzzleOptions.editor(engine,1,1,42,shape);
  const layout={...shape,rows:3};
  const counts=QuiltSearch.distances(layout);
  assert.deepEqual(edit.options.target,["By difficulty",...counts.map(d=>d+" sweeps")]);
  for (const seed of [0,42,979,999999]) {
    let previous=0;
    for (const level of [0,1,2,3]) {
      const r=PuzzleLab.generate("quilt",level,1,seed,shape);
      const n=r.difficulty.value;
      assert.ok(n>previous && n===r.path.length);
      assert.ok(QuiltSearch.targets(layout,n).includes(r.layout.goal));
      assert.ok(r.reusable);
      const p=r.recipe.params;
      const fresh=engine.nextSeed(p,seed,seed,level);
      assert.notEqual(engine.design(p,level,fresh).goal,r.layout.goal);
      assert.deepEqual(engine.design(p,level,seed),r.layout);
      previous=n;
    }
    assert.equal(previous,counts.at(-1));
  }
  for (const target of edit.options.target.slice(1)) {
    const r=PuzzleLab.generate("quilt",0,0,979,{...shape,target});
    assert.equal(r.path.length+" sweeps",target);
    const other=PuzzleLab.generate("quilt",3,2,979,{...shape,target});
    assert.deepEqual(r.layout,other.layout);
    assert.deepEqual(r.path,other.path);
  }
}
assert.throws(()=>PuzzleLab.generate("quilt",1,1,42,{cols:3,target:"14 sweeps"}),/reachable/);
const sample=PuzzleLab.generate("quilt");
PuzzleLab.generate("quilt",3,1,42,{cols:4,sweeps:"Single"});
assert.deepEqual(PuzzleLab.generate("quilt").recipe,sample.recipe);
console.log("Quilt preset order, exact-length choices, fresh goals and recipe replay passed.");
