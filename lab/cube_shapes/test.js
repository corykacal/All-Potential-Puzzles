// node lab/cube_shapes/test.js
const assert=require("assert"),{orient,solve,shapes,pieces}=require("./cube_shapes.js");
const list=Object.values(pieces), turns=list.map(orient);
assert.equal(shapes.length,42);
assert.equal(list.flat().length,27);
for (const [name,cells] of shapes) {
  assert.equal(new Set(cells.map(String)).size,27,name);
  const r=solve(cells,turns,10,4e4);
  assert.ok(r.count>=10,name);
  // The pieces found cover every cube once.
  assert.equal(r.first.reduce((a,m)=>{assert.equal(a&m,0);return a|m;},0),2**27-1);
}
console.log(`The seven pieces pack all ${shapes.length} shapes, each in at least ten ways.`);
