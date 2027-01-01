// Run from the repository root with node test_generator.js. No filesystem output.
"use strict";
const assert = require("node:assert/strict");
for (const name of ["geometry","core","ferry"]) require("./docs/"+name+".js");
const G=PuzzleGeometry, {engines,generate}=PuzzleLab;
function verifyPlate(result) {
  const {plate,recipe}=result;
  const data=G.stl(plate), view=new DataView(data);
  const count=plate.reduce((n,p)=>n+p.f.length,0);
  assert.equal(view.getUint32(80,true),count);
  assert.equal(data.byteLength,84+50*count);
  let offset=84;
  const boxes=[];
  for (const p of plate) {
    const {lo,hi}=G.bounds(p.v);
    assert.equal(lo[2],0);
    assert.ok(boxes.every(b=>b.hi[0]<lo[0] || hi[0]<b.lo[0] || b.hi[1]<lo[1] || hi[1]<b.lo[1]));
    boxes.push({lo,hi});
    const v=[],f=[],ids=new Map();
    function vec() {
      const a=[0,4,8].map(i=>view.getFloat32(offset+i,true));
      offset+=12; return a;
    }
    for (const face of p.f) {
      const n=vec(), pts=[vec(),vec(),vec()];
      assert.ok(G.dot(n,G.normal(...pts))>0.99999);
      f.push(pts.map((point,i)=>{
        assert.deepEqual(point,p.v[face[i]]);
        if (!ids.has(point.join())) { ids.set(point.join(),v.length); v.push(point); }
        return ids.get(point.join());
      }));
      assert.equal(view.getUint16(offset,true),0); offset+=2;
    }
    assert.ok(Math.abs(G.check({v,f})-p.volume)<1e-5);
  }
  assert.equal(recipe.parts.length,plate.length);
}
function repeat(result) {
  const {family,level,size,seed,params}=JSON.parse(JSON.stringify(result.recipe));
  const again=generate(family,level,size,seed,params);
  assert.deepEqual(again.recipe,result.recipe);
  assert.deepEqual(G.stl(result.plate),G.stl(again.plate));
}
const census=engines.ferry.catalog("Ferry");
assert.equal(census.length,680);
assert.equal(census.filter(x=>x.count===1).length,304);
assert.equal(census.filter(x=>x.count===1 && x.path.length===16).length,16);
function replayFerry({layout:{start,goal,pieces,packing},path}) {
  let empty=start;
  const masks=packing.slice();
  for (const [id,move] of path) {
    const i=pieces.indexOf(id)-1;
    const occupied=masks[i], free=empty|occupied;
    const translated=G.range(25).filter(j=>occupied&(1<<j)).reduce((s,j)=>{
      const x=j%5+[1,-1,0,0][move],y=Math.floor(j/5)+[0,0,1,-1][move];
      assert.ok(x>=0 && x<5 && y>=0 && y<5);
      return s|(1<<(x+5*y));
    },0);
    assert.equal(translated&free,translated);
    empty=free^translated; masks[i]=translated;
  }
  assert.equal(empty,goal);
}
for (const kit of ["Ferry","Bend","Beam"]) {
  const scores=[];
  for (let i=0;i<3;i++) {
    const r=generate("ferry",i,i,42,{kit});
    verifyPlate(r); replayFerry(r); scores.push(r.metric[0]);
    if (i===1) repeat(r);
  }
  assert.ok(scores[0]<scores[1] && scores[1]<scores[2]);
}
assert.throws(()=>generate("ferry",1,1,42,{gap:0}));
assert.throws(()=>generate("ferry",1,1,42,{minimum:40}));
assert.throws(()=>generate("ferry",1,1,42,{pitch:NaN}));
assert.throws(()=>generate("__proto__"));
console.log("Ferry census, moves, repeated generation and binary STL passed.");
