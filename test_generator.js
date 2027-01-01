// Run from the repository root with node test_generator.js. No filesystem output.
"use strict";
const assert = require("node:assert/strict");
for (const name of ["geometry","lettering","engrave","labels","core","ferry","breakwater","blocks","dials","sliders","three-mf","motion"])
  require("./docs/"+name+".js");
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
  const {family,level,size,seed,params,mark}=JSON.parse(JSON.stringify(result.recipe));
  const again=generate(family,level,size,seed,params,mark);
  assert.deepEqual(again.recipe,result.recipe);
  assert.deepEqual(G.stl(result.plate),G.stl(again.plate));
  assert.deepEqual(puzzle3mf(result.plate),puzzle3mf(again.plate));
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

function replaySliders({layout:{side,bars,start},path,metric}) {
  const t=start.slice();
  function checkBoard() {
    const used=new Set();
    bars.forEach(([axis,lane,length],i)=>{
      assert.ok(t[i]>=0 && t[i]+length<=side);
      for (let h=0;h<length;h++) {
        const cell=axis==="x"?[t[i]+h,lane]:[lane,t[i]+h];
        assert.ok(!used.has(cell.join()));
        used.add(cell.join());
      }
    });
  }
  checkBoard();
  for (const [name,d] of path) {
    const i=name.charCodeAt(0)-65;
    assert.ok(t[0]!==side-2);
    assert.equal(bars[i][0],["left","right"].includes(d)?"x":"y");
    t[i]+=["left","up"].includes(d)?-1:1;
    checkBoard();
  }
  assert.equal(t[0],side-2);
  assert.equal(path.length,metric[0]);
}
function replayDiscs({layout:{tracks},path,metric}) {
  const words=tracks.map(({levels,ticks})=>{
    const word=[0];
    for (let i=1;i<ticks.length;i++) assert.ok(ticks[i]-ticks[i-1]>=2);
    for (const target of levels.slice(1)) {
      while (word.at(-1)!==target) word.push(word.at(-1)+Math.sign(target-word.at(-1)));
    }
    return word;
  });
  assert.deepEqual(path[0],words.map(()=>0));
  path.forEach((state,k)=>{
    const h=words[0][state[0]];
    assert.ok(Number.isInteger(h));
    state.forEach((pos,i)=>{
      assert.equal(words[i][pos],h);
      if (k) assert.equal(Math.abs(pos-path[k-1][i]),1);
    });
  });
  assert.deepEqual(path.at(-1),words.map(w=>w.length-1));
  assert.equal(path.length-1,metric[0]);
}
function replayFlips({layout:{n,start,goal},path,metric}) {
  const board=Array.from(start);
  for (const [x,y] of path) {
    const a=x-1+(y-1)*n, indices=[a,a+1,a+n,a+n+1];
    const before=indices.map(i=>board[i]).join("");
    assert.ok(before==="HhHh" || before==="VVvv");
    const after=before==="HhHh"?"VVvv":"HhHh";
    indices.forEach((j,i)=>board[j]=after[i]);
  }
  assert.equal(board.join(""),goal);
  assert.equal(path.length,metric[0]);
}
function replayBlocks({layout:{pieces},path}) {
  const groups=new Set([1,2,4,8]);
  assert.equal(new Set(pieces.flat().map(cell=>cell.join())).size,32);
  const points=mask=>pieces.filter((_,i)=>mask&(1<<i)).flat();
  for (const [s,t,d] of path) {
    assert.ok(groups.delete(s) && groups.delete(t));
    for (const p of points(s)) for (const q of points(t)) {
      assert.ok(p[d]>q[d] || p.some((v,i)=>i!==d && v!==q[i]));
    }
    groups.add(s|t);
  }
  assert.deepEqual([...groups],[15]);
}
const shapes=engines.blocks.census(), packings=shapes.flatMap(s=>s.all);
assert.equal(shapes.length,224);
assert.equal(packings.length,1933);
assert.equal(packings.filter(a=>a.cost===1).length,1601);
assert.equal(packings.filter(a=>a.cost===2).length,74);
assert.equal(generate("blocks",2,1,42,{assembly:"False Twin"}).secondary[0],"Pair");
assert.equal(generate("breakwater",1,1,42,{board:"Turn the Tide"}).metric[0],8);
assert.equal(generate("breakwater",1,1,42,{board:"Turn the Tide",rule:"Free"}).metric[0],6);
const reference=generate("dials",2,1,42,{profile:"Research 57"});
assert.equal(reference.metric[0],57);
replayDiscs(reference);
assert.equal(generate("dials",1,1,42,{profile:"Nested",pairs:1,levels:7}).metric[0],53);
assert.throws(()=>generate("dials",1,1,42,{profile:"Nested",levels:5}));
assert.throws(()=>generate("sliders",0,1,42,{count:12}));
for (const [id,replay] of Object.entries({sliders:replaySliders,dials:replayDiscs,
                                         breakwater:replayFlips,blocks:replayBlocks})) {
  for (let level=0;level<3;level++) {
    const r=generate(id,level,level,42);
    verifyPlate(r); replay(r);
    if (level===1) repeat(r);
  }
  console.log(id+" solutions, meshes and repeatability passed.");
}
for (const family of Object.keys(engines)) {
  const plain=generate(family,0,0,997,{},"none");
  const marked=generate(family,0,0,997,{},"specs");
  const id=marked.recipe.engraving;
  assert.ok(id.lines.includes("SEED 997"));
  assert.ok(id.lines.join(" ").includes("ALL POTENTIAL PUZZLES"));
  assert.deepEqual(generate(family).recipe.engraving.lines,[engines[family].title.toUpperCase(),"ALL POTENTIAL PUZZLES"]);
  assert.ok(id.pixel>=.44);
  assert.deepEqual(plain.layout,marked.layout);
  assert.deepEqual(plain.path,marked.path);
  const mesh=marked.parts[marked.labelIndex];
  const pixels=id.lines.flatMap(PuzzleLettering.raster).join("").split("#").length-1;
  const area=mesh.f.reduce((total,face)=>{
    const [a,b,c]=face.map(i=>mesh.v[i]);
    if (![a,b,c].every(v=>v[2]===id.depth)) return total;
    return total-G.cross(G.sub(b,a),G.sub(c,a))[2]/2;
  },0);
  assert.ok(Math.abs(area-pixels*id.pixel**2)<1e-5);
  assert.equal(marked.walkthrough.at(-1).parts.length,plain.parts.length);
}
console.log("Engraved areas and unaltered puzzle layouts passed.");
