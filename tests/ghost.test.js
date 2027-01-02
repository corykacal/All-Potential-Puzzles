// Run from the repository root with node tests/ghost.test.js. No file output.
"use strict";
const assert=require("node:assert/strict");
require("../docs/geometry.js");
require("../docs/core.js");
require("../maker/ghost.js");
require("../maker/session");
const {generate}=KitSession, {ghost}=PuzzleLab.engines;

// Independent replay. Advance the set of possible hidden positions by
// inspecting each destination hole, without the solver's bit operations.
function replay([a,b,g],path,expected,reject) {
  let i=0, j=0, ghosts=[0], word="0";
  for (const [x,y,bits] of path) {
    assert.ok(i<a.length-1 && j<b.length-1);
    assert.ok(x>=0 && y>=0 && x<a.length && y<b.length);
    assert.equal(Math.abs(i-x),1);
    assert.equal(Math.abs(j-y),1);
    assert.equal(a[x],b[y]);
    ghosts=g.flatMap((v,k)=>v===a[x] && ghosts.some(h=>Math.abs(h-k)===1)?[k]:[]);
    assert.ok(ghosts.length<=2, "The printed kit only has two ghost pawns");
    assert.equal(bits,ghosts.reduce((s,k)=>s+2**k,0));
    word+=a[x];
    i=x; j=y;
  }
  assert.equal(i,a.length-1);
  assert.equal(j,b.length-1);
  assert.deepEqual(ghosts,reject?[]:[g.length-1]);
  assert.equal(word,expected);
}

function check(result) {
  const {recipe:{params:{n,rise}},layout:{rows,word,accepted},path,plate}=result;
  // Main path and diagnostic excursion in research/observation/diagnosis.md.
  const safe=25+Math.max(5,2*n+3)+rise;
  const diagnostic=safe+(n===0?6:4*n+12);
  assert.equal(result.metric[0],diagnostic);
  assert.equal(result.secondary[0],safe);
  assert.equal(path.length,diagnostic);
  const other=ghost.solve(rows,false);
  assert.equal(other.length,safe);
  replay(rows,path,word,true);
  replay(rows,other,accepted,false);

  // A single fold on an adjacent pair forbids crossing all four surrounding
  // digits without turning back, in either direction.
  const g=rows[2], k=g.findIndex((x,i)=>x>g[i+1])-1;
  const seq=[k-1,k,k+1,k+2];
  const forbidden=[seq.join(""),seq.reverse().join("")];
  assert.ok(forbidden.some(s=>word.includes(s)));
  assert.ok(!forbidden.some(s=>accepted.includes(s)));

  // Plate generation checks each oriented manifold. Its Euler characteristic
  // independently counts the through-sockets, including ones under pawns.
  assert.equal(plate.length,7);
  for (const p of plate) {
    const i=["Rail A","Rail B","Rail G"].indexOf(p.name);
    assert.equal(p.v.length-p.f.length/2,2-2*(i<0?0:rows[i].length));
    assert.equal(PuzzleGeometry.bounds(p.v).lo[2],0);
    assert.ok(p.volume>0);
  }
}

for (let level=0;level<3;level++) {
  const r=generate("ghost",level,level,42);
  check(r);
  const triangles=r.plate.reduce((n,p)=>n+p.f.length,0);
  assert.equal(PuzzleGeometry.stl(r.plate).byteLength,84+50*triangles);
}
for (let n=0;n<=4;n++) for (let rise=0;rise<=2;rise++) {
  const dense={pitch:7.5,diameter:4,gap:.5,floor:2.4};
  const wide={pitch:10,diameter:3.2,gap:.25,floor:4};
  for (const direction of ["Forward","Mirror"]) {
    const r=generate("ghost",1,1,0,{n,rise,direction,...(direction==="Forward"?dense:wide)});
    check(r);
    if (rise || direction!=="Forward") continue;
    if (!n) {
      assert.equal(r.layout.word,"0123234323212323454323212343212323456");
      assert.equal(r.path.findIndex(step=>!step[2])+1,26);
    }

    // Stretch each edge by two, not just the turns. A one-unit probe can
    // reject a word before completing a band (research/background/stretch.md).
    const scaled=r.layout.rows.map(row=>[0,...row.slice(1).flatMap((h,i)=>[row[i]+h,2*h])]);
    assert.equal(ghost.solve(scaled,false).length,2*r.secondary[0]);
    assert.equal(ghost.solve(scaled).length,2*(n?6*n+38:34)+2);
  }
}
assert.throws(()=>ghost.solve([[0,1,2],[0,1,2],[0,1,2]]),/cannot separate/);
console.log("Ghost passed 33 plate and route checks plus five stretched-track cases.");
