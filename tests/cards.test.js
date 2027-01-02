// node tests/cards.test.js [--wide]    Runs in memory with no browser.
"use strict";
const assert=require("node:assert/strict");
require("../docs/geometry.js");
require("../docs/core.js");
require("../docs/dials.js");
require("../maker/cards.js");
require("../maker/session");
const G=PuzzleGeometry, lab=PuzzleLab, stride=7.2;
let designs=0, crossings=0, parts=0, minSpare=Infinity;

// Replay the printed instructions, including every intermediate crossing.
// Keep an explicit height and horizontal lane per card. A change of lane
// is legal only at the shared turn level of the two neighboring runs.
function replay({layout:{tracks},solution,path,metric,secondary}) {
  const pos=tracks.map(()=>0), lanes=tracks.map(()=>0);
  let height=0, step=0;
  assert.deepEqual(path[0],pos);
  const rows=solution.split("\n\n")[1].split("\n");
  assert.equal(rows.length,secondary[0]);
  rows.forEach((row,j)=>{
    assert.ok(row.startsWith((j+1)+". "));
    const moves=row.slice(row.indexOf(" ")+1).split(", ");
    const [,dir,count]=moves.pop().match(/^(up|down) ([1-9]\d*)$/);
    for (const move of moves) {
      const [,card,slide]=move.match(/^([ABC]) (left|right)$/);
      const i="ABC".indexOf(card), next=lanes[i]+(slide==="left"?1:-1);
      assert.ok(i<tracks.length && next>=0 && next<tracks[i].levels.length-1);
      assert.equal(tracks[i].levels[Math.max(lanes[i],next)],height);
      lanes[i]=next;
    }
    const dy=dir==="up"?1:-1;
    for (let k=0;k<Number(count);k++) {
      height+=dy;
      tracks.forEach(({levels},i)=>{
        const a=levels[lanes[i]], b=levels[lanes[i]+1];
        assert.ok(height>=Math.min(a,b) && height<=Math.max(a,b));
        pos[i]+=dy*Math.sign(b-a);
      });
      assert.deepEqual(pos,path[++step]);
    }
  });
  tracks.forEach(({levels},i)=>{
    assert.equal(height,levels.at(-1));
    assert.equal(lanes[i],levels.length-2);
  });
  assert.equal(step,path.length-1);
  assert.equal(step,metric[0]);
  crossings+=step;
}

// The cards are straight extrusions. Each vertical wall has one triangle
// whose two bottom vertices give exactly its projected boundary segment.
function boundary({v,f}) {
  const z=G.bounds(v).lo[2], edges=[];
  for (const face of f) {
    const bottom=face.map(i=>v[i]).filter(p=>p[2]===z);
    if (bottom.length===2) edges.push(bottom);
  }
  assert.ok(edges.length>0);
  return edges;
}
function side([x,y],[u,v],[a,b]) {
  return (u-x)*(b-y)-(v-y)*(a-x);
}
function pointDistance([x,y],[a,b],[c,d]) {
  const u=c-a, v=d-b;
  const t=Math.max(0,Math.min(1,((x-a)*u+(y-b)*v)/(u*u+v*v)));
  return Math.hypot(x-a-t*u,y-b-t*v);
}
function distance(a,b,c,d) {
  if (side(a,b,c)*side(a,b,d)<0 && side(c,d,a)*side(c,d,b)<0) return 0;
  return Math.min(pointDistance(a,c,d),pointDistance(b,c,d),
    pointDistance(c,a,b),pointDistance(d,a,b));
}

// Check the entire nominal centerline against the actual mesh walls.
// Even a generous distance is insufficient if a cut was filled in, so
// first confirm the center starts in empty space by ray parity.
function travel(edges,route,radius,clearance) {
  const [x,y]=route[0];
  let hits=0, separation=Infinity;
  for (const [a,b] of edges) {
    if ((a[1]>y)!==(b[1]>y) && x<a[0]+(y-a[1])*(b[0]-a[0])/(b[1]-a[1])) hits++;
    for (let i=1;i<route.length;i++)
      separation=Math.min(separation,distance(route[i-1],route[i],a,b));
  }
  assert.equal(hits%2,0,"Pin begins inside card material");
  const spare=separation-radius;
  // Polygonal caps with 9° steps lose less than 0.009 mm radially.
  assert.ok(spare>=clearance-0.01,"Insufficient nominal clearance: "+spare);
  minSpare=Math.min(minSpare,spare);
}
function checkGeometry(result) {
  const {pitch,diameter,thickness,gap,play}=result.recipe.params;
  const {tracks}=result.layout, stack=tracks.length*thickness;
  const assembled=result.parts.map(p=>{
    assert.ok(p.size[0]<=170 && p.size[1]<=170);
    const mesh=G.assemble(p);
    G.check(mesh);
    parts++;
    return mesh;
  });
  assert.equal(assembled.length,tracks.length+3);
  const pins=assembled.slice(tracks.length).map(({v},i)=>{
    const {lo,hi}=G.bounds(v), x=(lo[0]+hi[0])/2, y=(lo[1]+hi[1])/2;
    const stem=v.filter(a=>a[2]===lo[2]), r=Math.max(...stem.map(([u,z])=>Math.hypot(u-x,z-y)));
    assert.ok(Math.abs(lo[2])<1e-6);
    assert.ok(v.every(a=>a[2]===lo[2] || a[2]>stack),"Pin head intersects the stack");
    assert.ok(Math.abs(r-(i<2?2.2:diameter/2))<1e-5);
    return {x,y,r};
  });
  const work=pins[2];
  tracks.forEach(({levels},i)=>{
    const mesh=assembled[i], edges=boundary(mesh), {lo,hi}=G.bounds(mesh.v);
    assert.ok(Math.abs(hi[2]-(tracks.length-i)*thickness)<1e-5);
    assert.ok(Math.abs(hi[2]-lo[2]-thickness)<1e-5);
    const span=stride*(levels.length-2);
    for (const {x,y,r} of pins.slice(0,2)) travel(edges,[[x,y],[x+span,y]],r,play);
    const route=[[work.x,work.y]];
    for (let k=1;k<levels.length;k++) {
      const x=work.x+(k-1)*stride, y=work.y+levels[k]*pitch;
      route.push([x,y]);
      if (k<levels.length-1) route.push([x+stride,y]);
    }
    route.push([work.x+span,hi[1]+work.r+1]);
    travel(edges,route,work.r,gap);
  });
  assert.equal(G.stl(result.plate).byteLength,result.plate.reduce((n,p)=>n+50*p.f.length,84));
}

function test(level,size,seed,options={},expected) {
  const result=KitSession.generate("cards",level,size,seed,options);
  const dials=lab.engines.dials.legacy;
  const other=dials.build({...dials.defaults(level,size),...options},level,seed);
  assert.deepEqual(result.layout,other.layout);
  assert.deepEqual(result.path,other.path);
  assert.equal(result.metric[0],other.metric[0]);
  if (expected!==undefined) assert.equal(result.metric[0],expected);
  replay(result);
  checkGeometry(result);
  designs++;
}
test(0,0,42,{profile:"Research 57"},57);
test(2,2,42,{profile:"Nested",levels:7},457);
test(0,0,0,{diameter:3.8,gap:0.5,play:0.15,thickness:2});
test(1,1,42);
test(2,2,999999,{levels:7,pitch:9,diameter:3,gap:0.2,play:0.4,thickness:4});
if (process.argv.includes("--wide")) {
  for (let level=0;level<=2;level++) for (let size=0;size<=2;size++)
    for (const seed of [0,1,42,999999]) test(level,size,seed);
  for (const discs of [2,3]) for (const pairs of [1,2,3]) for (const levels of [5,6,7])
    for (const profile of ["Generated","Nested","Research 57"]) for (const edge of [0,1]) {
      if (profile==="Nested" && levels<2*discs+1) continue;
      test(pairs-1,edge,1234+levels+discs*9+edge,{profile,discs,pairs,levels,
        pitch:edge?6:9,thickness:edge?2:4,diameter:edge?3.8:3,play:edge?0.15:0.4,gap:edge?0.5:0.2});
    }
}
console.log("Cards passed",{designs,parts,crossings,minSpareMM:minSpare.toFixed(3)});
