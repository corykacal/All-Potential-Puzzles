// node tests/channel.test.js [--wide] · in-memory checks for research/universal/realization.md
"use strict";
const assert = require("node:assert/strict");
require("../docs/geometry.js");
require("../docs/core.js");
require("../maker/session");
require("../maker/channel.js");
const G = PuzzleGeometry, C = PuzzleLab.engines.channel;
const near = (x,y) => assert.ok(Math.abs(x-y)<1e-5,x+" versus "+y);
let designs=0, lifts=0;

// Explore (station, set of crossed rows) directly. This does not use the
// generator's odd-vertex pairing, shortest paths or Euler trail algorithm.
function optimum({start,goal,edges},all) {
  const target = all ? (1<<edges.length)-1 : 0;
  const q = [[start,0,0]], seen = new Set();
  for (const [u,mask,d] of q) {
    if (u===goal && mask===target) return d;
    edges.forEach(({from,to},i) => {
      if (from!==u && to!==u) return;
      const v = from===u ? to : from, m = all ? mask | (1<<i) : 0;
      const key = JSON.stringify([v,m]);
      if (seen.has(key)) return;
      seen.add(key);
      q.push([v,m,d+1]);
    });
  }
  return -1;
}

// Read horizontal sections of the actual vertical walls by ray parity.
// Cap triangles also give conservative boxes enclosing all extruded material.
function section(p) {
  const {v,f} = G.assemble(p), {lo,hi} = G.bounds(v);
  const walls = [], boxes = [];
  for (const face of f) {
    const points = face.map(i=>v[i]), base = points.filter(a=>a[2]===lo[2]);
    if (base.length===2) walls.push(base);
    if (!base.length) {
      const b=G.bounds(points);
      b.lo[2]=lo[2];
      boxes.push(b);
    }
  }
  function openings(y) {
    const hits = [];
    for (const [[x,a],[u,b]] of walls) if ((a>y)!==(b>y)) {
      near(x,u);
      hits.push(x);
    }
    hits.sort((a,b)=>a-b);
    assert.equal(hits.length%2,0);
    return hits;
  }
  const open = (x,y) => openings(y).filter(u=>u<x).length%2===0;
  return {lo,hi,open,openings,boxes};
}

function physical({parts,graph,layout:{ball}}) {
  const layers=parts.map(section), [back,row,sheet,upper,front]=layers;
  const {vertices,edges,start,goal}=graph, m=edges.length, a=(ball+1)/2, pitch=ball+4;
  const x0=upper.lo[0]+5.6+a, y0=upper.lo[1]+5.6+a;
  const y=j=>y0+j*pitch, x=i=>x0+i*pitch;
  const lowerZ=row.lo[2]+a, upperZ=upper.lo[2]+a;
  layers.forEach(({lo,hi},i)=>{
    near(hi[2]-lo[2],[1.6,2*a,2.4,2*a,1.6][i]);
    if (i) near(lo[2],layers[i-1].hi[2]);
    near(lo[0],upper.lo[0]); near(hi[0],upper.hi[0]);
    near(lo[1],upper.lo[1]); near(hi[1],upper.hi[1]);
  });
  const material=layers.flatMap(l=>l.boxes);
  // Every stroke is axis aligned. Its bounding box is the segment itself.
  // Require a full half millimetre of radial clearance throughout the sweep.
  function stroke(p,q) {
    const {lo,hi}=G.bounds([p,q]);
    assert.ok(p.filter((v,i)=>v!==q[i]).length<=1);
    for (const b of material) {
      let d2=0;
      for (let i=0;i<3;i++) d2+=Math.max(0,b.lo[i]-hi[i],lo[i]-b.hi[i])**2;
      assert.ok(d2>=a*a-1e-6,"Ball clips a wall");
    }
    lifts++;
  }

  // Infer column membership from the upper deck, including quiet bridges.
  const n=upper.openings(y(m)).length/2-1, columns=[];
  let vertex=-1;
  for (let i=0;i<n;i++) {
    const bridge=i>0 && upper.open(x(i)-pitch/2,y0);
    if (bridge) stroke([x(i-1),y0,upperZ],[x(i),y0,upperZ]);
    else vertex++;
    columns.push(vertices[vertex]);
    stroke([x(i),y0,upperZ],[x(i),y(m),upperZ]);
  }
  assert.equal(vertex+1,vertices.length);
  assert.deepEqual(columns,layoutColumns(vertices,edges));
  assert.deepEqual(columns.filter((_,i)=>front.open(x(i),front.lo[1]+1)),[start]);
  assert.deepEqual(columns.filter((_,i)=>front.open(x(i),front.hi[1]-1)),[goal]);
  assert.equal(sheet.openings(y0).length,2);
  for (let j=1;j<=m;j++) {
    const Y=y(j), {from,to}=edges[j-1];
    const cuts=sheet.openings(Y);
    assert.equal(cuts.length,6,"Exactly two ports");
    const left=back.open(back.lo[0]+1,Y);
    assert.equal(back.open(back.hi[0]-1,Y),!left);
    const ids=[columns.indexOf(from),columns.lastIndexOf(to)];
    assert.equal(ids[0]<ids[1],left);
    ids.sort((a,b)=>a-b).forEach((i,k)=>{
      near(cuts[2*k+1],x(i)-a);
      near(cuts[2*k+2],x(i)+a);
      stroke([x(i),Y,lowerZ],[x(i),Y,upperZ]);
    });
    assert.equal(row.openings(Y-pitch/2).length,2,"Rows are disjoint");
    stroke([x(0),Y,lowerZ],[x(n-1),Y,lowerZ]);
  }
}
function layoutColumns(vertices,edges) {
  return vertices.flatMap(v=>edges.some(e=>e.from===v && e.to===v)?[v,v]:[v]);
}

function check(r) {
  const {graph,legend,path,solution,layout,metric}=r, all=layout.objective==="Every row";
  const plate=r.plate ?? G.plate(r.parts);
  assert.deepEqual(C.recover(plate,legend),graph);
  assert.deepEqual(C.recover(r.parts).edges.map(e=>[e.from,e.to]),
    graph.edges.map(e=>[graph.vertices.indexOf(e.from),graph.vertices.indexOf(e.to)]));
  physical(r);
  assert.equal(path?.length ?? -1,optimum(graph,all));
  designs++;
  if (!path) return assert.match(solution,/unreachable/);
  const columns=layoutColumns(graph.vertices,graph.edges);
  let v=graph.start;
  const rows=new Set(), lines=solution.split("\n").slice(1);
  assert.equal(lines.length,path.length);
  path.forEach((r,i)=>{
    const j=Math.abs(r)-1, e=graph.edges[j], forward=r>0;
    assert.equal(v,forward?e.from:e.to);
    const w=forward?e.to:e.from, right=columns.indexOf(e.from)<columns.lastIndexOf(e.to);
    const label=forward?e.label:e.reverse;
    assert.equal(lines[i],"Row "+(j+1)+(forward===right?" right":" left")+"   "+v+" → "+w+"   "+label);
    rows.add(j);
    v=w;
  });
  assert.equal(v,graph.goal);
  if (all) assert.equal(rows.size,graph.edges.length);
  assert.equal(metric[0],path.length);
}

const sample={vertices:["S","U","G"],start:"S",goal:"G",edges:[
  ["S","U","go","back"],["S","U","go","back"],["U","U","spin","undo"],["U","G","end","retry"]
]};
for (const objective of ["Reach","Every row"]) {
  const r=C.construct(sample,{objective});
  assert.deepEqual(r.graph.edges.map(e=>[e.from,e.to,e.label,e.reverse]),sample.edges);
  assert.equal(r.path.length,objective==="Reach"?2:5);
  check(r);
  for (const g of [
    {vertices:1,edges:[]}, {vertices:2,edges:[],goal:1},
    {vertices:3,edges:[[1,1],[0,2]],goal:2},
    {vertices:2,edges:[[1,0],[1,1],[1,1],[0,0],[0,1]]}
  ]) check(C.construct(g,{objective}));
}
for (const links of ["Mixed","Parallel","Loops","Cross"]) for (let i=0;i<3;i++)
  check(KitSession.generate("channel",i,i,42,{links}));
if (process.argv.includes("--wide")) {
  const rng=PuzzleLab.random(1313);
  for (let i=0;i<100;i++) {
    const vertices=1+rng(6), v=()=>rng(vertices);
    const edges=Array.from({length:rng(9)},()=>[v(),v(),rng(4),rng(4)]);
    const g={vertices,start:v(),goal:v(),edges};
    for (const objective of ["Reach","Every row"]) check(C.construct(g,{objective,ball:[5,6,8][rng(3)]}));
  }
}
for (const g of [{vertices:1,edges:[[0,1]]},{vertices:["A","A"],edges:[]},
  {vertices:0,edges:[]},{vertices:17,edges:[]},{...sample,goal:"X"},{vertices:1,edges:Array(25).fill([0,0])}])
  assert.throws(()=>C.construct(g),/Channel/);
for (const options of [{ball:7},{objective:"Unknown"}]) assert.throws(()=>C.construct(sample,options),/Channel/);
const bad=C.construct(sample);
bad.parts[2].center[0]+=0.1;
assert.throws(()=>C.recover(bad.parts),/Misaligned/);
bad.parts[2].center[0]=0;
bad.parts[2].v[0][0]+=0.1;
assert.throws(()=>C.recover(bad.parts));
console.log("Channel ·",designs,"graphs checked,",lifts,"centerline strokes verified");
