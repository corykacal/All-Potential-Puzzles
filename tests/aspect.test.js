// node tests/aspect.test.js [--wide] · research/puzzles/ferry_family.md and continuous_ferry.md
"use strict";
const assert = require("node:assert/strict");
require("../docs/geometry.js");
require("../docs/core.js");
require("../maker/aspect.js");
require("../maker/session");
const G=PuzzleGeometry, generate=(p={},level=1,seed=42)=>KitSession.generate("aspect",level,1,seed,p);
const start="BB...\nBAAA.\nDDOO.\n..OO.", goal=".OO..\n.OOBB\nAAAB.\nDD...";
const directions=["right","left","down","up"], pieces="DABO";
const near=(x,y)=>assert.ok(Math.abs(x-y)<1e-5,x+" versus "+y);

// Independent state representation. Each character includes a line break
// after column 5, so an accidental horizontal wrap hits a nonempty cell.
function move(board,name,d) {
  const cells=Array.from(board,c=>c===name?".":c);
  for (let i=0;i<board.length;i++) if (board[i]===name) {
    const j=i+[1,-1,6,-6][d];
    if (cells[j]!==".") return null;
    cells[j]=name;
  }
  return cells.join("");
}
const graph=new Map([[start,[]]]);
let edges=0;
for (const [board,next] of graph) for (const name of pieces) for (let d=0;d<4;d++) {
  const b=move(board,name,d);
  if (!b) continue;
  if (!graph.has(b)) graph.set(b,[]);
  next.push([b,d<2]);
  edges++;
}
assert.equal(graph.size,670);
assert.equal(edges,2*1513);
assert.ok(graph.has(goal));

// Scalar distance certificates via repeated relaxation, independent of the
// engine's Pareto search. Zero weights are intentional in the first two runs.
function distances(target,p,q) {
  const dist=new Map([[target,0]]), queue=[target];
  for (const a of queue) for (const [b,horizontal] of graph.get(a)) {
    const cost=dist.get(a)+(horizontal?p:q);
    if (cost<(dist.get(b)??Infinity)) {
      dist.set(b,cost);
      queue.push(b);
    }
  }
  return dist;
}
for (const [p,q,opt,max,sum] of [[1,0,11,14,5227],[0,1,9,11,4071],[1,1,24,26,9890],[2,1,37,42,15283]]) {
  const d=distances(goal,p,q);
  assert.equal(d.get(start),opt);
  assert.equal(Math.max(...d.values()),max);
  assert.equal([...d.values()].reduce((a,b)=>a+b),sum);
  for (const [a,next] of graph) for (const [b,h] of next)
    assert.ok(Math.abs(d.get(a)-d.get(b))<=(h?p:q));
}

function anchors(board) {
  return Array.from(pieces,c=>board.replaceAll("\n","").indexOf(c));
}
const key=point=>point.map(x=>Math.round(x*1e5)).join(",");
const edgeKey=(a,b)=>[key(a),key(b)].sort().join("/");
function shape(board,name,{width:p,height:q,gap}) {
  const i=board.indexOf(name), x=(i%6-2.5)*p+gap/2, y=(2-Math.floor(i/6))*q-gap/2;
  const right=x+(name==="A"?3:2)*p-gap, bottom=y-("BO".includes(name)?2:1)*q+gap;
  if (name!=="B") return {
    outline:[[x,y],[right,y],[right,bottom],[x,bottom]], boxes:[[x,bottom,right,y]]
  };
  const u=x+p-gap, v=y-q+gap;
  return {
    outline:[[x,y],[right,y],[right,v],[u,v],[u,bottom],[x,bottom]],
    boxes:[[x,bottom,u,y],[u,v,right,y]]
  };
}

// Compare each entire outer wall with its diagram, including B's notch.
// The floor rim of the tray is a convex polygon with rounded corners.
function assembly(r,params) {
  const {depth,floor,width:p,height:q}=params;
  const [tray,...parts]=r.parts.map(part=>G.assemble(part));
  const rim=tray.v.filter(([x,y,z])=>Math.abs(z-floor)<1e-6 && (x || y)).map(v=>v.slice(0,2));
  const {size}=G.bounds(rim.map(v=>[...v,0]));
  near(size[0],5*p);
  near(size[1],4*q);
  rim.sort(([x,y],[u,v])=>Math.atan2(y,x)-Math.atan2(v,u));
  assert.equal(parts.map(part=>part.name).join(""),pieces);
  for (const {name,v,f} of parts) {
    const b=G.bounds(v);
    near(b.lo[2],floor);
    near(b.hi[2],floor+depth);
    const walls=[];
    for (const tri of f) {
      const bottom=tri.map(i=>v[i]).filter(p=>p[2]===b.lo[2]);
      if (bottom.length===2) walls.push(edgeKey(...bottom.map(p=>p.slice(0,2))));
    }
    const {outline}=shape(r.diagrams[0],name,params);
    assert.deepEqual(walls.sort(),outline.map((v,i)=>edgeKey(v,outline[(i+1)%outline.length])).sort());
  }
  return rim;
}

// The union swept by an axis-aligned rectangle during one axial stroke
// is exactly the bounding box of its endpoints. Test the full sweep.
function sweep(before,after,name,params,rim) {
  const a=shape(before,name,params).boxes, b=shape(after,name,params).boxes;
  const fixed=Array.from(pieces.replace(name,"")).flatMap(c=>shape(before,c,params).boxes);
  a.forEach(([l,d,r,t],i)=>{
    const x=Math.min(l,b[i][0]), y=Math.min(d,b[i][1]), u=Math.max(r,b[i][2]), v=Math.max(t,b[i][3]);
    for (const [left,bottom,right,top] of fixed)
      assert.ok(Math.max(left-u,x-right,bottom-v,y-top)>=params.gap-1e-6,"Piece gap closed");
    for (let j=0;j<rim.length;j++) {
      const [s,z]=rim[j], [w,h]=rim[(j+1)%rim.length];
      for (const X of [x,u]) for (const Y of [y,v])
        assert.ok((w-s)*(Y-z)-(h-z)*(X-s)>0,"A swept corner contacts the tray");
    }
  });
}

let designs=0, strokes=0;
function check(r) {
  const {layout,diagrams,path,solution,recipe:{params}}=r;
  const {width:p,height:q}=params;
  let [board,target]=diagrams;
  assert.deepEqual(anchors(board),layout.from);
  assert.deepEqual(anchors(target),layout.to);
  assert.ok(graph.has(board) && graph.has(target));
  const rim=assembly(r,params);
  const instructions=solution.split("\n\n")[1].slice(0,-1).split(", ");
  assert.equal(instructions.length,path.length);
  let X=0,Y=0;
  for (const [i,[name,d]] of path.entries()) {
    assert.equal(instructions[i],name+" "+directions[d]);
    const next=move(board,name,d);
    assert.ok(next,"Illegal slide");
    sweep(board,next,name,params,rim);
    board=next;
    if (d<2) X++; else Y++;
  }
  assert.equal(board,target);
  assert.deepEqual([X,Y],[layout.horizontal,layout.vertical]);
  assert.equal(r.secondary[0],X+Y);
  assert.equal(r.metric[0],p*X+q*Y);
  assert.equal(r.metric[0],distances(target,p,q).get(diagrams[0]));
  if (layout.start===1 && layout.goal===2) {
    assert.deepEqual(diagrams,[start,goal]);
    const costs=[[15,9],[13,11],[11,15]].map(([x,y])=>x*p+y*q);
    assert.equal(r.metric[0],Math.min(...costs));
    assert.equal(solution.match(/\(optimal\)/g).length,costs.filter(c=>c===r.metric[0]).length);
    assert.ok([[15,9],[13,11],[11,15]].some(([x,y])=>x===X && y===Y));
  }
  designs++;
  strokes+=path.length;
}
for (const [width,height] of [[10,28],[10,10],[15,10],[20,10],[28,10],[20.5,10.5]])
  check(generate({width,height,gap:0.3,floor:1.6,depth:5}));
for (const [start,goal] of [[2,1],[0,0],[670,0],[0,670],[19,571]]) for (let level=0;level<3;level++) {
  const r=generate({start,goal,width:27.5,height:12,gap:1,floor:4,depth:14},level,level*499999);
  check(r);
  const s=generate({start,goal,width:12,height:27.5},level,level*499999);
  assert.deepEqual(s.diagrams,r.diagrams,"Physical pitch changed the seeded mission");
  check(s);
}
if (process.argv.includes("--wide"))
  for (let goal=2;goal<=670;goal++) check(generate({goal,width:10+(goal%37)*0.5,height:28-(goal%29)*0.5}));
for (const bad of [{start:1,goal:1},{start:-1},{goal:671},{width:9},{height:11.25},{gap:0},{depth:15},{floor:1}])
  assert.throws(()=>generate(bad));
console.log("Aspect ·",graph.size,"states,",edges/2,"edges,",designs,"missions,",strokes,"slides checked");
