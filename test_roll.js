// node test_roll.js — recover the track and die from the binary STL and
// independently search every reachable position and six-face orientation.
"use strict";
const assert=require("node:assert/strict");
for (const file of ["geometry","core","roll","lettering","engrave","labels","play-steps","three-mf","motion"])
  require("./docs/"+file+".js");
const G=PuzzleGeometry;
const near=(a,b,tol=.001)=>assert.ok(Math.abs(a-b)<tol,a+" differs from "+b);

// Read one STL for the entire kit, without part names, colors or transforms.
// Reconnect the shuffled triangles by exact float32 vertex coordinates.
function unpack(plate,random) {
  const bytes=new DataView(G.stl(plate)), n=bytes.getUint32(80,true);
  assert.equal(bytes.byteLength,84+50*n);
  const triangles=G.range(n),vertices=[],incident=[],index=new Map();
  for (let i=n-1;i>0;i--) {
    const j=random(i+1);
    [triangles[i],triangles[j]]=[triangles[j],triangles[i]];
  }
  const faces=triangles.map((t,i)=>[0,1,2].map(k=>{
    const p=[0,4,8].map(d=>bytes.getFloat32(96+t*50+k*12+d,true)), key=p.join();
    if (!index.has(key)) {
      index.set(key,vertices.length);
      vertices.push(p); incident.push([]);
    }
    const j=index.get(key);
    incident[j].push(i);
    return j;
  }));
  const remaining=new Set(faces.keys()), solids=[];
  while (remaining.size) {
    const ids=new Map(),v=[],f=[],todo=new Set([remaining.values().next().value]);
    for (const i of todo) {
      remaining.delete(i);
      f.push(faces[i].map(j=>{
        if (!ids.has(j)) {
          ids.set(j,v.length); v.push(vertices[j]);
          for (const other of incident[j]) todo.add(other);
        }
        return ids.get(j);
      }));
    }
    G.check({v,f});
    solids.push({v,f});
  }
  assert.equal(solids.length,2);
  return solids.sort((a,b)=>G.bounds(b.v).size[0]-G.bounds(a.v).size[0]);
}

// A cross-section just inward of each die face has one outer loop, plus one
// isolated circular hole per pip. Count connected cut loops in all six planes.
function pips({v,f}) {
  const {hi,lo}=G.bounds(v);
  return G.range(6).map(side=>{
    const d=side>>1,h=side%2?lo[d]+.103:hi[d]-.103;
    const links=new Map();
    for (const face of f) {
      const cut=[];
      for (let k=0;k<3;k++) {
        const i=face[k],j=face[(k+1)%3],a=v[i],b=v[j];
        if ((a[d]>h)===(b[d]>h)) continue;
        const edge=Math.min(i,j)*v.length+Math.max(i,j);
        if (!links.has(edge)) {
          const t=(h-a[d])/(b[d]-a[d]);
          links.set(edge,{p:a.map((x,r)=>x+t*(b[r]-x)),next:[]});
        }
        cut.push(edge);
      }
      cut.forEach((e,k)=>links.get(e).next.push(cut[1-k]));
    }
    const spans=[];
    while (links.size) {
      const loop=[],todo=new Set([links.keys().next().value]);
      for (const edge of todo) {
        const {p,next}=links.get(edge);
        assert.equal(next.length,2);
        loop.push(p); links.delete(edge);
        next.forEach(e=>todo.add(e));
      }
      const {size}=G.bounds(loop);
      near(size[(d+1)%3],size[(d+2)%3],.05);
      spans.push(size[(d+1)%3]);
    }
    const [outer,...holes]=spans.sort((a,b)=>b-a);
    for (const width of holes) assert.ok(width>.5 && width<outer/3);
    return holes.length;
  });
}

// Intersect a vertical ray with the top of the printed board.
function height({v,f},x,y) {
  let top=-Infinity;
  for (const [i,j,k] of f) {
    const a=v[i],b=v[j],c=v[k],u=b[0]-a[0],w=b[1]-a[1],r=c[0]-a[0],s=c[1]-a[1];
    const det=u*s-w*r;
    if (Math.abs(det)<1e-9) continue;
    const l=((x-a[0])*s-(y-a[1])*r)/det,m=((y-a[1])*u-(x-a[0])*w)/det;
    if (l>=-1e-7 && m>=-1e-7 && l+m<=1+1e-7)
      top=Math.max(top,a[2]+l*(b[2]-a[2])+m*(c[2]-a[2]));
  }
  return top;
}

const directions={E:[1,0],W:[-1,0],N:[0,1],S:[0,-1]};
const advance=([x,y],d)=>[x+directions[d][0],y+directions[d][1]];
const bridge=(a,b)=>[(a[0]+b[0])/2,(a[1]+b[1])/2].join();
const start=[-2,0],goal=[2,0];
const pads=new Set([start.join()]),links=new Set();
for (const route of ["NENESEES","EEEE","SEESEENN"]) {
  let cell=start;
  for (const d of route) {
    const next=advance(cell,d);
    pads.add(next.join()); links.add(bridge(cell,next));
    cell=next;
  }
  assert.deepEqual(cell,goal);
}

function track(board,p) {
  const {lo,hi,size}=G.bounds(board.v);
  near(size[0],5.4*p); near(size[1],5.4*p);
  const probe=(x,y)=>height(board,(lo[0]+hi[0])/2+p*x,(lo[1]+hi[1])/2+p*y)-lo[2];
  // Locate the start and target by the single and triple rim cuts.
  const axes=Object.values(directions).filter(([a,b])=>
    [-.29,0,.29].every(y=>probe(2.69*a-y*b,2.69*b+y*a)<2.79));
  assert.equal(axes.length,1);
  const [[a,b]]=axes,read=(x,y)=>probe(a*x-b*y,b*x+a*y);
  assert.ok(read(-2.69,0)<2.79);
  for (const y of [-.29,.29]) near(read(-2.69,y),2.8);
  for (const x of [-2.69,2.69]) for (const y of [-.15,.15]) near(read(x,y),2.8);
  const cells=new Set(),edges=new Set();
  for (let i=-4;i<=4;i++) for (let j=-4;j<=4;j++) {
    if (i%2 && j%2) continue;
    const z=read(i/2,j/2);
    if (z>4) {
      near(z,5.2);
      (i%2 || j%2 ? edges : cells).add([i/2,j/2].join());
    } else near(z,2.8);
  }
  assert.deepEqual(cells,pads); assert.equal(cells.size,19);
  assert.deepEqual(edges,links); assert.equal(edges.size,20);
  return edges;
}

// Our frame carries all six pip counts in east, west, north, south, up, down
// order. Roll by permuting them, without using the engine's pose functions.
const tips={E:[4,5,2,3,1,0],W:[5,4,2,3,0,1],N:[0,1,4,5,3,2],S:[0,1,5,4,2,3]};
const tip=(face,d)=>tips[d].map(i=>face[i]);
const frame=([e,n,u])=>[e,7-e,n,7-n,u,7-u];
function rotations(face) {
  const poses=new Set([face.join("")]);
  for (const pose of poses)
    for (const d in directions) poses.add(tip([...pose],d).join(""));
  assert.equal(poses.size,24);
  return poses;
}
function solve(edges,face) {
  const seen=new Set(),atGoal=new Map(),queue=[[start,face,0]];
  for (const [cell,pose,n] of queue) {
    const id=[...cell,...pose].join();
    if (seen.has(id)) continue;
    seen.add(id);
    if (cell.join()===goal.join()) atGoal.set(pose.join(""),n);
    for (const d in directions) {
      const next=advance(cell,d);
      if (edges.has(bridge(cell,next))) queue.push([next,tip(pose,d),n+1]);
    }
  }
  assert.equal(seen.size,228);
  assert.deepEqual([...atGoal.values()],[4,8,8,16,20,20,20,20,24,32,32,32]);
  return atGoal;
}

const engine=PuzzleLab.engines.roll;
function checkSolver(graph,faces) {
  const orientations=[...rotations(faces)].map(key=>Array.from(key,Number));
  const visible=face=>[face[0],face[2],face[4]];
  for (const startPose of orientations) {
    const distances=solve(graph,startPose);
    for (const target of orientations) {
      const run=()=>engine.solve(visible(startPose),visible(target));
      const n=distances.get(target.join(""));
      if (n===undefined) { assert.throws(run); continue; }
      const path=run();
      assert.equal(path.length,n);
      let cell=start,pose=startPose;
      for (const d of path) {
        const next=advance(cell,d);
        assert.ok(graph.has(bridge(cell,next)));
        pose=tip(pose,d); cell=next;
      }
      assert.deepEqual(cell,goal); assert.deepEqual(pose,target);
    }
  }
}

// At half a turn the two endpoint displacement vectors relative to the
// hinge add to sqrt(2) times the intermediate vector in the rolling plane.
function checkPivot(result,step,before,after) {
  const mid=G.assemble(PuzzleMotion.pose(result,step,.5)[1]);
  const axis=before.center[0]===after.center[0]?1:0;
  const pivot=(before.center[axis]+after.center[axis])/2;
  near(G.bounds(mid.v).lo[2],5.2);
  mid.v.forEach((point,i)=>{
    const a=before.v[i],b=after.v[i];
    near(point[axis],pivot+(a[axis]+b[axis]-2*pivot)/Math.SQRT2);
    near(point[2],5.2+(a[2]+b[2]-10.4)/Math.SQRT2);
    near(point[1-axis],a[1-axis]);
  });
}

function verify(result,length) {
  const {layout,recipe,path,walkthrough}=result;
  const exported=Buffer.from(puzzle3mf(result.plate)).toString("utf8");
  const solids=Array.from(exported.matchAll(/<mesh>(.*?)<\/mesh>/gs),([,mesh])=>({
    v:Array.from(mesh.matchAll(/<vertex x="([^"]+)" y="([^"]+)" z="([^"]+)"\/>/g),m=>m.slice(1).map(Number)),
    f:Array.from(mesh.matchAll(/<triangle v1="(\d+)" v2="(\d+)" v3="(\d+)"\/>/g),m=>m.slice(1).map(Number))
  }));
  assert.deepEqual(G.stl(solids),G.stl(result.plate));
  const random=PuzzleLab.random(recipe.seed),[board,die]=unpack(result.plate,random);
  const [p,w,h]=G.bounds(die.v).size;
  near(p,w); near(p,h); near(p,recipe.params.pitch);
  assert.deepEqual(pips(die),frame([3,5,1]));
  // Random quarter turns of the board and tumbles of the die erase print pose.
  for (let k=random(4);k>0;k--) board.v=board.v.map(([x,y,z])=>[-y,x,z]);
  if (random(2)) board.v=board.v.map(([x,y,z])=>[x,-y,-z]);
  // The playable side has the raised pads. Ignore any underside label.
  const bottom=G.bounds(board.v).lo[2];
  if (!board.v.some(v=>Math.abs(v[2]-bottom-2.8)<.001))
    board.v=board.v.map(([x,y,z])=>[x,-y,-z]);
  for (let k=0;k<7;k++) die.v=die.v.map(random(2)?
    ([x,y,z])=>[z,y,-x]:([x,y,z])=>[x,z,-y]);
  const graph=track(board,p),faces=pips(die),poses=rotations(faces);
  if (length===4) checkSolver(graph,faces);
  assert.deepEqual(faces.slice().sort(),[1,2,3,4,5,6]);
  for (const j of [0,2,4]) assert.equal(faces[j]+faces[j+1],7);
  // Only the two face counts printed on the sheet are needed to recover
  // each pose. Withhold the saved pose until both have been reconstructed.
  const sheet=playSteps(result);
  function fromSheet(line) {
    const [,up,front]=line.match(/(\d) on top and (\d) facing you/);
    const matches=[...poses].filter(key=>key[4]===up && key[3]===front);
    assert.equal(matches.length,1);
    return Array.from(matches[0],Number);
  }
  let cell=start,pose=fromSheet(sheet[0]);
  const target=fromSheet(sheet[3]),reachable=solve(graph,pose);
  assert.deepEqual(pose,frame(layout.start));
  assert.deepEqual(target,frame(layout.goal));
  assert.throws(()=>fromSheet("1 on top and 6 facing you"));
  assert.ok(poses.has(pose.join("")) && poses.has(target.join("")));
  assert.equal([...poses].filter(key=>!reachable.has(key)).length,12);
  assert.equal(reachable.get(target.join("")),length);
  assert.equal(path.length,length);
  assert.equal(walkthrough.length,length+1);
  let previous;
  for (let step=0;step<=length;step++) {
    const mesh=G.assemble(walkthrough[step].parts[1]);
    if (step) checkPivot(result,step,previous,mesh);
    previous=mesh;
    const {lo}=G.bounds(mesh.v);
    near(lo[0],(cell[0]-.5)*p); near(lo[1],(cell[1]-.5)*p); near(lo[2],5.2);
    assert.deepEqual(pips(mesh),pose);
    if (step===length) break;
    const d=path[step],next=advance(cell,d);
    assert.ok(graph.has(bridge(cell,next)),"die crosses a missing bridge");
    pose=tip(pose,d); cell=next;
  }
  assert.deepEqual(cell,goal); assert.deepEqual(pose,target);
}

for (const [level,length] of [8,16,20,32].entries())
  verify(PuzzleLab.generate("roll",level,level%3,42,{},level%2?"name":"specs"),length);
for (const rolls of [4,8,16,20,24,32]) {
  const puzzle=PuzzleLab.generate("roll",3,1,rolls+7,{rolls,pitch:rolls%3===0?18:30},"none");
  verify(puzzle,rolls);
}
assert.throws(()=>PuzzleLab.generate("roll",3,1,42,{rolls:12},"none"));
console.log("Roll verified from shuffled STL, 19 pads, 20 bridges, 24 poses and all six distances.");
