// node test_loop_drop.js. Recover the two marked states from the exported
// solids alone. Trace the actual raised rails, including the underpasses.
"use strict";
const assert=require("node:assert/strict");
for (const file of ["geometry","core","loop-mesh","loop","lettering","engrave","labels","three-mf","motion"])
  require("./docs/"+file+".js");
const G=PuzzleGeometry, eps=.001;
const near=(a,b)=>{if (!(Math.abs(a-b)<eps)) assert.fail(a+" differs from "+b);};
const length=([x,y])=>Math.hypot(x,y);
const sides=[[0,1],[1,0],[0,-1],[-1,0]];
const center=i=>[i%4-1.5,1-Math.floor(i/4)];

// Drop all IDs, names and colors. The same triangles must survive STL
// rounding and 3MF packaging. Scatter parts into independent orientations.
function scatter(plate,seed) {
  const xml=Buffer.from(puzzle3mf(plate)).toString();
  const meshes=Array.from(xml.matchAll(/<mesh>(.*?)<\/mesh>/gs),([,mesh])=>({
    v:Array.from(mesh.matchAll(/<vertex x="([^"]+)" y="([^"]+)" z="([^"]+)"\/>/g),m=>m.slice(1).map(Number)),
    f:Array.from(mesh.matchAll(/<triangle v1="(\d+)" v2="(\d+)" v3="(\d+)"\/>/g),m=>m.slice(1).map(Number))
  }));
  assert.deepEqual(G.stl(meshes),G.stl(plate));
  const random=PuzzleLab.random(seed), bag=[], boxes=[];
  for (const {v,f} of meshes) {
    const b=G.bounds(v);
    near(b.lo[2],0);
    assert.ok(b.hi[0]<=220 && b.hi[1]<=220);
    for (const a of boxes) assert.ok([0,1].some(k=>a.hi[k]<b.lo[k] || b.hi[k]<a.lo[k]));
    boxes.push(b);
    const flip=(seed+bag.length)%2?-1:1, axis=random(3), turn=random(4);
    const p={f,v:v.map(([x,y,z])=>{
      y*=flip; z*=flip;
      for (let j=0;j<turn;j++) [x,y]=[-y,x];
      const q=[x,y,z];
      return [...q.slice(axis),...q.slice(0,axis)];
    })};
    G.check(p);
    bag.splice(random(bag.length+1),0,p);
  }
  return bag;
}

// The broad supporting face goes down. Compare areas rather than relying
// on vertex density or any optional lettering. Put the long edge across.
function flat({v,f}) {
  const {size,lo}=G.bounds(v), vertical=size.indexOf(Math.min(...size));
  const x=(vertical+1)%3,y=(vertical+2)%3;
  function area(z) {
    let total=0;
    for (const tri of f) if (tri.every(i=>Math.abs(v[i][vertical]-z)<eps)) {
      const [a,b,c]=tri.map(i=>v[i]);
      total+=Math.abs((b[x]-a[x])*(c[y]-a[y])-(b[y]-a[y])*(c[x]-a[x]));
    }
    return total/2;
  }
  const depth=size[vertical], bottom=lo[vertical], top=bottom+depth;
  const flip=area(top)>area(bottom);
  const points=v.map(p=>{
    let a=p[x]-lo[x]-size[x]/2,b=p[y]-lo[y]-size[y]/2;
    if (flip) b=-b;
    if (size[y]>size[x]+eps) [a,b]=[-b,a];
    return [a,b,flip?top-p[vertical]:p[vertical]-bottom];
  });
  return {v:points,f,size:G.bounds(points).size};
}

// At a horizontal cut through a triangular mesh, vertices above the cut
// connected by edges give the connected patches of the upper surface.
function ridges({v,f},z) {
  const groups=new Map(), parent=v.map((_,i)=>i);
  function root(i) {
    while (parent[i]!==i) i=parent[i]=parent[parent[i]];
    return i;
  }
  for (const face of f) {
    const high=face.filter(i=>v[i][2]>z+eps);
    for (let j=1;j<high.length;j++) parent[root(high[j])]=root(high[0]);
  }
  v.forEach((p,i)=>{
    if (p[2]<=z+eps) return;
    const id=root(i);
    if (!groups.has(id)) groups.set(id,[]);
    groups.get(id).push(p);
  });
  return [...groups.values()].map(points=>({...G.bounds(points),points}));
}

// Intersect a vertical ray with all faces, so a welded crossover cannot
// masquerade as two separate routes just because it looks right from above.
function levels({v,f},x,y) {
  const hits=[];
  for (const [i,j,k] of f) {
    const a=v[i],b=v[j],c=v[k];
    const u=b[0]-a[0],w=b[1]-a[1],s=c[0]-a[0],t=c[1]-a[1],det=u*t-w*s;
    if (Math.abs(det)<1e-9) continue;
    const h=((x-a[0])*t-(y-a[1])*s)/det, q=((y-a[1])*u-(x-a[0])*w)/det;
    if (h>=-1e-6 && q>=-1e-6 && h+q<=1+1e-6)
      hits.push(a[2]+h*(b[2]-a[2])+q*(c[2]-a[2]));
  }
  return hits.sort((a,b)=>a-b).filter((a,i)=>!i || a-hits[i-1]>eps);
}

// Locate the ridge at every port. Each rail must have exactly two ends,
// with no isolated, ambiguous or extra track. Port order is N,E,S,W.
function connections(rails,positions,tol) {
  const contacts=new Map(rails.map(r=>[r,[]])), pairs=[];
  for (const [i,x,y,r] of positions) sides.forEach(([u,v],d)=>{
    const matches=rails.filter(rail=>rail.points.some(([a,b])=>Math.hypot(a-x-r*u,b-y-r*v)<tol));
    assert.equal(matches.length,1,"Missing or ambiguous track at "+[i,d]);
    contacts.get(matches[0]).push(4*i+d);
  });
  for (const ends of contacts.values()) {
    assert.equal(ends.length,2,"Not a two-ended rail");
    const [a,b]=ends;
    pairs[a]=b; pairs[b]=a;
  }
  return pairs;
}

function readDisk(disk,pitch) {
  const r=Math.max(...disk.v.map(length)), groups=ridges(disk,3.2);
  const grips=groups.filter(g=>g.hi[2]>6);
  assert.equal(grips.length,1);
  const rails=groups.filter(g=>g!==grips[0]);
  for (const rail of rails) near(rail.hi[2],5);
  const pairs=connections(rails,[[0,0,0,r]],.065*pitch);
  // The handle must distinguish the two rail pairings, even in one color.
  const grip=grips[0].points;
  const span=s=>Math.max(...grip.map(([x,y])=>Math.abs(x+s*y)));
  const bit=Number(span(1)>span(-1));
  assert.ok(Math.abs(span(1)-span(-1))>.05*pitch);
  assert.deepEqual(pairs,bit?[3,2,1,0]:[1,0,3,2]);
  near(disk.size[2],12.2);
  return r;
}

// Minimize distance to each projected facet, not just mesh vertices.
// A polygonal pocket can be narrower at a chord than at its corners.
function possibleRadius(board,x,y) {
  let r=Infinity;
  for (const face of board.f) {
    if (face.every(i=>board.v[i][2]<=2.8+eps)) continue;
    let side=0;
    for (let k=0;k<3;k++) {
      const a=board.v[face[k]], b=board.v[face[(k+1)%3]];
      const u=b[0]-a[0], v=b[1]-a[1], dx=x-a[0],dy=y-a[1];
      const t=Math.min(1,Math.max(0,(dx*u+dy*v)/(u*u+v*v || 1)));
      r=Math.min(r,Math.hypot(dx-t*u,dy-t*v));
      side+=Math.sign(u*dy-v*dx);
    }
    assert.notEqual(Math.abs(side),3,"Material blocks the spindle axis");
  }
  return r;
}

function recover(bag) {
  assert.equal(bag.length,7);
  const [board,...disks]=bag.map(flat).sort((a,b)=>b.size[0]-a.size[0]);
  const pitch=board.size[0]/4.64;
  near(board.size[1],3.64*pitch);
  const radii=disks.map(d=>readDisk(d,pitch));
  for (const r of radii) assert.ok(Math.abs(r-radii[0])<eps,"Incompatible knobs");
  const gap=.39*pitch-radii[0];
  assert.ok(gap>=.30-eps && gap<=.55+eps);
  const sockets=G.range(12).filter(i=>{
    const [x,y]=center(i);
    return Math.abs(levels(board,x*pitch,y*pitch).at(-1)-2.8)<eps;
  });
  assert.equal(sockets.length,6);
  // Only one of the two possible long-edge orientations puts all six
  // start dots below their handles. Every flag belongs to a goal above.
  const marks=ridges(board,6).filter(g=>g.hi[2]<7.5);
  const mid=(g,j)=>(g.lo[j]+g.hi[j])/2;
  const dots=marks.filter(g=>g.points.length>=12 && g.points.every(([x,y])=>
    Math.abs(Math.hypot(x-mid(g,0),y-mid(g,1))-.065*pitch)<eps));
  assert.equal(dots.length,6,"Each socket needs one dot");
  assert.equal(marks.length,8,"Two sockets need flags");
  const orientations=[1,-1].filter(sign=>sockets.every(i=>{
    const [x,y]=center(i);
    return dots.filter(g=>Math.abs(mid(g,1)/pitch-y+.355*sign)<.01 &&
      Math.abs(Math.abs(mid(g,0)/pitch-x)-.355)<.01).length===1;
  }));
  assert.equal(orientations.length,1,"Ambiguous dot orientation");
  if (orientations[0]<0) {
    board.v=board.v.map(([x,y,z])=>[-x,-y,z]);
    sockets.reverse();
    for (let i=0;i<sockets.length;i++) sockets[i]=11-sockets[i];
  }

  const layout={cols:4,rows:3,active:0,crossing:0,start:0,goal:0}, ports=[];
  const at=(x,y)=>levels(board,x*pitch,y*pitch);
  const top=(x,y)=>at(x,y).at(-1);
  const rim=top(-1,1.7);
  layout.shift=rim>7?0:1;
  near(rim,layout.shift?6:7.8);
  for (let i=0;i<12;i++) {
    const [x,y]=center(i), bit=1<<i;
    const probe=(a,b)=>top(x+a,y+b);
    if (sockets.includes(i)) {
      layout.active|=bit;
      const radius=possibleRadius(board,x*pitch,y*pitch);
      assert.ok(radius-radii[0]>.23,"A rotating disk can clip the board");
      ports.push([i,x*pitch,y*pitch,.39*pitch]);
      const signs=[-1,1];
      const lower=signs.filter(s=>Math.abs(probe(s*.355,-.355)-6.9)<eps);
      const upper=signs.filter(s=>Math.abs(probe(s*.355,.355)-7.2)<eps);
      assert.equal(lower.length,1);
      assert.ok(upper.length<=1);
      if (lower[0]<0) layout.start|=bit;
      if (upper.length) {
        assert.equal(upper[0],lower[0],"Flag must ask for a quarter-turn");
        // Look for the pole, cloth and empty space under the cloth.
        const pole=upper[0]*.355;
        near(probe(pole-.045,.31),7.2);
        near(probe(pole+.035,.39),7.2);
        near(probe(pole+.035,.31),6);
        layout.goal|=bit;
      }
    } else if (top(x,y)>9) {
      const bridge=at(x,y).slice(-3);
      for (const [j,z] of [7.8,10,11.8].entries()) near(bridge[j],z);
      layout.crossing|=bit;
    } else {
      near(top(x,y),6);
      const d=.39*(1-Math.SQRT1_2);
      const forward=probe(d,-d)>7;
      for (const s of [-1,1]) {
        near(probe(s*d,s*d),forward?6:7.8);
        near(probe(s*d,-s*d),forward?7.8:6);
      }
      if (forward) layout.start|=bit;
    }
  }
  assert.equal(sockets.filter(i=>layout.goal&(1<<i)).length,2);
  layout.goal^=layout.start;
  const rails=ridges(board,6).filter(g=>g.hi[2]>7.5);
  const links=connections(rails,ports,.065*pitch);
  return {layout,pitch,gap,sockets,links};
}

// Join port pairs recovered directly from the solids. Walk the actual
// circuit, visiting each disk twice. No interlacement matrix or solver.
function single(kit,state) {
  const ports=new Set(), first=4*kit.sockets[0];
  let p=first;
  do {
    const q=p^(state&(1<<(p>>2))?3:1);
    if (ports.has(p) || ports.has(q)) return false;
    ports.add(p); ports.add(q);
    p=kit.links[q];
  } while (p!==first);
  return ports.size===4*kit.sockets.length;
}
function shortest(kit) {
  const {start,goal}=kit.layout;
  assert.ok(single(kit,start) && single(kit,goal));
  const queue=[[start,0]], seen=new Set([start]);
  for (const [mask,d] of queue) {
    if (mask===goal) return d;
    for (const i of kit.sockets) {
      const next=mask^(1<<i);
      if (!seen.has(next) && single(kit,next)) {
        seen.add(next); queue.push([next,d+1]);
      }
    }
  }
  assert.fail("Unreachable flags");
}

function replay(r,kit) {
  const {sockets,layout,pitch}=kit;
  let mask=layout.start;
  function diskParts(parts) {
    assert.strictEqual(parts[0],r.parts[0]);
    return parts.slice(1).map((part,j)=>{
      const [x,y]=center(sockets[j]), points=G.assemble(part).v;
      const v=points.map(([a,b,z])=>[a-x*pitch,b-y*pitch,z]);
      const bounds=G.bounds(v);
      near(bounds.lo[2],2.8);
      near(bounds.hi[2],15);
      near(Math.max(...v.map(length)),.39*pitch-kit.gap);
      return v;
    });
  }
  function checkGrip(disks) {
    for (const [j,disk] of disks.entries()) {
      const sign=mask&(1<<sockets[j])?1:-1;
      const top=disk.filter(p=>p[2]>15-eps);
      assert.ok(Math.max(...top.map(([x,y])=>Math.abs(x+sign*y)))>
                Math.max(...top.map(([x,y])=>Math.abs(x-sign*y))));
    }
  }
  let prior=diskParts(r.walkthrough[0].parts);
  checkGrip(prior);
  for (const [k,i] of r.path.entries()) {
    assert.ok(sockets.includes(i));
    let prev=0, current;
    for (const t of [.2,.5,.8,1]) {
      current=diskParts(PuzzleMotion.pose(r,k+1,t));
      for (const [j,vertices] of current.entries()) {
        const a=prior[j], id=a.findIndex(p=>length(p)>pitch/4);
        const [x,y]=a[id],[u,v]=vertices[id];
        const angle=Math.atan2(x*v-y*u,x*u+y*v);
        if (sockets[j]===i) {
          const turn=Math.abs(angle);
          assert.ok(turn>=prev-eps && turn<=Math.PI/2+eps);
          if (t===.5) assert.ok(turn>.1 && turn<Math.PI/2-.1);
          if (t===1) near(turn,Math.PI/2);
          prev=turn;
        } else near(angle,0);
        // The full radial envelope is collision-free at every angle.
        // Check that the animator only applies this rigid rotation.
        const c=Math.cos(angle),s=Math.sin(angle);
        for (let m=0;m<vertices.length;m++) {
          const [x,y,z]=a[m],[u,v,w]=vertices[m];
          near(x*c-y*s,u); near(x*s+y*c,v); near(z,w);
        }
      }
    }
    prior=current;
    mask^=1<<i;
    assert.ok(single(kit,mask));
    assert.equal(r.walkthrough[k+1].state,mask);
    checkGrip(prior);
  }
  assert.equal(mask,layout.goal);
  for (const i of r.path.slice().reverse()) {
    mask^=1<<i;
    assert.ok(single(kit,mask));
  }
  assert.equal(mask,layout.start);
}

// Ignore grip settings and marks. After aligning the long sides, compare
// actual port pairings in all four rectangular symmetries.
function signature({links}) {
  const keys=[];
  for (const x of [false,true]) for (const y of [false,true]) {
    function transform(p) {
      const i=p>>2, col=i%4, row=Math.floor(i/4), side=p%4;
      return 4*((x?3-col:col)+4*(y?2-row:row))+(side^((side%2?x:y)?2:0));
    }
    const pairs=[];
    links.forEach((q,p)=>{pairs[transform(p)]=transform(q);});
    keys.push(pairs.join());
  }
  return keys.sort()[0];
}

let spare;
for (const [level,seed,pitch,gap,mark] of [[0,42,30,.3,"specs"],[1,77,36,.55,"none"],
  [2,123,30,.55,"name"],[3,126,36,.3,"none"]]) {
  const r=PuzzleLab.generate("loop",level,1,seed,{pitch,gap,bridges:1+level%2},mark);
  const bag=scatter(r.plate,seed), kit=recover(bag);
  const minimum=shortest(kit);
  assert.throws(()=>recover(bag.slice(1)));
  if (level===0) {
    const noFlags=LoopMesh.parts({...kit.layout,goal:kit.layout.start},pitch,gap);
    assert.throws(()=>recover(scatter(G.plate(noFlags),seed)),/Two sockets need flags/);
  }
  const small=p=>Math.max(...G.bounds(p.v).size)<40;
  if (spare) {
    const wrong=bag.slice();
    wrong[wrong.findIndex(small)]=spare;
    assert.throws(()=>recover(wrong),/Incompatible knobs/);
  }
  spare=bag.find(small);
  for (const i of kit.sockets) if ((kit.layout.start^kit.layout.goal)&(1<<i))
    assert.ok(!single(kit,kit.layout.start^(1<<i)),"An isolated flag turn must split the track");
  // The recipe and guide are withheld until both states and the shortest
  // distance have been recovered solely from the exported geometry.
  for (const [key,value] of Object.entries(kit.layout)) assert.equal(value,r.layout[key],key);
  near(kit.pitch,pitch); near(kit.gap,gap);
  assert.equal(minimum,r.difficulty.value);
  assert.equal(minimum,r.path.length);
  assert.equal(r.walkthrough.length,minimum+1);
  for (let mask=kit.layout.active;;mask=(mask-1)&kit.layout.active) {
    const state=mask^kit.layout.start;
    assert.equal(single(kit,state),PuzzleLab.engines.loop.legal(r.layout,state));
    if (!mask) break;
  }
  replay(r,kit);
}
const wiring=new Set();
for (const seed of [17,18,19]) {
  const r=PuzzleLab.generate("loop",1,1,seed,{},"none");
  const kit=recover(scatter(r.plate,seed));
  assert.equal(shortest(kit),6);
  wiring.add(signature(kit));
}
assert.ok(wiring.size>1,"The seed changed only the marks or board orientation");
console.log("Loop drop passed. Recovered the track, six settings and both targets from shuffled solids without a sheet.");
