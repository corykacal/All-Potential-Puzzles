// node test_blackout.js. Recover a puzzle using only the printed shapes.
"use strict";
const assert=require("node:assert/strict");
for (const file of ["geometry","core","lettering","engrave","labels","motion","blackout-mesh","blackout","three-mf"])
  require("./docs/"+file+".js");
const G=PuzzleGeometry;
const separated=(a,b)=>[0,1,2].some(i=>a.hi[i]<b.lo[i]+.001||b.hi[i]<a.lo[i]+.001);
function near(actual,expected,tol=.002) {
  assert.ok(Math.abs(actual-expected)<tol,actual+" differs from "+expected);
}

// Drop the part names, colors and all placement data. Give each printed
// solid a new pose after serialization, including a mix of face-up and face-down.
function scatter(plate) {
  const exported=Buffer.from(puzzle3mf(plate)).toString("utf8");
  const solids=Array.from(exported.matchAll(/<mesh>(.*?)<\/mesh>/gs),([,mesh])=>({
    v:Array.from(mesh.matchAll(/<vertex x="([^"]+)" y="([^"]+)" z="([^"]+)"\/>/g),m=>m.slice(1).map(Number)),
    f:Array.from(mesh.matchAll(/<triangle v1="(\d+)" v2="(\d+)" v3="(\d+)"\/>/g),m=>m.slice(1).map(Number))
  }));
  assert.deepEqual(G.stl(solids),G.stl(plate));
  const bounds=solids.map(p=>G.bounds(p.v));
  for (const [i,b] of bounds.entries()) {
    near(b.lo[2],0);
    assert.ok(bounds.slice(0,i).every(a=>separated(a,b)),"Print parts overlap");
  }
  const bag=plate.map((p,i)=>{
    const bytes=new DataView(G.stl([p])), ids=new Map(), v=[], f=[];
    const n=bytes.getUint32(80,true), angle=1.493*(i+1);
    assert.equal(bytes.byteLength,84+50*n);
    for (let j=0;j<n;j++) {
      f.push([0,1,2].map(k=>{
        const offset=84+50*j+12+12*k;
        const [x,y,z]=[0,4,8].map(m=>bytes.getFloat32(offset+m,true));
        const key=[x,y,z].join();
        if (!ids.has(key)) {
          ids.set(key,v.length);
          const a=Math.cos(angle),b=Math.sin(angle),flip=i%2?1:-1;
          v.push([x*a-y*b*flip,x*b+y*a*flip,z*flip]);
        }
        return ids.get(key);
      }));
    }
    G.check({v,f});
    return {v,f};
  });
  const rand=PuzzleLab.random(524);
  for (let i=bag.length-1;i>0;i--) {
    const j=rand(i+1);
    [bag[i],bag[j]]=[bag[j],bag[i]];
  }
  return bag;
}

// Intersect the triangles with a horizontal plane. Each edge that crosses the
// plane contributes one vertex, shared between two neighboring triangles.
function slice({v,f},z) {
  const links=new Map();
  for (const face of f) {
    const ends=[];
    face.forEach((i,k)=>{
      const j=face[(k+1)%3], a=v[i], b=v[j];
      if ((a[2]>z)===(b[2]>z)) return;
      const t=(z-a[2])/(b[2]-a[2]), id=Math.min(i,j)*v.length+Math.max(i,j);
      if (!links.has(id)) links.set(id,{p:a.map((x,d)=>x+t*(b[d]-x)),neighbors:[]});
      ends.push(id);
    });
    if (ends.length) ends.forEach((id,i)=>links.get(id).neighbors.push(ends[1-i]));
  }
  const loops=[];
  while (links.size) {
    let id=links.keys().next().value;
    const loop=[];
    while (id!==undefined) {
      const {p,neighbors}=links.get(id);
      assert.equal(neighbors.length,2);
      loop.push(p); links.delete(id);
      id=neighbors.find(j=>links.has(j));
    }
    loops.push(loop);
  }
  return loops;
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

// Align to a vertical wall. The broader end of the tray is the underside.
// Each other plate is allowed either way up.
function register({v,f}) {
  const {lo,hi}=G.bounds(v);
  let down=0,up=0,edge=[0,0];
  for (const face of f) {
    const [a,b,c]=face.map(i=>v[i]),normal=G.cross(G.sub(b,a),G.sub(c,a));
    if (Math.abs(normal[2])<1e-8) {
      const e=[normal[0],normal[1]];
      if (Math.hypot(...e)>Math.hypot(...edge)) edge=e;
    } else if (face.every(i=>v[i][2]===lo[2])) down-=normal[2];
    else if (face.every(i=>v[i][2]===hi[2])) up+=normal[2];
  }
  const [x,y]=edge.map(a=>a/Math.hypot(...edge)), flip=up>down?-1:1;
  const points=v.map(([a,b,z])=>[a*x+b*y,(b*x-a*y)*flip,z*flip]);
  const box=G.bounds(points),[w,h,t]=box.size;
  near(w,h);
  const origin=[box.lo[0]+w/2,box.lo[1]+h/2,box.lo[2]];
  return {v:points.map(a=>G.sub(a,origin)),f,w,t};
}

function readMask(part,p,n) {
  return G.range(n*n).map(i=>
    height(part,p*(i%n-(n-1)/2),p*((n-1)/2-Math.floor(i/n)))===-Infinity?"1":"0").join("");
}
const holes=part=>slice(part,1.1).map(G.bounds).sort((a,b)=>b.size[0]-a.size[0]).slice(1);
function recover(bag) {
  const parts=bag.map(register).sort((a,b)=>b.t-a.t);
  const [tray,card]=parts;
  const aperture=holes(card)[0].size[0];
  const n=Math.round(card.w*.56/aperture)-1, p=card.w/(n+1);
  assert.ok(n>=5 && n<=8);
  const gap=tray.w-card.w-6;
  assert.ok(gap>0 && gap<Math.min(aperture,p-aperture),"Unsuitable plate clearance");
  near(tray.t,2.8+(parts.length-1)*card.t-.6);
  const masks=parts.map(part=>{
    if (part!==tray) { near(part.w,card.w); near(part.t,card.t); }
    const mask=Array(n*n).fill("0");
    for (const {lo,hi,size} of holes(part)) {
      near(size[0],.56*p); near(size[1],.56*p);
      const x=(lo[0]+hi[0])/2/p+(n-1)/2, y=-(lo[1]+hi[1])/2/p+(n-1)/2;
      near(x,Math.round(x)); near(y,Math.round(y));
      const i=n*Math.round(y)+Math.round(x);
      assert.equal(mask[i],"0");
      mask[i]="1";
    }
    assert.equal(readMask(part,p,n),mask.join(""));
    return mask.join("");
  });
  return {p,n,gap,t:card.t,masks};
}

// Generate the eight poses by transposing and reversing rows. Count
// independent alignments by filtering a list of unblocked ray indices.
function poses(mask) {
  const n=Math.sqrt(mask.length), ids=G.range(n), list=[];
  for (const flip of [false,true]) {
    let rows=ids.map(i=>mask.slice(i*n,i*n+n));
    if (flip) rows.reverse();
    for (let k=0;k<4;k++) {
      list.push(rows.join(""));
      rows=ids.map(i=>rows.map(s=>s[n-1-i]).join(""));
    }
  }
  return list;
}
function count([base,...loose]) {
  const choices=loose.map(poses);
  function visit(i,rays) {
    if (i===loose.length) return rays.length===0?1:0;
    let ways=0;
    for (const plate of choices[i])
      ways+=visit(i+1,rays.filter(j=>plate[j]==="1"));
    return ways;
  }
  return visit(0,G.range(base.length).filter(j=>base[j]==="1"));
}
function inventory(masks) {
  const shapes=masks.map(mask=>poses(mask).sort()[0]);
  return [shapes[0],...shapes.slice(1).sort()];
}
function testDeck(masks) {
  for (const mask of masks) assert.equal(new Set(poses(mask)).size,8);
  assert.equal(new Set(inventory(masks)).size,masks.length);
  const totals=masks.map(m=>m.split("1").length-1).sort((a,b)=>a-b);
  for (const [i,n] of totals.entries()) assert.equal(n,totals[0]+i);
  for (let skip=0;skip<masks.length;skip++)
    assert.equal(count(masks.filter((_,i)=>i!==skip)),0,"One of the masks is unnecessary");
  const total=count(masks);
  assert.ok(total>0 && total<8**(masks.length-1));
  return total;
}

// The tray is a hollow rim above a solid field. If a plate is low enough
// to overlap the rim, it must be completely inside the recess or outside
// the tray. All other plate pairs must have disjoint box interiors.
function checkMotion(result,{masks,n,p,t}) {
  const {walkthrough}=result;
  const finish=[];
  const spans=q=>{
    const corners=q.v.filter(([x,y])=>[0,q.size[0]].includes(x) && [0,q.size[1]].includes(y));
    assert.equal(corners.length,8);
    return corners.map(point=>q.v.indexOf(point));
  };
  const edges=result.parts.slice(1).map(spans);
  for (let step=0;step<walkthrough.length;step++) {
    for (let j=step?1:12;j<=12;j++) {
      const parts=PuzzleMotion.pose(result,step,j/12);
      assert.equal(parts.length,masks.length);
      const solids=parts.map(q=>G.assemble(q));
      const [tray,...boards]=solids.map(q=>G.bounds(q.v));
      near(tray.lo[2],0);
      for (const [i,b] of boards.entries()) {
        // A moving mask must stay rigid even while being flipped.
        const v=solids[i+1].v, original=result.parts[i+1].v;
        for (const a of edges[i]) for (const b of edges[i]) if (a<b)
          near(Math.hypot(...G.sub(v[a],v[b])),Math.hypot(...G.sub(original[a],original[b])));
        assert.ok(b.lo[2]>=-.001,"Plate passes through table");
        assert.ok(boards.slice(0,i).every(a=>separated(a,b)),"Plate collision");
        if (!separated(tray,b)) {
          assert.ok(step,"Starting pieces must be loose");
          assert.ok(b.lo[2]>=2.8-.001);
          for (const axis of [0,1]) {
            assert.ok(b.lo[axis]>=tray.lo[axis]+3-.001 && b.hi[axis]<=tray.hi[axis]-3+.001,
              "Plate crosses the tray rim");
          }
        }
        if (j===12 && step===walkthrough.length-1) {
          near(b.lo[2],2.8+i*t);
          for (const axis of [0,1]) near(b.lo[axis]+b.hi[axis],tray.lo[axis]+tray.hi[axis]);
        }
      }
      if (j===12 && step===walkthrough.length-1) {
        for (const part of solids) {
          const v=part.v.map(q=>G.sub(q,solids[0].center));
          finish.push(readMask({v,f:part.f},p,n));
        }
      }
    }
  }
  const expected=result.layout.masks.map((mask,i)=>poses(mask)[i?result.path[i-1]:0]);
  assert.deepEqual(finish,expected);
  for (let i=1;i<finish.length;i++) {
    const frame=walkthrough[i];
    const open=G.range(n*n).map(j=>finish.slice(0,i+1).every(mask=>mask[j]==="1")?"1":"0").join("");
    assert.equal(frame.layer,finish[i]);
    assert.equal(frame.through,open);
    assert.equal(frame.open,open.split("1").length-1);
  }
  let light=G.range(n*n);
  for (const [i,mask] of finish.entries()) {
    light=light.filter(j=>mask[j]==="1");
    if (i) assert.equal(walkthrough[i].open,light.length);
  }
  assert.equal(light.length,0,"A light still gets through");
}
const engine=PuzzleLab.engines.blackout;
function verify(result) {
  const deck=recover(scatter(result.plate));
  const ways=testDeck(deck.masks);
  // First consult the recipe and solver after decoding the actual kit.
  const {layout,recipe}=result, {side,count,pitch,thickness,gap}=recipe.params;
  near(deck.p,pitch); near(deck.t,thickness); near(deck.gap,gap);
  assert.equal(deck.n,side);
  assert.equal(deck.masks.length,count);
  assert.deepEqual(inventory(deck.masks),inventory(layout.masks));
  assert.equal(ways,layout.ways);
  assert.equal(ways,recipe.params.ways);
  const solution=engine.solve(layout);
  assert.equal(solution.count,ways);
  assert.equal(solution.first[0],0);
  assert.equal(solution.first.length,count);
  assert.equal(result.path.length,count-1);
  checkMotion(result,deck);
}

const build=(level,seed,params={},mark="none")=>PuzzleLab.generate("blackout",level,1,seed,params,mark);
// Seed 42 must be a reliable fallback for the entire expert menu.
// Check the masks directly without generating another set of prints.
for (const side of [5,6,7,8]) for (const count of [3,4,5]) for (const ways of [1,2,4,8,16]) {
  const layout=engine.construct({side,count,ways},42);
  assert.equal(layout.masks.length,count);
  assert.ok(layout.masks.every(m=>m.length===side*side));
  assert.equal(testDeck(layout.masks),ways);
  assert.ok(G.range(side*side).some(i=>layout.masks.every(m=>m[i]==="1")),
    "The printed pose gives away a solution");
}
for (const seed of [0,42,999999]) for (const [level,ways] of [16,8,4,1].entries()) {
  const result=build(level,seed,{},seed===42?"specs":"none");
  assert.equal(result.layout.ways,ways);
  verify(result);
}
for (const side of [5,6,7,8]) for (const count of [3,4,5]) {
  const low=(side+count)%2===0;
  const params={side,count,ways:2,pitch:low?7:11,thickness:low?2:3,gap:low?0.3:0.7};
  verify(build(2,side*count,params,"name"));
}
const example=build(1,42);
assert.deepEqual(example.layout,build(1,42,{pitch:7,thickness:3,gap:.7},"specs").layout);
const impossible={...example.layout,masks:example.layout.masks.map(mask=>"1".repeat(mask.length))};
assert.equal(count(impossible.masks),0);
const failure=engine.solve(impossible);
assert.equal(failure.count,0);
assert.equal(failure.first,undefined);
assert.throws(()=>build(0,42,{side:4}));
assert.throws(()=>build(0,42,{count:6}));
assert.throws(()=>build(0,42,{ways:3}));
console.log("Blackout passed all 60 fallback decks, shuffled STL, 3MF, independent counts, omitted-layer and motion checks.");
