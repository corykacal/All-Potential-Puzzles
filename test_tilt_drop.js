// node test_tilt_drop.js. Recover the whole game from the exported
// solids alone. No printer, friction or impact claims.
"use strict";
const assert=require("node:assert/strict");
for (const file of ["geometry","core","tilt-mesh","tilt","lettering","engrave","labels","three-mf","diagrams","motion"])
  require("./docs/"+file+".js");
const G=PuzzleGeometry, eps=.001;
const near=(a,b)=>assert.ok(Math.abs(a-b)<eps,a+" differs from "+b);
const norm=p=>Math.hypot(...p);
const unit=p=>p.map(a=>a/norm(p));
global.document={createElement:()=>({append(){}})};
function sheet(r) {
  const svg=[];
  PuzzleDiagrams(r,{replaceChildren(){},append(f){svg.push(f.innerHTML);}});
  assert.equal(svg.length,2);
  return svg;
}

// Check the entire plate at exported precision. Strip names, colors and
// poses from single-part STLs. Spin, flip, tumble and shuffle the solids.
function scatter(plate,seed) {
  const xml=Buffer.from(puzzle3mf(plate)).toString();
  const objects=Array.from(xml.matchAll(/<mesh>(.*?)<\/mesh>/gs),([,mesh])=>({
    v:Array.from(mesh.matchAll(/<vertex x="([^"]+)" y="([^"]+)" z="([^"]+)"\/>/g),m=>m.slice(1).map(Number)),
    f:Array.from(mesh.matchAll(/<triangle v1="(\d+)" v2="(\d+)" v3="(\d+)"\/>/g),m=>m.slice(1).map(Number))
  }));
  assert.deepEqual(G.stl(objects),G.stl(plate));
  const boxes=objects.map(p=>G.bounds(p.v));
  for (const [i,b] of boxes.entries()) {
    near(b.lo[2],0);
    assert.ok(b.hi[0]<=220 && b.hi[1]<=220);
    for (const a of boxes.slice(0,i)) assert.ok([0,1].some(k=>a.hi[k]<b.lo[k] || b.hi[k]<a.lo[k]));
  }
  const random=PuzzleLab.random(seed);
  const bag=plate.map((p,i)=>{
    const bytes=new DataView(G.stl([p])), ids=new Map(),v=[],f=[];
    const angle=random(360)*Math.PI/180, c=Math.cos(angle),s=Math.sin(angle),flip=(i+seed)%2?1:-1;
    const axis=random(3), n=bytes.getUint32(80,true);
    assert.equal(bytes.byteLength,84+50*n);
    for (let j=0;j<n;j++) f.push([0,1,2].map(k=>{
      const xyz=[0,4,8].map(d=>bytes.getFloat32(96+50*j+12*k+d,true)), id=xyz.join();
      if (!ids.has(id)) {
        const [x,y,z]=xyz,q=[x*c-y*s*flip,x*s+y*c*flip,z*flip];
        ids.set(id,v.length);
        v.push([...q.slice(axis),...q.slice(0,axis)]);
      }
      return ids.get(id);
    }));
    G.check({v,f});
    return {v,f};
  });
  for (let i=bag.length-1;i>0;i--) {
    const j=random(i+1);
    [bag[i],bag[j]]=[bag[j],bag[i]];
  }
  return bag;
}

// The thin axis is normal to the broad faces. Both sides of a puck work.
function flat({v,f}) {
  const {lo,size}=G.bounds(v),d=size.indexOf(Math.min(...size));
  const [x,y,z]=[(d+1)%3,(d+2)%3,d];
  const points=v.map(p=>[p[x]-lo[x]-size[x]/2,p[y]-lo[y]-size[y]/2,p[z]-lo[z]]);
  return {v:points,f,t:size[z],r:Math.max(...points.map(([a,b])=>Math.hypot(a,b)))};
}

// Minimum distance from the puck axis to an edge of this polygonal ring.
// Measure the exported chords so any in-plane spin is covered.
function inradius(p,z) {
  const rim=p.v.filter(a=>Math.abs(a[2]-z)<eps && Math.hypot(a[0],a[1])>1);
  assert.ok(rim.length>12);
  rim.sort((a,b)=>Math.atan2(a[1],a[0])-Math.atan2(b[1],b[0]));
  return Math.min(...rim.map((a,i)=>{
    const b=rim[(i+1)%rim.length];
    return (a[0]*b[1]-a[1]*b[0])/norm(G.sub(a,b));
  }));
}

// For either face down, a wall touches the wide rim above the bevel.
// A flat side can settle farther than a vertex. Allow that offset on
// both axes, plus rounding, before checking coverage by the flat face.
function coverMargin(p,pitch) {
  return Math.min(...[0,p.t].map(z=>{
    const stop=inradius(p,z ? p.t-.75 : .75);
    assert.ok(stop>0 && stop<pitch/2);
    const offset=pitch/2-stop+eps;
    return inradius(p,z)-.30*pitch-Math.SQRT2*offset;
  }));
}

// A wider bevel passes the nominal gap test but leaves some of the ring
// outside the flat face at a corner. The 72 sides include normals 45° apart.
const face=G.circle(4.758), side=G.circle(5.9);
const shaved=flat(G.loft([face,0],[side,.75],[side,7.25],[face,8]));
assert.ok(inradius(shaved,0)>.30*13+Math.SQRT2*(6.5-shaved.r));
assert.ok(coverMargin(shaved,13)<-Math.SQRT2*eps);

// The deep playable face has one V-notch, unlike the shallow underside
// lettering. Use the apex to orient the whole tray in sheet coordinates.
function tray({v,f,t,r}) {
  near(t,8.8);
  const side=r*Math.SQRT2;
  const flip=v.some(p=>Math.abs(p[2]-2.8)<eps)?1:-1;
  const points=v.map(([x,y,z])=>[x,flip*y,flip===1?z:t-z]);
  const apex=points.filter(([x,y,z])=>Math.abs(Math.hypot(x,y)-side/2)<eps && Math.abs(z-5.8)<eps);
  assert.equal(apex.length,1);
  const [a,b]=unit(apex[0].slice(0,2));
  const positions=points.map(([x,y,z])=>[x*b-y*a+side/2,side/2-(x*a+y*b),z]);
  const surface=f.filter(face=>face.some(i=>positions[i][2]>1));
  // Intersect vertical rays with the actual triangle tops.
  function height(x,y) {
    let high=-Infinity;
    for (const [i,j,k] of surface) {
      const [ox,oy,oz]=positions[i],p=positions[j],q=positions[k];
      const dx=p[0]-ox,dy=p[1]-oy,ex=q[0]-ox,ey=q[1]-oy,det=dx*ey-dy*ex;
      if (Math.abs(det)<1e-9) continue;
      const m=((x-ox)*ey-(y-oy)*ex)/det,n=((y-oy)*dx-(x-ox)*dy)/det;
      if (m>=-1e-6 && n>=-1e-6 && m+n<=1.000001)
        high=Math.max(high,oz+m*(p[2]-oz)+n*(q[2]-oz));
    }
    return high;
  }
  for (const d of [-1,1]) near(height(side/2+6*d,.1),t);
  // Every triangle rising above the floor must miss the open cell prisms.
  // This checks the full swept lane and a vertical lift/reset at either end.
  const raised=surface.filter(face=>face.some(i=>positions[i][2]>2.8+eps))
    .map(face=>G.bounds(face.map(i=>positions[i])));
  function clear(x,y,pitch) {
    const r=pitch/2-eps;
    return raised.every(({lo,hi})=>hi[0]<=x-r || lo[0]>=x+r || hi[1]<=y-r || lo[1]>=y+r);
  }
  // Collect vertices from both the bevel and the bottom of each mark.
  // Ignore engravings on the underside. A triangle lies in a disk when
  // all three vertices do, so these bounds apply to the full mark.
  const grooves=surface.filter(face=>face.some(i=>positions[i][2]<2.8-eps) &&
    face.every(i=>positions[i][2]>1)).map(face=>face.map(i=>positions[i]));
  return {side,height,clear,grooves};
}

function recover(bag) {
  assert.equal(bag.length,5);
  const [board,...pucks]=bag.map(flat).sort((a,b)=>b.r-a.r);
  const {side,height,clear,grooves}=tray(board),radius=pucks[0].r;
  const n=Math.floor((side-9)/(4*radius)), pitch=(side-9)/(2*n), gap=pitch/2-radius;
  assert.ok(gap>=.25-eps && gap<=.6+eps);
  for (const p of pucks) {
    near(p.r,radius); near(p.t,8);
    assert.ok(coverMargin(p,pitch)>0,"The flat puck face must cover either mark");
  }
  const offset=(i,j)=>3+i*(3+n*pitch)+(j+.5)*pitch;
  const center=(i,k)=>[offset(i%2,k%n),offset(i>>1,Math.floor(k/n))];
  const start=[],goal=[],rooms=[];
  for (let i=0;i<4;i++) {
    const rings=[],flags=[];
    rooms.push(G.range(n).map(row=>G.range(n).map(col=>{
      const k=row*n+col,[x,y]=center(i,k),z=height(x,y);
      if (z>5) { near(z,8.8); return "#"; }
      assert.ok(clear(x,y,pitch),"Tray intrudes into a lane");
      if (z<2.7) {
        near(z,2.3);
        // A 0.5 mm deep pennant with a left pole. Check both the
        // filled portion and the empty space underneath the cloth.
        const probe=(dx,dy)=>height(x+dx*pitch,y+dy*pitch);
        for (const dx of [-.12,.02,.16]) near(probe(dx,-.13),2.3);
        near(probe(-.12,.19),2.3);
        near(probe(.12,.19),2.8);
        near(probe(-.24,.19),2.8);
        flags.push(k);
        return ".";
      }
      near(z,2.8);
      const ring=height(x+.3*pitch-.75,y);
      if (ring<2.7) {
        near(ring,2.3); rings.push(k);
        for (const a of G.range(8).map(j=>j*Math.PI/4))
          near(height(x+(.3*pitch-.75)*Math.cos(a),y+(.3*pitch-.75)*Math.sin(a)),2.3);
      } else near(ring,2.8);
      return ".";
    }).join("")));
    assert.equal(rings.length,1,"Each maze needs one circular start");
    assert.equal(flags.length,1,"Each maze needs one flag");
    start.push(rings[0]); goal.push(flags[0]);
  }
  const marks=[...start.map((k,i)=>center(i,k)),...goal.map((k,i)=>center(i,k))];
  for (const triangle of grooves) {
    assert.ok(triangle.every(([,,z])=>z>=2.3-eps && z<=2.8+eps));
    assert.ok(marks.some(([u,v])=>triangle.every(([x,y])=>Math.hypot(x-u,y-v)<=.30*pitch+eps)),
      "A recessed mark sticks out from under the puck");
  }
  // Check the walls at actual edges, including both sides of the dividers.
  for (const [i,room] of rooms.entries()) for (let k=0;k<n*n;k++) {
    if (room[Math.floor(k/n)][k%n]!==".") continue;
    const [x,y]=center(i,k);
    for (const [dx,dy] of Object.values(delta)) {
      const open=room[Math.floor(k/n)+dy]?.[k%n+dx]===".";
      for (const d of [-.05,.05])
        near(height(x+dx*(pitch/2+d),y+dy*(pitch/2+d)),open || d<0?2.8:8.8);
    }
  }
  assert.ok(start.every((k,i)=>k!==goal[i]));
  return {n,pitch,gap,side,center,rooms,start,goal};
}

// Now that the solids have supplied both positions, independently
// check that the four large dots on each picture agree with them.
function compareSheet({n,pitch,side,center,rooms,start,goal},pictures) {
  function read(svg) {
    const cells=[];
    for (const [,cx,cy,r] of svg.matchAll(/<circle cx="([^"]+)" cy="([^"]+)" r="([^"]+)"/g)) {
      if (+r<.35*pitch) continue;
      const i=Number(cx>side/2)+2*Number(cy>side/2);
      assert.equal(cells[i],undefined);
      cells[i]=G.range(n*n).find(k=>norm(G.sub(center(i,k),[+cx,+cy]))<eps);
      assert.equal(rooms[i][Math.floor(cells[i]/n)]?.[cells[i]%n],".");
    }
    assert.equal(Object.keys(cells).length,4);
    return cells;
  }
  assert.deepEqual(pictures.map(read),[start,goal]);
}

const delta={U:[0,-1],D:[0,1],L:[-1,0],R:[1,0]};
function move({n,rooms},state,d) {
  const [dx,dy]=delta[d];
  return state.map((k,i)=>{
    let x=k%n,y=Math.floor(k/n);
    while (rooms[i][y+dy]?.[x+dx]===".") { x+=dx; y+=dy; }
    return y*n+x;
  });
}
function distance(kit) {
  const queue=[[kit.start,0]],seen=new Set();
  for (const [state,d] of queue) {
    const key=state.join();
    if (key===kit.goal.join()) return d;
    if (seen.has(key)) continue;
    seen.add(key);
    for (const tilt in delta) queue.push([move(kit,state,tilt),d+1]);
  }
}

// Recover the tray frame from three corners as it tips. In that frame each
// puck must stay flat in the full swept lane from its start to the first wall.
function replay(r,kit) {
  const {side,center,pitch,gap}=kit;
  const ids=[[0,0,0],[side,0,0],[0,side,0]].map(q=>r.parts[0].v.findIndex(p=>norm(G.sub(p,q))<eps));
  assert.ok(ids.every(i=>i>=0));
  let state=kit.start;
  for (let step=0;step<=r.path.length;step++) {
    const d=r.path[step-1], next=step?move(kit,state,d):state;
    if (step) assert.notDeepEqual(state,next);
    let previous=0;
    for (const t of step?[.1,.3,.5,.8,.9,1]:[1]) {
      const [board,...pucks]=PuzzleMotion.pose(r,step,t).map(p=>G.assemble(p));
      const [o,a,b]=ids.map(i=>board.v[i]), right=unit(G.sub(a,o)), up=unit(G.sub(b,o)), axis=G.cross(right,up);
      near(norm(G.sub(a,o)),side); near(norm(G.sub(b,o)),side); near(G.dot(right,up),0);
      if (t<1) {
        const [dx,dy]=delta[d];
        assert.ok(right[2]*dx-up[2]*dy<-.01,"Wrong edge lowered");
        near(right[2]*dy+up[2]*dx,0);
      }
      if (t===1) near(axis[2],1);
      assert.equal(pucks.length,4);
      let travel=0, longest=0;
      pucks.forEach((p,i)=>{
        const points=p.v.map(v=>{
          const q=G.sub(v,o);
          return [G.dot(q,right),side-G.dot(q,up),G.dot(q,axis)];
        });
        const {lo,hi,size}=G.bounds(points);
        near(lo[2],2.8); near(hi[2],10.8);
        const from=center(i,state[i]),to=center(i,next[i]);
        // Undo the tray pose. No puck may change shape or roll onto its edge.
        points.forEach(([x,y,z],j)=>{
          const v=r.parts[i+1].v[j];
          near(x-lo[0],v[0]); near(hi[1]-y,v[1]); near(z-lo[2],v[2]);
        });
        for (const k of [0,1]) {
          near(size[k],pitch-2*gap);
          assert.ok(lo[k]>=Math.min(from[k],to[k])-pitch/2+gap-eps);
          assert.ok(hi[k]<=Math.max(from[k],to[k])+pitch/2-gap+eps);
          travel=Math.max(travel,Math.abs((lo[k]+hi[k])/2-from[k]));
          longest=Math.max(longest,Math.abs(to[k]-from[k]));
          if (t===1) near((lo[k]+hi[k])/2,to[k]);
        }
      });
      assert.ok(travel+eps>=previous);
      if (t===.5) assert.ok(travel>eps && travel<longest-eps);
      previous=travel;
    }
    state=next;
  }
  assert.deepEqual(state,kit.goal);
}

for (const [level,seed,pitch,gap,mark] of [[0,42,13,.25,"specs"],[1,77,18,.6,"none"],
    [2,123,13,.6,"name"],[3,126,18,.25,"none"]]) {
  const r=PuzzleLab.generate("tilt",level,1,seed,{pitch,gap},mark);
  const bag=scatter(r.plate,seed), kit=recover(bag);
  assert.throws(()=>recover(bag.slice(1)));
  const minimum=distance(kit);
  // Withhold the pictures, recipe and walkthrough until after recovery.
  const pictures=sheet(r);
  compareSheet(kit,pictures);
  assert.throws(()=>compareSheet(kit,pictures.slice().reverse()));
  if (level===0) {
    // A previous-generation tray only had rings and depended on its sheet.
    const old=G.plate(TiltMesh.parts(kit.rooms,kit.start,pitch,gap,kit.goal));
    assert.throws(()=>recover(scatter(old,seed)),/one flag/);
    // Putting the flag on top of the start erases the only reset cue.
    const missing=G.plate(TiltMesh.parts(kit.rooms,kit.goal,pitch,gap,kit.goal,true));
    assert.throws(()=>recover(scatter(missing,seed)),/one circular start/);
  }
  near(kit.pitch,pitch); near(kit.gap,gap);
  for (const k of ["rooms","start","goal"]) assert.deepEqual(kit[k],r.layout[k]);
  assert.equal(minimum,r.path.length);
  assert.equal(r.walkthrough.length,minimum+1);
  assert.equal(r.difficulty.value,minimum);
  replay(r,kit);
}

// Keep the level, print settings and label fixed. Compare the recovered
// wall patterns, so changing only the two symbols cannot pass this test.
const boards=new Set();
for (const seed of [17,18,19,20]) {
  const r=PuzzleLab.generate("tilt",1,1,seed,{},"none");
  const kit=recover(scatter(r.plate,seed));
  assert.equal(distance(kit),r.path.length);
  boards.add(kit.rooms.flat().join());
}
assert.ok(boards.size>1,"Every seed exported the same walls");
console.log("Tilt drop passed at all four print extremes. Recovered paths, starts, flags and shortest solutions from anonymous solids without a sheet.");
