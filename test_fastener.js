// Run from the repository root with node test_fastener.js. No files are written.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","lettering","engrave","labels","core","dials","fastener","motion"])
  require("./docs/"+name+".js");
const G=PuzzleGeometry;
function near(a,b,tolerance=.001) {
  if (!(Math.abs(a-b)<tolerance)) assert.fail(`${a} differs from ${b} by at least ${tolerance}`);
}

// Recover the assembly from the manifold-checked float32 coordinates used for
// STL and 3MF. Slice actual triangles, independent of the thread generator.
function assembled(p) {
  return G.assemble({...p,v:p.v.map(q=>G.sub(q,p.origin))});
}
function slice({v,f},z) {
  const edges=[];
  function cut(a,b) {
    const t=(z-a[2])/(b[2]-a[2]);
    return [a[0]+t*(b[0]-a[0]),a[1]+t*(b[1]-a[1])];
  }
  for (const [i,j,k] of f) {
    const a=v[i],b=v[j],c=v[k],x=a[2]>z,y=b[2]>z,w=c[2]>z;
    if (x===y && x===w) continue;
    const p=x!==y?cut(a,b):cut(a,c), q=y!==w?cut(b,c):cut(a,c);
    edges.push([p[0],p[1],q[0]-p[0],q[1]-p[1]]);
  }
  return edges;
}
function clearance(edges,x=0,y=0) {
  let min=Infinity;
  for (const [a,b,dx,dy] of edges) {
    const u=x-a,v=y-b,t=Math.max(0,Math.min(1,(u*dx+v*dy)/(dx*dx+dy*dy)));
    min=Math.min(min,(u-dx*t)**2+(v-dy*t)**2);
  }
  return Math.sqrt(min);
}

// First wall along each ray. Offset samples from mesh seams and layer lines.
const n=48, rays=G.range(n).map(i=>{
  const a=(i+.37)*G.tau/n;
  return [Math.cos(a),Math.sin(a)];
});
function radii(mesh,z) {
  const edges=slice(mesh,z);
  return rays.map(([x,y])=>{
    let first=Infinity;
    for (const [a,b,dx,dy] of edges) {
      const det=x*dy-y*dx, t=(a*y-b*x)/det;
      if (!(t>=0 && t<=1)) continue;
      const r=(a*dy-b*dx)/det;
      if (r>0) first=Math.min(first,r);
    }
    assert.ok(Number.isFinite(first),`missing wall at z=${z}`);
    return first;
  });
}

function checkThread(spindle,cap,seat,spec) {
  const {length,pitch,boreDepth,radialClearance}=spec;
  assert.equal(spec.hand,"right");
  near(pitch,2.4); near(length,8.4); assert.ok(radialClearance>.319 && radialClearance<.501);
  near(G.bounds(spindle.v).hi[2],seat+length);
  const {lo,hi}=G.bounds(cap.v);
  near(lo[2],seat);
  assert.ok(boreDepth-length>=.79 && hi[2]-seat-boreDepth>=1.99);
  assert.ok(Math.max(...radii(cap,seat+boreDepth-.01))<3.8+radialClearance+.08);
  assert.ok(Math.min(...radii(cap,seat+boreDepth+.01))>8);
  // The shoulder must stop the cap before it clamps a disc.
  const stop=Math.min(...radii(spindle,seat-.01)), mouth=Math.max(...radii(cap,seat+.01));
  assert.ok(stop-mouth>.6 && mouth>4.2);
  assert.ok(Math.max(...radii(spindle,seat+length-.01))<2.9);

  const layers=G.range(Math.round(n*length/pitch)).map(i=>seat+(i+.5)*pitch/n);
  const male=layers.map(z=>radii(spindle,z)), female=layers.map(z=>radii(cap,z));
  let min=Infinity;
  for (let turn=0;turn<layers.length;turn++) {
    // One CCW increment raises the cap one layer. Compare every overlapping
    // cross section in the cap's rotated frame, including the lead-ins.
    for (let i=turn;i<layers.length;i++) for (let j=0;j<n;j++) {
      const gap=female[i-turn][(j+n-turn%n)%n]-male[i][j];
      min=Math.min(min,gap);
      if (i-turn>=n && i<3*n) near(gap,radialClearance,.07);
    }
  }
  assert.ok(min>radialClearance-.08,`minimum sampled thread gap ${min} mm`);
  // A straight pull by half a pitch instead must catch two full turns.
  // This also rejects a pair of plain cylinders with a matching gap.
  for (let j=0;j<n;j++) for (const start of [n,2*n]) {
    let overlap=0;
    for (let i=start;i<start+n;i++) overlap=Math.max(overlap,male[i][j]-female[i-n/2][j]);
    assert.ok(overlap>.72-radialClearance,`insufficient engagement on ray ${j}`);
  }
  return min;
}

function verify(params,mark) {
  const r=PuzzleLab.generate("dials",1,1,42,params,mark,undefined,true);
  const {thickness,play,diameter,gap}=r.recipe.params;
  const meshes=r.plate.map(assembled), discs=meshes.slice(0,-3);
  const [spindle,cap,pin]=meshes.slice(-3);
  assert.deepEqual([spindle.name,cap.name,pin.name],["Spindle","Cap","Pin"]);
  assert.equal(discs.length,params.discs);
  const top=3+discs.length*thickness, spec=r.recipe.fastener;
  near(spec.axialPlay,.45);
  const min=checkThread(spindle,cap,top+spec.axialPlay,spec);

  // The pin head rides on the stack. The tip clears even the enlarged
  // engraved base, and the narrow upper foot clears the entire pin sweep.
  const tip=G.bounds(pin.v).lo[2], radius=([x,y])=>Math.hypot(x,y);
  const stem=Math.max(...radii(spindle,3.01));
  near(stem,5,.01);
  assert.ok(tip>1 && tip<2);
  assert.ok(Math.min(...radii(spindle,2.99))>10);
  const foot=Math.max(...radii(spindle,tip));
  const fromPin=([x,y])=>Math.hypot(x,y-20);
  const pinRadius=Math.max(...pin.v.filter(p=>p[2]<top-.01).map(fromPin));
  near(pinRadius,diameter/2);
  const head=Math.max(...pin.v.map(fromPin));
  const capRadius=Math.max(...cap.v.map(radius));
  assert.ok(foot>10 && capRadius>7);
  assert.ok(Math.min(20-head-capRadius,20-pinRadius-foot)>3);
  near(Math.min(...pin.v.filter(p=>fromPin(p)>2).map(p=>p[2])),top);

  const walls=discs.map((p,i)=>{
    const {lo,hi}=G.bounds(p.v);
    near(hi[2],top-i*thickness); near(lo[2],hi[2]-thickness);
    const edges=slice(p,p.center[2]);
    near(clearance(edges)-stem,play,.01);
    return edges;
  });
  // Sample the turn, slide and endpoint of every move.
  for (let step=0;step<r.walkthrough.length;step++) for (const t of [.28,.78,1]) {
    const pose=PuzzleMotion.pose(r,step,t);
    for (const i of [-3,-2]) {
      const p=pose.at(i), fixed=r.parts.at(i);
      assert.ok(p.v===fixed.v && p.rotate===fixed.rotate && p.invert===fixed.invert);
      assert.deepEqual(p.center,fixed.center);
    }
    const [x,y,h]=pose.at(-1).center;
    near(x,0); near(h,pin.center[2]); assert.ok(y>=20);
    for (let i=0;i<discs.length;i++) {
      const {rotate,center}=pose[i], c=Math.cos(rotate),s=Math.sin(rotate);
      const [a,b,z]=discs[i].center;
      near(center[0],a*c-b*s); near(center[1],a*s+b*c); near(center[2],z);
      // Transform the moving pin back into this disc's stationary frame.
      assert.ok(clearance(walls[i],y*s,y*c)>pinRadius+gap-.02,`pin interference at move ${step}, disc ${i}`);
    }
  }
  console.log(`Dials (${discs.length} discs, label=${mark}) passed. Minimum sampled thread gap ${min.toFixed(3)} mm.`);
}
verify({profile:"Nested",discs:2,levels:5,pairs:1,thickness:2,diameter:3,gap:.2,play:.15},"none");
verify({profile:"Nested",discs:6,levels:13,pairs:1,thickness:4,diameter:3.8,gap:.5,play:.4},"specs");

// The cap follows the pin gap in the present design. Shared version 1 links
// keep .32 mm at every gap.
for (const [gap,want] of [[.2,.32],[.4,.4],[.5,.5]]) {
  const r=PuzzleLab.generate("dials",1,1,42,{gap}), old=PuzzleLab.generate("dials",1,1,42,{gap},undefined,undefined,true);
  near(r.recipe.fastener.radialClearance,want); near(old.recipe.fastener.radialClearance,.32);
  const [spindle,cap]=r.plates.flat().map(assembled).filter(p=>p.name==="Spindle" || p.name==="Cap");
  const top=5.4+r.layout.tracks.length*r.recipe.params.thickness;
  const min=checkThread(spindle,cap,top+r.recipe.fastener.axialPlay,r.recipe.fastener);
  console.log(`Pin gap ${gap} mm, cap clearance ${want} mm passed. Minimum sampled thread gap ${min.toFixed(3)} mm.`);
}

// The pin of the present design is held by a foot under the stack and a screw
// cap above it. Check the printed triangles at both ends of every setting.
// The play under the cap lets the discs tip until they touch its rim. They
// pivot on the edge of the spindle base, and the foot of the pin drops most at
// the outermost ring. It must miss the table.
function checkFoot(r,spindle,cap,pin) {
  const reach=Math.max(...r.walkthrough.slice(0,-1).map(s=>s.parts.find(p=>p.name==="Pin").center).map(c=>Math.hypot(c[0],c[1])));
  const from=(p,y,test)=>Math.max(...p.v.filter(test).map(q=>Math.hypot(q[0],q[1]-y)));
  const seat=G.bounds(cap.v).lo[2], low=G.bounds(pin.v).lo[2];
  const hub=from(spindle,0,q=>q[2]<5.5 && q[2]>.01), rim=from(cap,0,q=>q[2]<seat+.01), foot=from(pin,20,q=>q[2]<low+3);
  const room=low-r.recipe.fastener.axialPlay/(hub+rim)*(reach+foot-hub);
  assert.ok(rim>8 && foot>4.9 && room>.8,`The foot of the pin has ${room.toFixed(2)} mm above the table.`);
  console.log(`Pin foot stays ${room.toFixed(2)} mm above the table with the discs tipped, outer ring ${reach.toFixed(1)} mm.`);
}
function checkPin(params) {
  const r=PuzzleLab.generate("dials",1,1,42,params), {diameter,gap,thickness}=r.recipe.params;
  const {pin:{length,play,radialClearance},pitch}=r.recipe.fastener;
  const parts=r.plates.flat().map(assembled), named=name=>parts.find(p=>p.name===name);
  const [spindle,cap,pin,lid]=["Spindle","Cap","Pin","Pin cap"].map(named);
  const discs=parts.filter(p=>/^Disc/.test(p.name));
  const bottom=5.4, top=bottom+discs.length*thickness;
  const home=p=>({...p,v:p.v.map(([x,y,z])=>[x,y-20,z])}), stem=home(pin), nut=home(lid);
  const wide=(p,z)=>Math.max(...radii(p,z));
  near(G.bounds(pin.v).lo[2],bottom-play-2.4); near(G.bounds(lid.v).lo[2],top);
  // Straight between the cap and the foot, and wider than every hole at both.
  for (let z=bottom;z<top;z+=.5) near(wide(stem,z+.01),diameter/2);
  const hole=Math.max(...discs.map(d=>clearance(slice(d,d.center[2]),0,20)));
  const thread=Math.max(...G.range(60).map(i=>wide(stem,top+(i+.5)*length/60)));
  assert.ok(hole-thread>Math.max(.35,radialClearance)-.03 && thread>diameter/2+gap+.48,"The thread passes the round hole and no slot.");
  assert.ok(Math.min(...radii(stem,bottom-play-1))>hole+1.5);
  const rim=nut.v.filter(p=>p[2]<top+.01).map(p=>Math.hypot(p[0],p[1])).filter(d=>d>thread+1);
  assert.ok(rim.length && Math.min(...rim)>hole+1.5,"The cap is wider than the round hole.");
  // The foot passes the spindle and clears the base. The caps pass each other.
  const far=(p,y=0)=>Math.max(...p.v.map(q=>Math.hypot(q[0],q[1]-y)));
  assert.ok(20-far(pin,20)-wide(spindle,2)>1 && 20-far(lid,20)-far(cap)>2);
  checkFoot(r,spindle,cap,pin);
  // Pushed at a height above the discs, the pin leans on the front of its cap
  // and the back of its flange. Beyond this friction no push would move it.
  const across=diameter/2+gap, reach=d=>Math.sqrt(d*d-across*across);
  const jam=h=>(reach(Math.max(...rim))+reach(Math.min(...radii(stem,bottom-play-1))))/(2*h+top-bottom);
  const height=G.bounds(lid.v).hi[2]-top;
  assert.ok(jam(height/2)>.7 && jam(height)>.5,"The pin jams when it is pushed at its cap.");
  const n=48, layers=G.range(Math.round(n*length/pitch)).map(i=>top+(i+.5)*pitch/n);
  const male=layers.map(z=>radii(stem,z)), female=layers.map(z=>radii(nut,z));
  let min=Infinity, hold=Infinity;
  for (let turn=0;turn<layers.length;turn++) for (let i=turn;i<layers.length;i++) for (let j=0;j<n;j++)
    min=Math.min(min,female[i-turn][(j+n-turn%n)%n]-male[i][j]);
  for (let j=0;j<n;j++) {
    let overlap=0;
    for (let i=n/2;i<2*n;i++) overlap=Math.max(overlap,male[i][j]-female[i-n/2][j]);
    hold=Math.min(hold,overlap);
  }
  assert.ok(min>radialClearance-.08 && hold>.72-radialClearance);
  for (let step=0;step<r.walkthrough.length;step++) for (const t of [0,.3,.8,1]) {
    const pose=PuzzleMotion.pose(r,step,t), a=pose.find(p=>p.name==="Pin"), b=pose.find(p=>p.name==="Pin cap");
    assert.deepEqual(a.center.slice(0,2),b.center.slice(0,2));
  }
  console.log(`Screwed pin, diameter ${diameter} mm and gap ${gap} mm, passed. Thread gap ${min.toFixed(3)} mm, hold ${hold.toFixed(3)} mm.`);
}
checkPin({});
for (const level of [0,3]) for (const size of [0,2]) {
  const r=PuzzleLab.generate("dials",level,size,42), parts=r.plates.flat().map(assembled);
  checkFoot(r,...["Spindle","Cap","Pin"].map(name=>parts.find(p=>p.name===name)));
}
for (const diameter of [3,3.8]) for (const gap of [.2,.5]) checkPin({diameter,gap});
