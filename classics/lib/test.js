// node --test classics/lib/test.js. Everything stays in memory.
"use strict";
const test=require("node:test"), assert=require("node:assert/strict");
const {spawnSync}=require("node:child_process");
require("../../docs/geometry.js"); require("../../docs/core.js");
require("./solid.js");
const G=PuzzleGeometry,S=PuzzleSolid,tau=2*Math.PI;
const near=(a,b,e=1e-6)=>assert.ok(Math.abs(a-b)<=e,a+" differs from "+b);
const ngon=(r,n)=>n/2*r*r*Math.sin(tau/n);
const ring=(R,r,n=72,x=0,y=0)=>S.difference(S.disc(x,y,R,n),S.disc(x,y,r,n));
const volume=slabs=>G.check(S.layers(slabs));

test("known areas and volumes",()=>{
  const box=S.rect(0,0,10,10);
  near(volume([{z0:0,z1:3,region:box}]),300);
  near(volume([{z0:0,z1:2,region:box},{z0:2,z1:5,region:S.rect(2,2,6,6)}]),248);
  near(volume([{z0:0,z1:4,region:ring(10,6)}]),4*(ngon(10,72)-ngon(6,72)),.05);
  // Overlapping slabs are a union. A stacked copy adds only height.
  near(volume([{z0:0,z1:3,region:box},{z0:1,z1:5,region:box}]),500);
  near(S.area(S.union(box,S.rect(5,5,15,15))),175);
  near(S.area(S.difference(box,S.rect(5,5,15,15))),75);
  near(S.area(S.intersection(box,S.rect(5,5,15,15))),25);
  assert.deepEqual(S.intersection(box,S.rect(20,20,30,30)),[]);
  // Even-odd: a loop inside a loop is a hole, twice covered is empty.
  near(S.area([...box,...S.rect(2,2,4,4)]),96);
  near(S.area(S.transform(box,{rotate:.7,dx:3,dy:-50})),100,2e-3);
  near(S.area(S.offset(box,1,360)),100+40+Math.PI,1e-3);
  near(S.area(S.offset(box,-1)),64);
  // Two 10 x 2 bars share a unit square inside the bend. Round ends and elbow.
  near(S.area(S.stroke([[0,0],[10,0],[10,10]],2,360)),39+1.25*Math.PI,1e-3);
});

test("coincident and nearly coincident outlines stay closed",()=>{
  const a=S.disc(0,0,20,180),b=ring(20,15,180),c=S.transform(a,{rotate:tau/360});
  for (const d of [0,1e-5,1e-4,3e-4,1e-3,.01]) volume([{z0:0,z1:2,region:a},
    {z0:2,z1:4,region:S.transform(b,{dx:d})},{z0:4,z1:5,region:S.difference(c,S.disc(0,0,3))}]);
});

test("pinches, separate bodies, cavities and bad input name the place",()=>{
  const a=S.rect(0,0,5,5),b=S.rect(5,5,9,9);
  assert.throws(()=>S.layers([{z0:0,z1:2,region:S.union(a,b)}]),/pinched along the edge \(5, 5, 0\)/);
  assert.throws(()=>S.layers([{z0:0,z1:2,region:a},{z0:2,z1:4,region:S.rect(5,0,9,5)}]),/pinched along the edge \(5, .*2\)/);
  assert.throws(()=>S.layers([{z0:0,z1:2,region:a},{z0:2,z1:4,region:b}]),/pinched at the point \(5, 5, 2\)/);
  assert.throws(()=>S.layers([{z0:0,z1:2,region:a},{z0:3,z1:4,region:a}]),/2 separate shells/);
  assert.throws(()=>S.layers([{z0:0,z1:1,region:a},{z0:1,z1:2,region:S.difference(a,S.rect(1,1,4,4))},
    {z0:2,z1:3,region:a}]),/sealed cavity of 9.00/);
  assert.throws(()=>S.layers([{z0:0,z1:1,region:[[0,0],[1,0],[1,1]]}]),/array of loops/);
  assert.throws(()=>S.layers([{z0:1,z1:1,region:a}]),/z0 below z1/);
  assert.throws(()=>S.disc(0,0,NaN)&&S.area(S.disc(0,0,NaN)),/not a number/);
});

// Random shapes, several slabs. Shapely works from raw coordinates with its
// own boolean code and must agree on every area.
const random=PuzzleLab.random(7), u=(a,b)=>a+(b-a)*random(1e6)/1e6;
function shape() {
  const x=u(-40,40),y=u(-40,40),n=72+36*random(4);
  switch (random(5)) {
    case 0: return S.disc(x,y,u(3,25),n);
    case 1: { const R=u(6,30); return [...S.disc(x,y,R,n),...S.disc(x,y,R-u(1,5),n)]; }
    case 2: return S.transform(S.rect(-u(1,20),-u(1,20),u(1,20),u(1,20)),{rotate:random(2)*u(0,6),dx:x,dy:y});
    case 3: { // Gear profile
      const teeth=8+random(20),r=u(8,20);
      return [Array.from({length:4*teeth},(_,i)=>{
        const q=r+(i%4<2?2:0),a=tau*i/(4*teeth); return [x+q*Math.cos(a),y+q*Math.sin(a)];
      })];
    }
    default: return S.rect(random(20)-20,random(20)-20,random(20)+1,random(20)+1); // Shared lines
  }
}
test("random unions, differences and solids agree with shapely",{timeout:120000},t=>{
  const jobs=[];
  for (let i=0;i<120;i++) {
    const list=Array.from({length:2+random(7)},shape);
    const op=["union","difference","intersection"][i%3], sub=op==="intersection"?list.slice(0,2):list;
    jobs.push({op,list:sub,got:S.area(S[op](...sub))});
  }
  let solids=0,pinched=0;
  for (let i=0;i<60;i++) {
    const list=Array.from({length:3+random(4)},shape), base=S.rect(-70,-70,70,70);
    const slabs=[{z0:0,z1:2,region:base},...list.map((region,k)=>({z0:2+(k>>1),z1:3+(k>>1),region}))];
    let mesh;
    // Random upper slabs can float. Every refusal must be one of ours.
    try { mesh=S.layers(slabs); } catch (e) { assert.match(e.message,/separate shells|pinched/); pinched++; continue; }
    solids++;
    jobs.push({op:"solid",list,got:G.check(mesh)-2*140*140});
  }
  const py=`
import json,sys
from shapely.geometry import Polygon
from shapely.ops import unary_union
def region(r):
    p=Polygon()
    for l in r: p=p.symmetric_difference(Polygon(l).buffer(0))
    return p
out=[]
for j in json.load(sys.stdin):
    r=[region(x) for x in j["list"]]
    if j["op"]=="union": g=unary_union(r).area
    elif j["op"]=="difference": g=r[0].difference(unary_union(r[1:])).area
    elif j["op"]=="intersection": g=r[0].intersection(r[1]).area
    else: g=sum(unary_union(r[i:i+2]).area for i in range(0,len(r),2))
    out.append(g)
print(json.dumps(out))`;
  const run=spawnSync(process.platform==="win32"?"py":"python3",[...(process.platform==="win32"?["-3"]:[]),"-B","-c",py],
    {input:JSON.stringify(jobs),encoding:"utf8",maxBuffer:1e8});
  assert.equal(run.status,0,run.stderr||String(run.error));
  const want=JSON.parse(run.stdout);
  let worst=0;
  jobs.forEach((j,i)=>{ worst=Math.max(worst,Math.abs(j.got-want[i])); near(j.got,want[i],.05); });
  t.diagnostic(jobs.length+" cases, "+solids+" solids, "+pinched+" refused, worst difference "+worst.toExponential(2)+" mm2");
  assert.ok(solids>15);
});

test("thousands of edges within two seconds",t=>{
  const gear=(n,r,x)=>[Array.from({length:12*n},(_,i)=>{
    const a=tau*i/(12*n),q=r+1.5*Math.sin(n*a); return [x+q*Math.cos(a),q*Math.sin(a)];
  })];
  const walls=[];
  for (let i=0;i<18;i++) for (let j=0;j<18;j++) walls.push(random(2)
    ?S.rect(i*9-80,j*9-80,i*9-69.5,j*9-78.5):S.rect(i*9-80,j*9-80,i*9-78.5,j*9-69.5));
  let start=performance.now();
  const maze=S.union(...walls);
  t.diagnostic("union of 324 walls "+(performance.now()-start).toFixed(0)+" ms, "+maze.flat().length+" points");
  start=performance.now();
  const mesh=S.layers([{z0:0,z1:2,region:S.rect(-90,-90,100,100)},{z0:2,z1:6,region:maze},
    {z0:2,z1:4,region:gear(40,50,0)},{z0:2,z1:5,region:gear(60,60,10)},
    ...[20,35,50,65].map(r=>({z0:2,z1:3,region:ring(r,r-4,180,5,5)}))]);
  const ms=performance.now()-start;
  G.check(mesh);
  t.diagnostic("slab solid "+ms.toFixed(0)+" ms, "+mesh.f.length+" triangles");
  assert.ok(ms<2000,"took "+ms);
});

const C=require("./check.js"),E=require("./export.js");
const box=(x0,y0,z0,x1,y1,z1)=>S.layers([{z0,z1,region:S.rect(x0,y0,x1,y1)}]);
const moved=(m,pose)=>{
  const c=Math.cos(pose.rotate||0),s=Math.sin(pose.rotate||0);
  return {v:m.v.map(([x,y,z])=>[c*x-s*y+(pose.dx||0),s*x+c*y+(pose.dy||0),z+(pose.dz||0)]),f:m.f};
};
const distance=(p,q)=>Math.hypot(...p.map((x,i)=>x-q[i]));

test("overlaps are found whichever way the faces line up",()=>{
  const a=box(0,0,0,10,10,10), yes={
    corner:box(9,9,9,20,20,20), sameSection:box(5,0,0,15,10,10), copy:box(0,0,0,10,10,10),
    swallowed:box(3,3,3,6,6,6), swallowing:box(-5,-5,-5,20,20,20), flushInside:box(0,0,0,4,4,4),
    cross:box(4,-5,0,6,15,10), skewer:box(4,4,-9,6,6,30), sliver:box(9.9,0,0,20,10,10)};
  for (const [name,b] of Object.entries(yes)) for (const [p,q] of [[a,b],[b,a]]) {
    const hit=C.overlap(p,q); assert.ok(hit,name);
    for (const m of [p,q]) for (let k=0;k<3;k++) {
      const xs=m.v.map(v=>v[k]); assert.ok(hit.point[k]>=Math.min(...xs)+.0199 && hit.point[k]<=Math.max(...xs)-.0199,name);
    }
    assert.equal(C.clearance(p,q),0,name);
  }
});

test("touching parts and near misses are not overlaps",()=>{
  const a=box(0,0,0,10,10,10), no={
    face:[box(10,0,0,20,10,10),0], partFace:[box(10,3,3,20,15,7),0], edge:[box(10,10,0,20,20,10),0],
    corner:[box(10,10,10,20,20,20),0], stacked:[box(2,2,10,8,8,12),0], noise:[box(9.99,0,0,20,10,10),0],
    gap:[box(10.05,0,0,20,10,10),.05], diagonal:[box(13,14,0,20,20,10),5]};
  for (const [name,[b,gap]] of Object.entries(no)) for (const [p,q] of [[a,b],[b,a]]) {
    assert.equal(C.overlap(p,q),null,name); near(C.clearance(p,q),gap,1e-9);
  }
  // A peg in its own hole, tight and loose, and one pressed in too fat.
  const plate=S.layers([{z0:0,z1:8,region:S.difference(S.rect(-20,-20,20,20),S.disc(0,0,5,96))}]);
  const peg=r=>S.layers([{z0:-3,z1:12,region:S.disc(0,0,r,96)}]);
  assert.equal(C.overlap(plate,peg(5)),null); assert.equal(C.overlap(plate,peg(4.8)),null);
  near(C.clearance(plate,peg(4.8)),.2*Math.cos(tau/192),1e-3);
  assert.ok(C.overlap(plate,peg(5.1))); assert.ok(C.overlap(plate,peg(4.8),{dx:.35}));
  assert.equal(C.overlap(plate,peg(4.8),{dx:.19}),null);
});

test("a thousand turned boxes agree with exact separating axes",()=>{
  const r=PuzzleLab.random(7),u=()=>r(1e6)/1e6, axes=[[1,0,0],[0,1,0],[0,0,1]],{dot,cross}=G;
  const cube=box(-1,-1,-1,1,1,1); let hits=0,clear=0;
  for (let i=0;i<1000;i++) {
    const axis=[u()-.5,u()-.5,u()-.5],pose={rotate:6*u(),axis,dx:4*u()-2,dy:4*u()-2,dz:4*u()-2},poseA={rotate:6*u(),pivot:[1,2]};
    const corner=(p,j)=>{ // Rodrigues, written independently of check.js
      const k=(p.axis||[0,0,1]).map((x,_,a)=>x/Math.hypot(...a)),o=p.pivot||[0,0],q=[j&1?1:-1,j&2?1:-1,j&4?1:-1].map((x,n)=>x-(o[n]||0));
      const c=Math.cos(p.rotate),s=Math.sin(p.rotate),w=cross(k,q),d=dot(k,q)*(1-c);
      return q.map((x,n)=>x*c+w[n]*s+k[n]*d+(o[n]||0)+[p.dx||0,p.dy||0,p.dz||0][n]);
    };
    const [P,Q]=[poseA,pose].map(p=>[...Array(8).keys()].map(j=>corner(p,j)));
    const edges=V=>[1,2,4].map(j=>V[j].map((x,k)=>(x-V[0][k])/2)),a=edges(P),b=edges(Q);
    let gap=-Infinity;
    for (const n of [...a,...b,...a.flatMap(x=>b.map(y=>cross(x,y)))]) {
      const l=Math.hypot(...n); if (l<1e-6) continue;
      const [p,q]=[P,Q].map(V=>V.map(v=>dot(v,n)/l));
      gap=Math.max(gap,Math.min(...p)-Math.max(...q),Math.min(...q)-Math.max(...p));
    }
    const hit=C.overlap(cube,cube,pose,{poseA}),d=C.clearance(cube,cube,pose,{poseA});
    if (gap>0) { clear++; assert.equal(hit,null); assert.ok(d>=gap-1e-9,d+" under "+gap); }
    else { assert.equal(d,0); if (gap<-.06) { hits++; assert.ok(hit,"missed depth "+-gap); } }
  }
  assert.ok(hits>100 && clear>100,hits+" deep, "+clear+" clear");
});

test("sweeps catch what the end poses hide",()=>{
  const wall=box(10,-5,0,11,5,10),puck=box(0,-1,2,2,1,4),ends=[{dx:0},{dx:20}];
  assert.equal(C.sweep(wall,puck,ends),null);
  const steps=C.path(puck,ends,.5),hit=C.sweep(wall,puck,steps);
  assert.equal(steps.length,41); near(steps[hit.index].dx,8.5,1e-9);
  assert.equal(C.sweep(wall,puck,C.path(puck,[{},{dz:10},{dx:20,dz:10},{dx:20}],.5)),null);
  // A bar swinging about a pin. No point may move more than the step.
  const bar=box(0,-1,0,30,1,3),turn={rotate:Math.PI/2,pivot:[0,0]},swing=C.path(bar,[{},turn],.25);
  const tips=swing.map(p=>moved({v:[[30,1,0]],f:[]},p).v[0]);
  for (let i=1;i<tips.length;i++) assert.ok(distance(tips[i],tips[i-1])<=.2501);
  assert.ok(C.sweep(box(15,15,0,18,18,3),bar,swing)); assert.equal(C.sweep(box(23,23,0,26,26,3),bar,swing),null);
  // Both move: side by side they never meet, head on they do.
  assert.equal(C.sweep(puck,puck,steps.map(p=>[{...p,dy:3},p])),null);
  assert.ok(C.sweep(puck,puck,steps.map(p=>[{dx:20-p.dx},p])));
  assert.throws(()=>C.path(bar,[turn,{rotate:2,pivot:[5,0]}]),/different lines/);
});

test("meshed gears: right phase clears, half a tooth out collides, hundreds of poses",()=>{
  const teeth=16,m=2,R=teeth*m/2;
  const outline=S.layers([{z0:0,z1:5,region:[[...Array(teeth*12).keys()].map(i=>{
    const a=tau*i/(teeth*12),r=R+.85*m*Math.cos(teeth*a); return [r*Math.cos(a),r*Math.sin(a)];
  })]}]);
  const at=(t,out=0)=>[{rotate:t},{rotate:Math.PI+tau/teeth/2+out-t,dx:2*R+.6}];
  const poses=[...Array(300).keys()].map(i=>at(i*tau/teeth/300)),t0=performance.now();
  assert.equal(C.sweep(outline,outline,poses),null);
  const time=performance.now()-t0; console.log("300 gear poses, "+2*outline.f.length+" triangles: "+time.toFixed(0)+" ms");
  assert.ok(time<5000);
  assert.ok(C.overlap(outline,outline,at(0,tau/teeth/2)[1],{poseA:at(0)[0]}));
});

test("engine parts, all pairs and export",()=>{
  const c=PuzzleLab.colors,base=G.part("Base",box(0,0,0,30,20,4),c[0],[0,0,2]);
  const a=G.part("A",box(0,0,0,10,10,5),c[1],[-5,0,6.5]),b=G.part("B",box(0,0,0,10,10,5),c[2],[5,0,6.5],.0,true);
  assert.deepEqual(C.collisions([base,a,b]),[]);
  assert.deepEqual(C.collisions([base,a,b].map(p=>G.assemble(p))),[]);
  const hits=C.collisions([base,a,b],{B:{dx:-1,dz:-.5}});
  assert.deepEqual(hits.map(h=>h.a+h.b).sort(),["AB","BaseB"]);
  assert.deepEqual(C.collisions([base,a,b],{B:{dx:-1}},{ignore:[["B","A"]]}),[]);
  assert.throws(()=>C.collisions([a,b],{C:{}}),/No part named C/);
  assert.throws(()=>C.overlap({v:a.v,f:a.f.map(t=>[...t].reverse())},b),/outward/);
  const stl=E.stl([base,a,b]),view=new DataView(stl.buffer);
  assert.equal(view.getUint32(80,true),base.f.length+a.f.length+b.f.length);
  assert.equal(stl.length,84+50*view.getUint32(80,true));
  // Volume read back from the STL bytes, whole plate.
  let volume=0;
  for (let o=84;o<stl.length;o+=50) {
    const p=[0,1,2].map(i=>[0,1,2].map(k=>view.getFloat32(o+12+12*i+4*k,true)));
    volume+=G.dot(p[0],G.cross(p[1],p[2]))/6;
  }
  near(volume,30*20*4+2*500,.01);
  const zip=Buffer.from(E.threeMF([base,a,b]));
  assert.equal(zip.toString("latin1",0,2),"PK"); assert.equal(zip.toString("latin1").match(/<object /g).length,3);
  const leak={...a,f:a.f.slice(1)}; assert.throws(()=>E.stl([leak]));
  assert.throws(()=>E.save([a],"kit.obj"),/\.stl or \.3mf/);
});

test("render refuses names that match nothing before starting Blender",()=>{
  const {render}=require("./render.js"),parts=[{name:"Tray",...box(0,0,0,9,9,3)}];
  for (const bad of [{hide:["Lid"]},{lift:{Lid:3}},{coat:{"Gear*":"gold"}}])
    assert.throws(()=>render({parts,out:"never.png",...bad}),/No part named/);
  assert.throws(()=>render({parts,out:"never.png",paint:[{part:"Tray",z:2,coat:"ice"}]}),/no level faces/);
  assert.throws(()=>render({parts,out:"never.png",hide:["T*"]}),/Nothing left/);
});
