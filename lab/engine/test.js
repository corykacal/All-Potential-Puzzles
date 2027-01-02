// The checker checked: shapes and motions whose answers are known by hand.
// node lab/engine/test.js
"use strict";
const assert=require("node:assert"),{load}=require("./load.js"),{faults}=require("./print.js"),{assembly,play}=require("./fit.js"),{straight,turn,resting}=require("./sweep.js");
const S=PuzzleSolid,G=PuzzleGeometry,C=PuzzleCheck;
let n=0; const test=(name,f)=>{ f(); n++; console.log("ok  "+name); };
const near=(a,b,e,m)=>assert(Math.abs(a-b)<=e,(m||"")+" "+a+" is not within "+e+" of "+b);
const volume=({v,f})=>f.reduce((s,[a,b,c])=>s+G.dot(v[a],G.cross(v[b],v[c]))/6,0);
const slab=(x,y,z,w,d,h)=>S.layers([{region:S.rect(x,y,x+w,y+d),z0:z,z1:z+h}]);
const part=(name,mesh,center)=>{ const lo=[0,1,2].map(i=>Math.min(...mesh.v.map(p=>p[i]))),hi=[0,1,2].map(i=>Math.max(...mesh.v.map(p=>p[i]))); return G.part(name,mesh,"#eeaa3d",center||lo.map((x,i)=>(x+hi[i])/2)); };
const kinds=p=>faults(p).faults.map(f=>f.kind).join(" ");

test("Kernel volumes: chamfer, dome, dovetail",()=>{
  near(volume(S.stack([{region:S.rect(0,0,10,10),z0:0,z1:10,c0:1,c1:1}])),1000-2*(4*.5*10-4/3*.5*2),1e-3,"chamfer");
  const hex=[Array.from({length:6},(_,i)=>[20*Math.cos(i*Math.PI/3),20*Math.sin(i*Math.PI/3)])],top=(x,y)=>Math.sqrt(40*40-x*x-y*y)-20; let sum=0; const k=.1;
  for (let x=-20;x<20;x+=k) for (let y=-20;y<20;y+=k) if (S.within(hex,x+k/2,y+k/2)) sum+=top(x+k/2,y+k/2)*k*k;
  near(volume(S.stack([{region:hex,z0:0,z1:top,step:2}])),sum,sum*.004,"dome");
});
test("Print faults are found, and good shapes pass",()=>{
  assert.equal(kinds(part("Box",slab(0,0,0,20,20,10))),"");
  const bridge=w=>S.layers([{region:[...S.rect(0,0,5,10),...S.rect(5+w,0,10+w,10)],z0:0,z1:8},{region:S.rect(0,0,10+w,10),z0:8,z1:11}]);
  assert.equal(kinds(part("Bridge 12",bridge(12))),""); assert.match(kinds(part("Bridge 30",bridge(30))),/bridge/);
  assert.match(kinds(part("Mushroom",S.layers([{region:S.rect(0,0,5,5),z0:0,z1:8},{region:S.rect(-5,-5,10,10),z0:8,z1:11}]))),/overhang/);
  assert.match(kinds(part("Thin",slab(0,0,0,20,.8,10))),/thin/);
});
test("A part that starts in mid air is an island",()=>{
  const leg=S.rect(0,0,5,10),hang=S.rect(10,0,14,10);
  assert.match(kinds(part("Table",S.layers([{region:leg,z0:0,z1:8},{region:[...leg,...hang],z0:8,z1:12},{region:S.rect(0,0,25,10),z0:12,z1:15}]))),/island/);
});
test("Straight pushes",()=>{
  const A=slab(0,0,0,10,10,5);
  const r=straight(A,slab(30,6,0,5,20,5),[30,0,0]); near(r.width,4,.2); near(r.at,20,1e-6);
  for (const [b,by] of [[slab(30,6,0,5,20,5),[19,0,0]],[slab(30,6,0,5,20,5),[-30,0,0]],[slab(20,10.3,0,5,20,5),[30,0,0]],[slab(10,0,0,5,10,5),[0,8,0]],[slab(0,0,-5,10,10,5),[0,8,0]],[slab(10,0,0,5,10,5),[-3,0,0]]]) assert.equal(straight(A,b,by).width,0);
  near(straight(A,slab(10,0,0,5,10,5),[3,0,0]).at,0,1e-6);
});
test("Turns about any line",()=>{
  const arm=slab(5,-2,0,15,4,5),post=slab(-1.5,15,0,3,3,5),at=Math.PI/2-Math.atan2(2,15)-Math.atan2(1.5,15);
  near(turn(arm,post,{angle:2*Math.PI/3}).at,at,.01); assert.equal(turn(arm,post,{angle:at-.02}).width,0);
  assert.equal(turn(arm,post,{angle:-2*Math.PI/3}).width,0); near(turn(arm,post,{angle:-6}).at,Math.PI*2-Math.PI/2-Math.atan2(2,15)-Math.atan2(1.5,15),.01);
  assert.equal(turn(arm,slab(-1.5,20.4,0,3,3,5),{angle:3}).width,0);
  near(turn(slab(0,5,-2,5,15,4),slab(0,-1.5,15,5,3,3),{axis:[1,0,0],angle:2}).at,at,.01);
});
test("Turns agree with fine stepping on a toothed pair",()=>{
  const wheel=(r,R,k,z)=>S.layers([{region:[Array.from({length:4*k},(_,i)=>{ const a=(i+.5)*Math.PI/2/k,q=i%4<2?R:r; return [q*Math.cos(a),q*Math.sin(a)]; })],z0:z,z1:z+4}]);
  const a=wheel(12,16,5,0),peg=slab(14,-1,-1,4,2,6);
  const exact=turn(a,peg,{angle:2},{poseA:{rotate:Math.PI/5}}); let step=null;
  for (let t=0;t<2 && step===null;t+=.004) if (C.overlap(peg,a,{rotate:Math.PI/5+t},{tol:.02})) step=t;
  near(exact.at,step,.02);
});
test("Overlap at rest",()=>{
  const A=slab(0,0,0,10,10,5); near(resting(A,slab(9,0,0,5,10,5)),1,.2); assert.equal(resting(A,slab(10,0,0,5,10,5)),0); assert(resting(A,slab(3,3,1,2,2,2))>1.5);
});
// A bolt that can pass only while the gate is raised.
function toy({gate=5,slot=.4}={}) {
  const parts=[part("Floor",slab(-5,-25,-3,60,60,3)),part("Bolt",slab(0,0,0,10,10,5)),part("Gate",slab(20,-gate,0,4,2*gate,5)),
    part("Wall",slab(-5,10+slot,0,60,4,5))];
  const pose=({a,b})=>({Bolt:{dx:20*a+10*(a>0)},Gate:{dy:b?-15:0}});
  const go=(id,to,path)=>({id,to,path});
  return {parts,rig:{start:{a:0,b:0},solution:["lower","bolt"],won:s=>s.a===1,pose,
    moves:s=>[s.b?go("lift",{...s,b:0},[{},{Gate:{dy:0}}]):go("lower",{...s,b:1},[{},{Gate:{dy:-15}}]),...(s.b?[s.a?go("back",{...s,a:0},[{},{Bolt:{dx:0}}]):go("bolt",{...s,a:1},[{},{Bolt:{dx:30}}])]:[])],
    blocked:s=>s.b?[]:[{id:"ram",path:[{},{Bolt:{dx:s.a?0:30}}]}]}};
}
test("A sound toy passes, with every ram stopped",()=>{
  const {parts,rig}=toy(),r=play(parts,rig); assert(r.ok,JSON.stringify(r.faults)); assert(r.won); assert.equal(r.places,4); assert.equal(r.stopped,2); near(r.weakest.width,5,.2);
  const a=assembly(parts); assert(a.ok); assert.equal(a.base,"Floor");
});
test("A gate that barely reaches counts as a cheat",()=>{
  const {parts,rig}=toy({gate:.2}); assert.match(play(parts,rig).faults.map(f=>f.kind).join(" "),/cheat/);
});
test("A legal move that rubs plastic counts as a jam",()=>{
  const {parts,rig}=toy({slot:-.4}); const r=play(parts,rig); assert.match(r.faults.map(f=>f.kind).join(" "),/jam|overlap/);
});
test("A cage that cannot open is reported stuck",()=>{
  const ball=part("Ball",slab(5,5,5,5,5,5)),shell=part("Shell",S.layers([{region:S.rect(0,0,15,15),z0:0,z1:3},{region:S.difference(S.rect(0,0,15,15),S.rect(3,3,12,12),S.rect(7,-1,9,4)),z0:3,z1:12},{region:S.rect(0,0,15,15),z0:12,z1:15}]));
  const r=assembly([ball,shell]); assert(!r.ok); assert.deepEqual(r.stuck.sort(),["Ball","Shell"]);
});
test("Website puzzles go together",()=>{
  for (const id of ["relay","sliders","tilt","comb"]) assert(assembly(load(id).result.parts).ok,id);
});
console.log(n+" tests passed");
