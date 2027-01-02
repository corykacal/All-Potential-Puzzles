// Tests for Heartmend: a second solver, and exact sweeps of every kind of move. Run: node test.js
"use strict";
const assert=require("node:assert"),path=require("node:path");
const {load,rigOf,motion}=require("../load.js"),sweep=require("../sweep.js"),{faults}=require("../print.js");
const gap=+(process.argv[2]||.35), t0=Date.now(), {result}=load(__dirname,{seed:42,level:3,set:{clearance:gap}}), H=globalThis.Heartmend,M=globalThis.HeartMesh;
const say=(...x)=>console.log(((Date.now()-t0)/1000).toFixed(1)+"s",...x);

// 1. A second solver, from the rule alone. The ring is a list of [slice, side up]. A half is a run
// of slices that fills 180 degrees. Turning it over reverses the run and changes every side.
const W=[1,1,1,2,1,1,2,3], K=8, name=l=>{
  let r=l; const i=r.findIndex(x=>x[0]===0); if (r[i][1]) r=r.slice().reverse().map(([k,f])=>[k,1-f]);
  const j=r.findIndex(x=>x[0]===0); return [...r.slice(j),...r.slice(0,j)].map(([k,f])=>k+(f?"w":"r")).join(" "); };
const next=l=>{ const out=[]; for (let i=0;i<K;i++) { let sum=0,n=0; while (sum<6) { sum+=W[l[(i+n)%K][0]]; n++; } if (sum!==6) continue;
  const turn=[...l.slice(i),...l.slice(0,i)]; out.push([...turn.slice(0,n).reverse().map(([k,f])=>[k,1-f]),...turn.slice(n)]); } return out; };
const first=W.map((_,k)=>[k,0]),far=new Map([[name(first),0]]); let layer=[first];
for (let d=1;layer.length;d++) { const more=[]; for (const l of layer) for (const q of next(l)) { const k=name(q); if (!far.has(k)) { far.set(k,d); more.push(q); } } layer=more; }
const asList=s=>s.p.map((p,k)=>[p,k]).sort((a,b)=>a[0]-b[0]).map(([,k])=>[k,s.f[k]]);
const mine=H.explore(); assert.equal(far.size,2400); assert.equal(mine.size,2400); assert.equal(Math.max(...far.values()),20);
for (const {d,s} of mine.values()) assert.equal(far.get(name(asList(s))),d);
say("both solvers agree on all",far.size,"arrangements, hardest 20 flips");
for (let level=0;level<4;level++) for (let seed=0;seed<5;seed++) {       // solutions, without shapes
  const keep=globalThis.HeartMesh; globalThis.HeartMesh=undefined; const r=PuzzleLab.engines.heart.build({...PuzzleLab.engines.heart.defaults(level)},level,seed); globalThis.HeartMesh=keep;
  let l=r.layout.start; assert.equal(far.get(name(asList(l))),r.layout.flips); assert(!r.rig.won(l));
  for (const id of r.path) { if (id==="flip") { assert(H.clear(l)); l=H.flipped(l); } else l=H.turned(l,+id.slice(5)); }
  assert(r.rig.won(l)); assert(l.f.every(f=>!f),"ends red side up"); assert.deepEqual(l.p,H.home,"ends upright");
}
assert(!H.clear({q:0,p:[11,0,1,2,4,5,6,8],f:[0,0,0,0,0,0,0,0],b:0}),"a slice across the cut must block"); say("20 solutions replayed");

// 2. Shapes. Exact sweeps, so nothing between two steps is skipped.
const rig=rigOf(result),P=Object.fromEntries(result.parts.map(p=>[p.name,PuzzleCheck.world?PuzzleCheck.world(p):PuzzleGeometry.assemble(p)])),PI=Math.PI;
const mul=(a,b)=>[0,1,2].flatMap(i=>[0,1,2].map(j=>a[3*i]*b[j]+a[3*i+1]*b[3+j]+a[3*i+2]*b[6+j]));
const spin=(axis,a,q)=>{ const {m}=motion({rotate:a,axis}); return {matrix:mul(m,q.matrix),t:[0,1,2].map(i=>m[3*i]*q.t[0]+m[3*i+1]*q.t[1]+m[3*i+2]*q.t[2])}; };
const state=(k,p,f,b=0)=>({q:0,p:H.home.map((h,i)=>i===k?p:h),f:H.home.map((_,i)=>i===k?f:0),b}), at=(n,s)=>spin(Z,-PI/12,rig.pose(s)[n]);   // drawn with the cut along x
const turn=(a,b,axis,angle,pa,pb)=>sweep.turn(P[a],P[b],{axis,pivot:[0,0,0],angle},{poseA:pa,poseB:pb}).width;
const Z=[0,0,1],Y=[0,1,0], halves=k=>["Red "+(k+1),"White "+(k+1)], fixed=["Hub back","Hub front","Axle","Plug back","Plug front"], sprung=k=>k in M.click;
const bad=[]; let n=0;
for (const k of Object.keys(P)) if (!/Peg [^1]|front/.test(k)) { const f=faults(result.parts.find(p=>p.name===k)).faults; if (f.length) bad.push(k+" prints badly: "+JSON.stringify(f[0])); } say("every shape sliced for printing");
// Ring and hub, every slice, both ways up, a full turn. Only a spring may touch, by its own bump.
let click=9;
for (let k=0;k<K;k++) for (const f of [0,1]) for (const a of halves(k)) { const s=state(k,0,f,f);
  for (const b of fixed) { const w=turn(a,b,Z,2*PI,at(a,s),at(b,s)),spring=a[0]==="W"&&sprung(k)&&b[0]==="H"; n++; if (spring) click=Math.min(click,w); if (w>(spring?.72:0)) bad.push("ring turn: "+a+(f?" turned over":"")+" meets "+b+" by "+w); }
  if (a[0]==="W"&&sprung(k)) for (let p=0;p<12;p++) for (const b of ["Hub back","Hub front"]) { const q=state(k,p,f),w=sweep.resting(P[a],P[b],{poseA:at(a,q),poseB:at(b,q)}); if (w) bad.push(a+" does not rest in its click at "+p+" on "+b+", "+w); } }
say(n,"full turns of a slice round the hub swept, every spring clicks over at least",click.toFixed(2),"mm and rests free at all 12 stops"); if (click<.4) bad.push("weak click");
// Turning over.
for (const a of ["Hub front","Plug front"]) for (const b of ["Hub back","Axle","Plug back"]) { const s=H.solved,w=turn(a,b,Y,2*PI,at(a,s),at(b,s)); if (w) bad.push("flip: "+a+" meets "+b+" by "+w); }
let margin=9; for (let k=0;k<K;k++) for (const f of [0,1]) for (const a of halves(k)) for (let p=0;p+W[k]<=6;p++) { const {matrix:m,t}=at(a,state(k,p,f)); for (const v of P[a].v) margin=Math.min(margin,m[3]*v[0]+m[4]*v[1]+m[5]*v[2]+t[1]); }
if (margin<.1) bad.push("a slice reaches over the cut"); say("flip runs free, slices stay",margin.toFixed(2),"mm off the cut");
let weak=9,where=""; const hold=(what,w)=>{ if (w<weak) { weak=w; where=what; } if (w<.6) bad.push(what+" is stopped by only "+w+" mm"); }, tell=x=>{ say(x+", weakest stop",weak.toFixed(2),"mm,",where); weak=9; };
for (let k=0;k<K;k++) for (const f of [0,1]) for (let p=0;p<12;p++) if (p<6&&p+W[k]>6 || p+W[k]>12) for (const way of [.5,-.5]) { const s=state(k,p,f);
  hold("flip over slice "+(k+1)+" at "+p,Math.max(...halves(k).map(a=>turn("Hub front",a,Y,way,at("Hub front",s),at(a,s))))); }
tell("a slice across the cut always locks it");
for (let k=0;k<K;k++) for (const f of [0,1]) { const s=state(k,1,f); for (let i=0;i<12;i++) for (const up of [-.9,0,.9]) { const by=[8*Math.cos(i*PI/6),8*Math.sin(i*PI/6),8*up]; if (by[1]<-7) continue;     // straight down the open end is the next test
    const q=halves(k); hold("pulling slice "+(k+1)+" toward "+30*i+" degrees",Math.max(...q.map(x=>sweep.straight(P[x],P["Hub back"],by,{poseA:at(x,s),poseB:at("Hub back",s)}).width))); }
  for (const by of [[0,0,8],[0,0,-8]]) hold("lifting slice "+(k+1),Math.max(...halves(k).map(q=>sweep.straight(P[q],P["Hub back"],by,{poseA:at(q,s),poseB:at("Hub back",s)}).width))); }
tell("slices cannot be pulled out of one half");
// The halves stand crossed at any angle. Push each slice at the end of its groove round, out of it.
for (let deg=10;deg<=170;deg+=10) for (let k=0;k<K;k++) for (const f of [0,1]) for (const [p,way] of [[6,-1],[12-W[k],1]]) { const s=state(k,p,f),a=deg*PI/180,axis=[Math.sin(a),0,Math.cos(a)];
  hold("slice "+(k+1)+" out of halves crossed at "+deg,Math.max(...halves(k).map(q=>turn(q,"Hub back",axis,way*PI,spin(Y,a,at(q,s)),at("Hub back",s))))); }
tell("no slice leaves while the halves stand crossed");
for (const [q,rest] of [["Plug back",["Hub back","Hub front","Axle"]],["Axle",["Hub back","Hub front"]]]) for (const b of rest) { const w=sweep.straight(P[q],P[b],[0,0,40],{poseA:at(q,H.solved),poseB:at(b,H.solved)}).width; if (w>(q==="Axle"?0:.3)) bad.push("assembly: "+q+" meets "+b+" by "+w); }
for (const [a,b,by] of [["Hub front","Axle",[0,-5,0]],["Hub back","Axle",[0,5,0]]]) hold(a+" off the axle",sweep.straight(P[a],P[b],by,{poseA:at(a,H.solved),poseB:at(b,H.solved)}).width);
tell("axle and plugs drop in from above, and the axle holds both halves");
for (const b of bad.slice(0,25)) console.log("BAD",b); console.log(bad.length?bad.length+" faults":"all good"); process.exitCode=bad.length?1:0;
