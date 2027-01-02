// Tests for Moonlock. node lab/engine/moonlock/test.js
// The second solver below is written from the rules in README.md. It works on strings
// of bites and single steps of a breadth-first search, and shares no code with the engine.
"use strict";
const assert=require("node:assert"),{load,rigOf}=require("../load.js");
let n=0; const test=(name,f)=>{ const t=Date.now(); f(); n++; console.log("ok  "+name+" ("+(Date.now()-t)+" ms)"); };
const six=[0,1,2,3,4,5];

// A moon is a ring of six letters, read clockwise from the side that faces outward.
// b is a bite, w is whole. One click to the right moves the last letter to the front.
const click=s=>s[5]+s.slice(0,5), OUT=0,NEXT=2,LID=3,PREV=4;
const clockwise=bites=>six.map(k=>bites[(6-k)%6]?"b":"w").join("");
const turnBy=(s,k)=>{ for (let i=0;i<k;i++) s=click(s); return s; };
function second(moons) {
  const open=m=>m.every(s=>s[LID]==="b"), may=(m,i)=>m[(i+5)%6][NEXT]==="b" && m[(i+1)%6][PREV]==="b";
  let front=[moons],seen=new Set([moons.join()]);
  for (let d=0;front.length;d++) {
    if (front.some(open)) return {turns:d,seen:seen.size};
    const next=[];
    for (const m of front) for (const i of six) if (may(m,i)) for (let k=1,s=m[i];k<6;k++) {
      s=click(s); const q=m.slice(); q[i]=s; const key=q.join(); if (!seen.has(key)) { seen.add(key); next.push(q); }
    }
    front=next;
  }
  return null;
}
const {result}=load(__dirname,{seed:42,level:1}), K=globalThis.Moonlock, M=globalThis.MoonlockMesh;
const letters=layout=>layout.moons.map(m=>turnBy(clockwise(m.bites),m.start));

test("The second solver finds the same shortest number of turns",()=>{
  assert.equal(second(letters(result.layout)).turns,result.metric[0]);
  const rand=PuzzleLab.random(5);
  for (const level of [0,2]) { const [a,b,f]=K.levels[level],g=K.search(a,b,f,1,rand(99999)); assert.equal(second(letters({moons:g.moons.map((bites,i)=>({bites,start:g.start[i]}))})).turns,g.deepest); }
});
test("The known example takes eleven turns from its hardest start",()=>{
  const V=["100010","101011","110010","110010","100101","100110"].map(s=>K.views([...s].map(Number)));
  const r=K.explore(V); assert.equal(r.deepest,11); assert.equal(r.count,7475);
});
test("The listed solution wins, and no step is spare",()=>{
  const rig=rigOf(result); let s=rig.start;
  rig.solution.forEach(id=>{ assert(!rig.won(s)); const m=rig.moves(s).find(m=>m.id===id); assert(m,id); s=m.to; }); assert(rig.won(s));
});
test("A set with an unbitten moon can never open",()=>{
  const moons=letters(result.layout); moons[2]="wwwwww"; assert.equal(second(moons),null);
});
// The plastic in plan view. Two neighbours at every pair of angles, 6 degrees apart.
// If they do not touch, one of them is within half a click of showing its bite. Then
// rounding both to the nearest click is always a legal position, so stopping half-way or
// turning two moons at once opens no new way.
function pairs(a,b,c) {
  const S=PuzzleSolid,A=M.face(a,c),B=M.face(b,c),away=(bites,t,to)=>Math.min(...six.filter(k=>bites[k]).map(k=>{ const x=((t+60*k-to)%360+360)%360; return Math.min(x,360-x); }));
  const line=(r,t,x)=>r[0].map(([p,q])=>{ const u=t*Math.PI/180; return [p*Math.cos(u)-q*Math.sin(u)+x,p*Math.sin(u)+q*Math.cos(u)]; });
  const turns=Array.from({length:60},(_,i)=>6*i),PA=turns.map(t=>line(A,t,0).filter(p=>p[0]>15)),PB=turns.map(t=>line(B,t,M.D).filter(p=>p[0]<M.D-15));
  const RA=turns.map(t=>[line(A,t,0)]),RB=turns.map(t=>[line(B,t,M.D)]); let worst=0,free=0;
  turns.forEach((t,i)=>turns.forEach((u,j)=>{
    if (PA[i].some(p=>S.within(RB[j],...p)) || PB[j].some(p=>S.within(RA[i],...p))) return;
    free++; worst=Math.max(worst,Math.min(away(a,t,0),away(b,u,180)));
  }));
  return {worst,free};
}
test("Half-way stops and two moons at once open no new way",()=>{
  const m=result.layout.moons; for (const i of [0,2,4]) { const r=pairs(m[i].bites,m[i+1].bites,.35); assert(r.free>50); assert(r.worst<30,"a pair is free "+r.worst+" degrees from both bites"); }
});
test("The same test catches moons that are bitten too deep",()=>{
  const m=result.layout.moons, r=pairs(m[0].bites,m[1].bites,5); assert(r.worst>=30);
});
console.log(n+" tests passed");
