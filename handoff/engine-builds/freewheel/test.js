"use strict";
// node --test lab/engine/freewheel/test.js
// A second solver written from the rules in README.md. It walks pegs on two
// plain lists and never calls the engine's own step.
const test=require("node:test"),assert=require("node:assert/strict");
const {load}=require("../load.js");
const made=new Map(),make=(level,seed)=>{ const k=level+"/"+seed; if (!made.has(k)) made.set(k,load(__dirname,{level,seed})); return made.get(k); };

// A board: n pegs per ring, crossings c steps apart. Door 0 is the gap just before the first crossing,
// door 1 the gap just after it, and so on round the ring.
function board(n,c,doorA=0,doorB=0) {
  const A=[],B=[]; for (let i=0;i<n;i++) A.push(i);
  let extra=n; for (let i=0;i<n;i++) B.push(i===0?0:i===c?c:extra++);
  const size=2*n-2,home=Array(size).fill("m"); A.forEach(x=>{ home[x]="b"; }); home[0]=home[c]="p";
  // Turn a whole ring one place. The peg that crosses the door must fit it.
  function turn(s,who,forward) {
    const list=who?B:A,door=who?doorB:doorA,stop=who?"b":"m",crossing=s[list[forward?(door+n-1)%n:door]];
    if (crossing===stop) return null;
    const pegs=list.map(x=>s[x]); if (forward) pegs.unshift(pegs.pop()); else pegs.push(pegs.shift());
    const out=s.slice(); list.forEach((x,i)=>{ out[x]=pegs[i]; }); return out;
  }
  const around=s=>{ const out=[]; for (const who of [0,1]) for (const f of [true,false]) { let t=s; for (let k=1;k<n;k++) { t=turn(t,who,f); if (!t) break; out.push(t); } } return out; };
  return {A,B,size,home,turn,around};
}
// Fewest pushes between two arrangements, searched from both ends. Gives up past `cap`.
function fewest(b,from,to,cap) {
  const key=s=>s.join(""),sides=[from,to].map(s=>({seen:new Set([key(s)]),edge:[s]}));
  if (key(from)===key(to)) return 0;
  for (let total=1;total<=cap;total++) {
    const [x,y]=sides[0].edge.length<=sides[1].edge.length?sides:[sides[1],sides[0]],next=[]; let met=false;
    for (const s of x.edge) for (const t of b.around(s)) { const k=key(t); if (x.seen.has(k)) continue; x.seen.add(k); if (y.seen.has(k)) met=true; next.push(t); }
    if (met) return total; x.edge=next;
  }
  return null;
}
const spins=(b,s,who)=>(who?b.B:b.A).every(x=>s[x]!==(who?"b":"m"));
const reached=b=>{ const seen=new Set([b.home.join("")]),list=[b.home]; for (const s of list) for (const t of b.around(s)) { const k=t.join(""); if (!seen.has(k)) { seen.add(k); list.push(t); } } return seen.size; };

test("starts hold ten bells, ten mushrooms and two pins, and the same seed repeats",()=>{
  for (let level=0;level<4;level++) for (const seed of [42,7]) {
    const {cells,pushes}=make(level,seed).result.layout,n=k=>[...cells].filter(x=>x===k).length;
    assert.deepEqual([n("b"),n("m"),n("p")],[10,10,2]); assert(pushes.length>0);
  }
  assert.deepEqual(load(__dirname,{level:2,seed:5}).result.layout,load(__dirname,{level:2,seed:5}).result.layout);
});
test("every stored start is brought home by its stored pushes, and only the last one wins",()=>{
  const b=board(12,3); let n=0; make(0,42);
  for (const list of Freewheel.table) for (const text of list) {
    const {cells,pushes}=Freewheel.read(text); let s=[...cells]; n++;
    pushes.forEach((q,i)=>{ assert(!(spins(b,s,0)&&spins(b,s,1)),"already won before push "+(i+1)); for (let k=0;k<q.steps;k++) { s=b.turn(s,q.ring==="B"?1:0,q.way>0); assert(s,"push "+(i+1)+" meets a wrong peg"); } });
    assert.equal(s.join(""),b.home.join("")); assert(spins(b,s,0)&&spins(b,s,1));
  }
  assert(n>300);
});
test("the stored solutions of the near starts are the shortest there are",()=>{
  const b=board(12,3); make(0,42);
  for (const [level,take] of [[0,40],[1,12]]) for (const text of Freewheel.table[level].slice(0,take)) { const {cells,pushes}=Freewheel.read(text); assert.equal(fewest(b,[...cells],b.home,pushes.length),pushes.length,text); }
});
test("only one arrangement lets both rings spin",()=>{
  // Small copy of the board, every arrangement listed: rings of 6, crossings 2 apart.
  const b=board(6,2),all=[]; (function put(s,left){ if (s.length===b.size) return all.push(s); for (const k of "bmp") if (left[k]) put([...s,k],{...left,[k]:left[k]-1}); })([],{b:4,m:4,p:2});
  assert.equal(all.length,3150); assert.equal(all.filter(s=>spins(b,s,0)&&spins(b,s,1)).length,1);
});
test("both doors at one crossing reach every mix, doors at two crossings do not",()=>{
  assert.equal(reached(board(6,2,0,0)),3150); assert.equal(reached(board(6,2,1,1)),3150);
  assert(reached(board(6,2,0,2))<3150,"doors at two crossings should lose some mixes");
});
test("a smaller board of 14 pegs also keeps every mix solvable",()=>{ assert.equal(reached(board(8,3)),84084); });
test("must fail: a wrong peg at the door stops the ring, and a wrong count has no way home",()=>{
  const b=board(12,3),s=b.home.slice(); make(0,42); s[11]="m"; s[12]="b";
  assert.equal(b.turn(s,0,true),null); assert(b.turn(s,0,false)); assert.equal(Freewheel.step(s,"A",1),null); assert(Freewheel.step(s,"A",-1));
  const odd=b.home.slice(); odd[5]="m"; assert.equal(fewest(b,odd,b.home,4),null);
});

// The push that turns a full ring, from the forces on each foot. Every peg pushes the next one along the
// line between their centres, and the outer wall answers with a normal force and friction.
function push(g,mu,rub) {
  const N=12,sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],unit=a=>a.map(x=>x/Math.hypot(...a)),dot=(a,b)=>a[0]*b[0]+a[1]*b[1],angle=(a,b)=>Math.acos(Math.min(1,dot(a,b))); let worst=0;
  for (let t=0;t<1;t+=.05) {
    const P=[],T=[]; for (let i=0;i<N;i++) { P.push(g.track("A",i,t).at); T.push(unit(sub(g.track("A",i,t+1e-4).at,g.track("A",i,t-1e-4).at))); }
    for (let lead=0;lead<N;lead++) { let C=0; for (let k=0;k<N-1;k++) {
      const i=(lead-k+N)%N,into=angle(unit(sub(P[i],P[(i+N-1)%N])),T[i]),on=angle(unit(sub(P[(i+1)%N],P[i])),T[i]);
      // Feet that do not roll also rub on each other, which turns the push towards the wall.
      const phi=rub==="all"?Math.atan(mu):Math.atan(mu*Math.sin(into)),a=into+phi,o=k?on-phi:0,free=Math.cos(a)-mu*Math.sin(a);
      if (free<=0) return Infinity; C=(C*(Math.cos(o)+mu*Math.abs(Math.sin(o)))+1)/free;
    } worst=Math.max(worst,C); }
  }
  return worst;
}
test("a full ring does not lock round its corners at the friction of printed plastic",()=>{
  make(0,42); const round=FreewheelMesh.loops(18),sharp=FreewheelMesh.loops(18,1);
  assert(Number.isFinite(push(round,.6,"all")),"worst case locks below friction 0.6"); assert.equal(push(round,.7,"all"),Infinity);
  assert(push(round,.3)<100 && push(round,.4)<250); assert(push(sharp,.4)>1.5*push(round,.4),"rounder corners should push easier");
});
test("the page can play every push of a solution, and no two feet meet on the way",()=>{
  const {result}=make(1,42),last=result.walkthrough.length-1; let near=Infinity,jump=0;
  for (let s=1;s<=last;s++) { let before=null; for (let k=0;k<=40;k++) {
    const at=PuzzleRig.pose(result,s,k/40).filter(p=>/^(Bell|Mushroom|Pin) \d/.test(p.name)).map(p=>p.center); assert.equal(at.length,22);
    at.forEach((p,i)=>{ if (before) jump=Math.max(jump,Math.hypot(p[0]-before[i][0],p[1]-before[i][1])); for (let j=0;j<i;j++) near=Math.min(near,Math.hypot(p[0]-at[j][0],p[1]-at[j][1])); }); before=at;
  } }
  assert(near>17.7,"two feet come within "+near.toFixed(2)+" mm"); assert(jump<4,"a peg jumps "+jump.toFixed(1)+" mm between two pictures");
});
test("every spacing builds at the tightest and the loosest gap, and seed 7 loads at every size",()=>{
  make(0,42);
  for (const pitch of [16,17,18,19,20]) for (const clearance of [.2,.55]) assert.equal(FreewheelMesh.board({pitch,clearance}).parts.length,5);
  for (const size of [0,1,2]) assert.equal(load(__dirname,{level:3,seed:7,size,set:{clearance:.55}}).result.parts.length,27);
});
test("feet keep their distance from each other at every moment",()=>{
  make(0,42); const g=FreewheelMesh.loops(18),foot=2*FreewheelMesh.sizes({pitch:18,clearance:.35}).foot; let inside=Infinity,across=Infinity;
  for (let t=0;t<=1;t+=.01) for (let i=0;i<12;i++) { const p=g.track("A",i,t).at,d=q=>Math.hypot(p[0]-q[0],p[1]-q[1]); inside=Math.min(inside,d(g.track("A",i+1,t).at)); for (const j of [1,2,4,5,6,7,8,9,10,11]) across=Math.min(across,d(g.track("B",j,0).at)); }
  assert(inside>foot+.08 && across>foot+.15,"gaps "+(inside-foot).toFixed(2)+" and "+(across-foot).toFixed(2));
});
