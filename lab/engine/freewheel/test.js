"use strict";
// node --test lab/engine/freewheel/test.js
// A second solver written from the rules in README.md. It walks pegs on two
// plain lists and never calls the engine's own step.
const test=require("node:test"),assert=require("node:assert/strict");
const {load,rigOf}=require("../load.js"),path=require("node:path");
const made=new Map(),make=(level,seed)=>{ const k=level+"/"+seed; if (!made.has(k)) made.set(k,load(path.join(__dirname),{level,seed})); return made.get(k); };

// A board: n pegs per ring, crossings c steps apart. Each door stands between two neighbours of its ring.
function board(n,c,doorA=0,doorB=0) {
  const A=[],B=[]; for (let i=0;i<n;i++) A.push(i);
  let extra=n; for (let i=0;i<n;i++) B.push(i===0?0:i===c?c:extra++);
  const size=2*n-2,home=Array(size).fill("m"); A.forEach(x=>{ home[x]="b"; }); home[0]=home[c]="p";
  // Turn a whole ring one place. The peg that crosses the door must fit it.
  function turn(s,who,forward) {
    const list=who?B:A,door=who?doorB:doorA,stop=who?"b":"m",crossing=s[list[forward?door:(door+1)%n]];
    if (crossing===stop) return null;
    const pegs=list.map(x=>s[x]); if (forward) pegs.unshift(pegs.pop()); else pegs.push(pegs.shift());
    const out=s.slice(); list.forEach((x,i)=>{ out[x]=pegs[i]; }); return out;
  }
  const around=s=>{ const out=[]; for (const who of [0,1]) for (const f of [true,false]) { let t=s; for (let k=1;k<n;k++) { t=turn(t,who,f); if (!t) break; out.push(t); } } return out; };
  return {A,B,size,home,turn,around};
}
// Fewest pushes between two arrangements, searched from both ends. Gives up past `cap`.
function fewest(b,from,to,cap) {
  const key=s=>s.join(""),sides=[from,to].map(s=>({seen:new Map([[key(s),0]]),edge:[s]}));
  if (key(from)===key(to)) return 0;
  for (let total=1;total<=cap;total++) {
    const [x,y]=sides[0].edge.length<=sides[1].edge.length?sides:[sides[1],sides[0]],next=[]; let met=false;
    for (const s of x.edge) for (const t of b.around(s)) { const k=key(t); if (x.seen.has(k)) continue; x.seen.set(k,1); if (y.seen.has(k)) met=true; next.push(t); }
    if (met) return total; x.edge=next;
  }
  return null;
}
const spins=(b,s,who)=>(who?b.B:b.A).every(x=>s[x]!==(who?"b":"m"));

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
  const count=(a,c)=>{ const b=board(6,2,a,c),seen=new Set([b.home.join("")]),list=[b.home]; for (const s of list) for (const t of b.around(s)) { const k=t.join(""); if (!seen.has(k)) { seen.add(k); list.push(t); } } return seen.size; };
  assert.equal(count(0,0),3150); assert.equal(count(5,5),3150); assert(count(0,2)<3150,"doors at two crossings should lose some mixes");
});
test("must fail: a wrong peg at the door stops the ring, and a wrong count has no way home",()=>{
  const b=board(12,3),s=b.home.slice(); s[0]="m"; s[12]="p";
  assert.equal(b.turn(s,0,true),null); assert(b.turn(s,1,true));
  assert.equal(Freewheel.step(s,"A",1),null);
  const odd=b.home.slice(); odd[5]="m"; assert.equal(fewest(b,odd,b.home,4),null);
});

test("every peg goes in through the open middle, and the island and gate still pass over the pegs",()=>{
  const {straight}=require("../sweep.js"),{result}=make(0,42),W=Object.fromEntries(result.parts.map(p=>[p.name,PuzzleCheck.world(p)])),M=FreewheelMesh,g=M.loops(18),mid=[g.s/2,g.s/2];
  for (const kind of ["Bell 1","Mushroom 1","Pin 1"]) { const home=result.parts.find(p=>p.name===kind).center,by=q=>({dx:q[0]-home[0],dy:q[1]-home[1]});
    for (const [r,i] of [["A",1],["A",2],["B",1],["B",2]]) { const at=g[r](i); for (const q of ["Tray","Frame","Bell home","Mushroom home"]) {
      assert.equal(straight(W[kind],W[q],[0,0,-40],{poseA:{...by(mid),dz:40}}).width,0,kind+" cannot be dropped in, "+q);
      assert.equal(straight(W[kind],W[q],[at[0]-mid[0],at[1]-mid[1],0],{poseA:by(mid)}).width,0,kind+" cannot slide to its place, "+q); } } }
  for (const p of result.parts.slice(6)) for (const q of ["Island","Gate"]) assert.equal(straight(W[q],W[p.name],[0,0,60]).width,0,q+" does not clear "+p.name);
});
