// Tests for Key Bunch: node lab/engine/keybunch/test.js
//   1. a second solver, written from the rules in README.md with sets of ring
//      heights and half steps, agrees with the first on every key set there is
//      for the four levels, and each of them can be solved
//   2. solutions replay on the rig, backwards too, and only the gold key leaves
//   3. the real outlines, with a ring that leans and keys that are loose in
//      their grooves, keep the whole way out, on a loose print and on a worn one
//   4. moving two keys as one reaches no new place
//   5. no leaning or loose play gets another key off
//   6. cases that must fail do fail
"use strict";
const assert=require("node:assert"),{load,rigOf}=require("../load.js");
// test_site.js runs the same checks on the files of the website.
const from=process.argv.includes("--site")?"keybunch":__dirname;
const engine=seed=>level=>load(from,{seed,level}).result;

// ---- 1. Second solver. Places are strings, heights are Sets, and a key moves
// half a stop at a time. At a half stop the ring touches both stops. The third
// key is gold. Past its last stop it is off. Past theirs, the other two have a
// tooth that no ring height clears.
function second(q,{pairs=false,whole=false}={}) {
  const L=q.stops,all=new Set(Array.from({length:q.levels},(_,h)=>h));
  const fit=(i,s)=>s>=L?(i===2?all:new Set()):new Set([...all].filter(h=>h>=q.keys[i].lo[s] && h<=q.keys[i].hi[s]));
  const both=(a,b)=>new Set([...a].filter(h=>b.has(h)));
  const at=(i,half)=>half%2?both(fit(i,(half-1)/2),fit(i,(half+1)/2)):fit(i,half/2);
  const ok=p=>p.every(x=>x>=0 && x<=2*L) && p.reduce((s,x,i)=>both(s,at(i,x)),all).size>0;
  const hands=[[1,0,0],[0,1,0],[0,0,1],...(pairs?[[1,1,0],[1,0,1],[0,1,1]]:[])];
  // Distance counts slides: a new slide each time the hand changes key or way.
  // A pair counts as two slides, one for each key.
  const dist=new Map(),shelf=[[]],put=(k,d)=>{ if (!(dist.get(k)<=d)) { dist.set(k,d); (shelf[d]||=[]).push(k); } };
  put("0,0,0|-",0);
  for (let d=0;d<shelf.length;d++) for (let n=0;shelf[d] && n<shelf[d].length;n++) {
    const k=shelf[d][n]; if (dist.get(k)<d) continue;
    const [place,hand]=k.split("|"),p=place.split(",").map(Number);
    if (p[2]===2*L && !whole) return {slides:d};
    hands.forEach((v,i)=>[1,-1].forEach(e=>{
      const r=p.map((x,j)=>x+e*v[j]); if (!ok(r)) return;
      const name=i+(e>0?"+":"-"); put(r.join()+"|"+name,d+(name===hand?0:v[0]+v[1]+v[2]));
    }));
  }
  return {slides:Infinity,places:[...new Set([...dist.keys()].map(k=>k.split("|")[0]))].sort()};
}

// ---- 3. Real outlines. Grid of 1.5 mm and 2 degrees. worn takes that much off
// every edge, slack lets the two outer keys sit that much off the middle one.
// Play in a dovetail (0.3) plus the ring rolled 4.3 degrees round the bunch (0.46) is 0.76.
// Returns the slides it takes to get the gold key off. With others, it goes on
// through every pose there is and says whether another key ever gets off.
function leaning(q,{gap=.35,worn=.3,slack=.76,most=30,others=false}={}) {
  const L=q.stops,H=q.levels,M=KeyBunchMesh.D,P=M.pitch,S=M.step,C=M.core,T=M.throat,cut=M.cut,E=M.end.length,tall=C+H*S+M.end.extra,dx=1.5,N=2*(most/2)+1,X=Math.floor((L*P+E)/dx)+9,Y=2*C+(H-1)*S+2*gap;
  const edge=(i,x,up)=>{
    const k=q.keys[i],big=i===2?0:(i===0)===up?tall:C; if (x<0) return 99; if (x>L*P+(i===2?0:E)-worn) return -99;
    if (i<2 && x>L*P+(big===tall?-worn:worn)) return big-worn;
    const h=s=>s<0?99:s>=L?big:C+(up?k.lo[s]:H-1-k.hi[s])*S; let best=-99;
    for (const s of [Math.floor((x-1e-9)/P)-1,Math.floor(x/P),Math.floor(x/P)+1]) if (s>=0 && s<L) {
      const a=s*P,b=a+P,t=h(s),l=h(s-1)<t,r=h(s+1)<t; if (x<a+(l?worn:-worn) || x>b-(r?worn:-worn)) continue;
      let e=t-worn; if (l) e=Math.min(e,t-worn-Math.max(0,cut-(x-a-worn))); if (r) e=Math.min(e,t-worn-Math.max(0,cut-(b-worn-x))); best=Math.max(best,e);
    }
    return best;
  };
  const A=[0,1,2].map(()=>new Float32Array(N*X)),B=[0,1,2].map(()=>new Float32Array(N*X));
  for (const i of [0,1,2]) for (let b=0;b<N;b++) {
    const f=(b-(N-1)/2)*2*Math.PI/180,c=Math.cos(f),s=Math.sin(f),pts=[]; for (let u=-T/2+.6;u<=T/2-.6+1e-9;u+=.3) pts.push([u,Y/2]); for (let w=.6;w<=8;w+=.3) pts.push([-T/2,Y/2+w],[T/2,Y/2+w]);
    for (let x=0;x<X;x++) { let a=-1e9,h=1e9; for (const [u,v] of pts) { a=Math.max(a,edge(i,x*dx+u*c-v*s,true)-u*s-v*c); h=Math.min(h,-edge(i,x*dx+u*c+v*s,false)-u*s+v*c); } const e=i===1?0:slack; A[i][b*X+x]=a-e; B[i][b*X+x]=h+e; }
  }
  const size=X*X*X*N*3,D=new Uint8Array(size).fill(255),low=(b,x,y,z)=>Math.max(A[0][b*X+x],A[1][b*X+y],A[2][b*X+z]),top=(b,x,y,z)=>Math.min(B[0][b*X+x],B[1][b*X+y],B[2][b*X+z]);
  const out=Math.min(X-1,Math.ceil((L*P+T/2+2)/dx)),far=Math.min(X-1,Math.ceil((L*P+E+T/2+1)/dx)),id=(b,x,y,z,k)=>(((x*X+y)*X+z)*N+b)*3+k; let now=[0,1,2].map(k=>id((N-1)/2,3,3,3,k)),d=1; for (const u of now) D[u]=1;
  while (now.length) {
    const next=[];
    for (;now.length;) {
      const u=now.pop(); if (D[u]!==d) continue; const k=u%3; let w=(u-k)/3; const b=w%N; w=(w-b)/N; const z=w%X; w=(w-z)/X; const y=w%X,x=(w-y)/X;
      if (others?x>=far || y>=far:z>=out) return d; if (z>=out) continue;
      const l=low(b,x,y,z),h=top(b,x,y,z),go=(b,x,y,z)=>{ const t=id(b,x,y,z,k); if (D[t]<=d) return; const a=Math.max(l,low(b,x,y,z)),e=Math.min(h,top(b,x,y,z)); if (a>e) return; D[t]=d; now.push(t); };
      if (b) go(b-1,x,y,z); if (b<N-1) go(b+1,x,y,z);
      for (const e of [-1,1]) { const p=[x,y,z]; p[k]+=e; if (p[k]>=0 && p[k]<X) go(b,...p); }
      for (let n=0;n<3;n++) if (n!==k) { const t=id(b,x,y,z,n); if (D[t]>d+1) { D[t]=d+1; next.push(t); } }
    }
    now=next; d++;
  }
  return Infinity;
}

const copy=q=>JSON.parse(JSON.stringify(q)),{solve,recut,ready,sturdy,levels,bases,read}=KeyBunchOf();
function KeyBunchOf() { load(from,{seed:42,level:0}); return globalThis.KeyBunch; }
let count=0; const rows=[];
const same=q=>{ const n=solve(q).slides; assert(Number.isFinite(n),"no way out"); assert.equal(second(q).slides,n,"two solvers"); count++; return n; };
bases.map(read).forEach(same);
// Two seeds that once gave keys with no way out, unless the ring tips.
for (const seed of [2749,8558]) same(recut(9,6,40,seed).layout);
levels.forEach((l,level)=>{
  const sets=sturdy[level].length/(3*l.stops),at=seed=>ready(l.stops,l.levels,l.minimum,seed); let low=Infinity,high=0;
  for (let n=0;n<sets;n++) { const {layout,slides}=at(42+n),flat=same(layout); assert(slides>=l.minimum && slides<=flat); low=Math.min(low,flat); high=Math.max(high,flat); }
  const loose={gap:.55,slack:1.31},q=at(42).layout,flat=solve(q).slides,pair=second(q,{pairs:true}).slides;
  assert.deepEqual(second(q,{pairs:true,whole:true}).places,second(q,{whole:true}).places,"a pair must reach nothing new");
  for (const seed of [42,0,7]) { const k=at(seed).layout,n=solve(k).slides; assert.equal(leaning(k,{...loose,worn:0}),n,"a loose print opens a short cut"); assert.equal(leaning(k),n,"worn edges open a short cut"); }
  rows.push("level "+level+": "+sets+" key sets, "+low+" to "+high+" slides. Seed 42: "+flat+" slides, loose or worn too, "+leaning(q,loose)+" when loose and worn at once, "+pair+" when two keys may move as one");
  if (level===1) assert.equal(leaning(q,{...loose,others:true}),Infinity,"only the gold key may come off");
});
// 2. Replay and go back: every slide can be undone, so the way in is the way out.
for (const level of [0,2]) {
  const r=engine(42)(level),rig=rigOf(r); let s=rig.start; const seen=[s];
  for (const id of rig.solution) { s=rig.moves(s).find(m=>m.id===id).to; seen.push(s); }
  assert(rig.won(s)); assert(s.s[2]===r.layout.stops && s.s[0]<r.layout.stops && s.s[1]<r.layout.stops);
  for (let i=seen.length-2;i>0;i--) assert(rig.moves(seen[i]).some(m=>m.to.s.join()===seen[i-1].s.join()),"a slide that cannot be undone");
}
// 6. Must fail. The gold key keeps a tooth up all along while another keeps one
// down, and then a bunch whose other keys have lost their tall tooth.
const stuck=copy(read(bases[0])); stuck.keys[2]={lo:[0,3,3,3,3,3,3],hi:[3,3,3,3,3,3,3]}; stuck.keys[0]={lo:[0,0,0,0,0,0,0],hi:[0,0,0,0,0,0,0]}; stuck.keys[1]={lo:[0,0,0,0,0,0,0],hi:[3,3,3,3,3,3,3]};
assert.equal(solve(stuck).slides,Infinity); assert.equal(second(stuck).slides,Infinity);
const sawn=copy(read(bases[0])),was=KeyBunchMesh.D.end.extra; KeyBunchMesh.D.end.extra=-9; const cheat=leaning(sawn,{others:true}); KeyBunchMesh.D.end.extra=was;
assert(cheat<Infinity,"without its tall tooth another key comes off, and the search must see it");
console.log(count+" key sets agree\n"+rows.join("\n")+"\nkeybunch: all tests pass");
