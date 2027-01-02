// Latchkey tests. Run: node lab/engine/latchkey/test.js
//  1 a second solver, written from the README rules, agrees on many puzzles and on every puzzle the page can deal
//  2 the listed solution replays and wins
//  3 every turn on one whole plate, and every lift on its route, is swept exactly with the real meshes
//  4 half-way positions: the real outlines, moved 1 mm and 5 degrees at a time, find no short cut
//  (passed.js, run by hand, lets a loose key lean over every plate in the list)
//  5 cases that must fail: one smooth face, a filled keyhole, arms as narrow as the slot
//  6 friction: the two low places to push are low enough for the width of the foot
"use strict";
const assert=require("node:assert"),path=require("node:path"),{load,rigOf}=require("../load.js"),{straight,turn}=require("../sweep.js");
const folder=__dirname,say=t=>console.log("ok  "+t);

// ---- 1. From the rules alone. Squares are "x,y", faces are sets of walls. ----
const compass=[[0,1],[1,0],[0,-1],[-1,0]];
function second(b) {
  const at=p=>[p%b.N,Math.floor(p/b.N)],name=(x,y)=>x+","+y,slot=new Set(),front=new Set(),back=new Set();
  for (let p=0;p<b.N*b.N;p++) { const n=name(...at(p)); if (b.slot[p]) slot.add(n); if (b.F[1][p]) front.add(n); if (b.F[0][p]) back.add(n); }
  const [ex,ey]=at(b.e),[hx,hy]=[ex+compass[b.ed][0],ey+compass[b.ed][1]]; slot.add(name(hx,hy));
  // The arms lie along the keyhole when the shaft is at one end and they point at the other.
  const leaves=s=>{ const [x,y,d]=s,[u,v]=compass[d]; return x===ex&&y===ey&&x+u===hx&&y+v===hy || x===hx&&y===hy&&x+u===ex&&y+v===ey; };
  const wallAt=(pushed,x,y)=>(pushed?front:back).has(name(x,y));
  function next([x,y,d,pushed]) {
    const list=[],[u,v]=compass[d];
    if (!wallAt(!pushed,x+u,y+v)) list.push([x,y,d,!pushed]);
    for (const e of [(d+1)%4,(d+3)%4]) { const [p,q]=compass[e]; if (!wallAt(pushed,x+p,y+q) && !wallAt(pushed,x+p+u,y+q+v)) list.push([x,y,e,pushed]); }
    for (const [p,q] of compass) for (let n=1;;n++) { const X=x+n*p,Y=y+n*q; if (!slot.has(name(X,Y)) || wallAt(pushed,X+u,Y+v)) break; list.push([X,Y,d,pushed]); }
    return list;
  }
  const s0=b.start,start=[...at(s0>>3),s0>>1&3,!!(s0&1)],seen=new Map([[String(start),0]]),queue=[start]; let answer=null;
  for (const s of queue) { const n=seen.get(String(s)); if (answer===null && leaves(s)) answer=n+1; for (const t of next(s)) if (!seen.has(String(t))) { seen.set(String(t),n+1); queue.push(t); } }
  return {moves:answer,places:seen.size};
}
load(folder,{level:0});
const L=globalThis.Latchkey,MESH=globalThis.LatchkeyMesh; let tried=0;
function around(b) { const s=new Set([b.start]); for (const u of s) L.each(b,u,v=>s.add(v)); return s.size; }
for (let level=0;level<4;level++) for (const seed of level===3?[5]:[1,2,3,4]) {
  const [M,aim]=L.levels[level],b=L.search(M,aim,seed,level===3?15000:3000),r=second(b);
  assert.equal(r.moves,L.solve(b).moves); assert.equal(r.places,around(b)); tried++;
}
say("a second solver agrees on "+tried+" puzzles");

// Every puzzle the page can deal: the list, its mirror images and the other starts.
for (let level=0;level<4;level++) {
  const [,,least,most]=L.levels[level],all=new Map(); for (let seed=0;;seed++) { const b=L.deal(level,seed),k=L.write(b); if (all.has(k)) break; all.set(k,b); }
  for (const [k,b] of all) { const r=second(b),n=L.solve(b).moves,{p,z}=L.open(b.start);
    assert.equal(r.moves,n); assert.equal(r.places,around(b)); assert(n>=least&&n<=most,k+" takes "+n); assert.equal(L.write(L.read(k)),k); assert(!L.wobbles(b),k+" wobbles"); assert.equal(L.solve(L.mirror(b)).moves,n);
    assert(z===1&&b.slot[p]&&p%b.N%2===1&&Math.floor(p/b.N)%2===1,"a start is a stop, pushed in");
    for (const q of MESH.marks(b)) assert(!b.slot[q]&&q!==b.k&&!MESH.rimSquares(b).includes(q),"a mark needs solid plastic under it"); }
  const values=[...all.values()].map(b=>L.solve(b).moves); say("level "+level+" deals "+all.size+" puzzles from "+new Set([...all.keys()].map(k=>k.split("-").slice(0,3).join())).size+" plates, mirror images counted, "+Math.min(...values)+" to "+Math.max(...values)+" moves");
}

// The rim stands on every square round the keyhole but the one where the slot comes in. None of them may be slot.
for (let level=0;level<4;level++) for (let seed=0;seed<8;seed++) { const b=L.deal(level,seed),q=MESH.rimSquares(b);
  assert(q.length===9 && q.every(p=>p>=0&&p<b.N*b.N&&!b.slot[p]&&p!==b.k&&b.F[1][p]===1),"rim on the slot, seed "+seed); }
say("the rim closes round the keyhole on 32 puzzles");

// ---- 2 and 3. Replay, with exact sweeps of the real parts. ----
const {result}=load(folder,{seed:42,level:1}),rig=rigOf(result),b=result.board,parts=Object.fromEntries(result.parts.map(p=>[p.name,globalThis.PuzzleCheck.world(p)]));
let u=rig.start,turns=0,lifts=0; const gap=result.recipe.params.clearance,plates=["Front plate","Back plate","Keyhole"];
for (const id of rig.solution) {
  const m=rig.moves(u).find(m=>m.id===id); assert(m,"move "+id+" is legal");
  if (typeof u==="number") for (const q of [1,3]) {
    const {p,d,z}=L.open(u),to=L.pack(p,d+q&3,z),pivot=[MESH.mid(b.N,p%b.N),MESH.mid(b.N,Math.floor(p/b.N)),0];
    const legal=rig.moves(u).some(m=>m.to===to),w=Math.max(...plates.map(n=>turn(parts.Key,parts[n],{pivot,angle:q===1?-Math.PI/2:Math.PI/2},{poseA:rig.pose(u).Key}).width));
    assert(legal?w===0:w>=.6,"turn from "+u+" meets "+w+" mm"); turns++;
  }
  if (typeof u==="number" && !L.exits(b).includes(u)) { const w=Math.max(...plates.map(n=>straight(parts.Key,parts[n],[0,0,60],{poseA:rig.pose(u).Key}).width)); assert(w>=.6,"lift from "+u+" is held by "+w+" mm"); lifts++; }
  u=m.to;
}
for (const v of L.distances(b).Q) for (const q of [1,3]) { const {p,d,z}=L.open(v),pivot=[MESH.mid(b.N,p%b.N),MESH.mid(b.N,Math.floor(p/b.N)),0],legal=rig.moves(v).some(m=>m.to===L.pack(p,d+q&3,z));
  const w=Math.max(...plates.map(n=>turn(parts.Key,parts[n],{pivot,angle:q===1?-Math.PI/2:Math.PI/2},{poseA:rig.pose(v).Key}).width)); assert(legal?w===0:w>=.6,"turn from "+v+" meets "+w+" mm"); turns++; }
assert(rig.won(u)); say("the solution of "+rig.solution.length+" moves wins. "+turns+" exact turns and "+lifts+" exact lifts behave");

// ---- 4. Half-way positions. Outlines of the arms against the walls, key upright. ----
function halfway(b,c,thin=0) {
  const s=MESH.sizes(c),U=MESH.U,A=72,wide=s.wide-thin-.25,reach=s.reach-thin,heel=s.shaft,play=c+.25;   // .25 leaves out most of the chamfer
  // Seen from above an arm is a bar with a narrower heel, because its corners are cut back at 45 degrees.
  const bars=[[s.wide-1.9-s.heel,reach,wide],[-s.heel,0,1.9]];
  const [ex,ey]=[b.e%b.N*U,Math.floor(b.e/b.N)*U],[du,dv]=compass[b.ed];
  const isSlot=(x,y)=>x>=0&&y>=0&&x<b.N&&y<b.N&&(b.slot[y*b.N+x]===1||y*b.N+x===b.k);
  // The keyhole is wider than the slot, so there the shaft has more room.
  const inHole=(X,Y)=>{ const a=(X-ex)*du+(Y-ey)*dv,s=Math.abs((X-ex)*dv-(Y-ey)*du); return Math.hypot(a,s)<=MESH.ROUND-heel-.25 || a>=0&&a<=MESH.tip-heel&&s<=MESH.HOLE-heel; };
  const shaftFree=(X,Y)=>{ if (inHole(X,Y)) return true; const x=Math.round(X/U),y=Math.round(Y/U),u=X-x*U,v=Y-y*U; if (!isSlot(x,y)) return false;
    const h=Math.abs(v)<=play&&(Math.abs(u)<=play||isSlot(x+Math.sign(u),y)),k=Math.abs(u)<=play&&(Math.abs(v)<=play||isSlot(x,y+Math.sign(v))); return h||k; };
  const hits=(X,Y,a,F)=>{ const t=a*2*Math.PI/A,sx=Math.sin(t),cx=Math.cos(t),x0=Math.round(X/U),y0=Math.round(Y/U);
    for (let y=Math.max(0,y0-2);y<=Math.min(b.N-1,y0+2);y++) for (let x=Math.max(0,x0-2);x<=Math.min(b.N-1,x0+2);x++) if (F[y*b.N+x]) {
      // Two rectangles miss each other when one of four directions separates them.
      const r=U/2-.2,mx=x*U-X,my=y*U-Y,along=mx*sx+my*cx,across=mx*cx-my*sx,e=r*(Math.abs(sx)+Math.abs(cx));
      for (const [lo,hi,w] of bars) { if (along-e>=hi||along+e<=lo||Math.abs(across)-e>=w) continue;
        const px=[lo,hi].flatMap(l=>[-w,w].map(q=>[l*sx+q*cx,l*cx-q*sx])); if (Math.min(...px.map(p=>p[0]))>=mx+r||Math.max(...px.map(p=>p[0]))<=mx-r||Math.min(...px.map(p=>p[1]))>=my+r||Math.max(...px.map(p=>p[1]))<=my-r) continue;
        return true; } }
    return false; };
  const W=b.N*U,memo=new Map(),free=(X,Y,a,z)=>{ const k=((X*W+Y)*A+a)*3+z; let f=memo.get(k); if (f===undefined) { f=shaftFree(X,Y)&&!(z<2&&hits(X,Y,a,b.F[0]))&&!(z>0&&hits(X,Y,a,b.F[1])); memo.set(k,f); } return f; };
  // Count a step each time the key crosses into another square, another quarter or the other face.
  // If the plastic ever needs fewer steps than the rule, the outline has found a short cut.
  const cell=([X,Y,a,z])=>[Math.round(X/U),Math.round(Y/U),Math.round(a/(A/4))%4,z===2?1:0],{p,d,z}=L.open(b.start);
  const goal=new Set(L.exits(b).map(u=>{ const o=L.open(u); return String([o.p%b.N*U,Math.floor(o.p/b.N)*U,o.d*A/4,2*o.z]); }));
  const s0=[p%b.N*U,Math.floor(p/b.N)*U,d*A/4,2*z],cost=new Map([[String(s0),0]]); let now=[s0],plastic=null;
  for (let n=0;now.length&&plastic===null;n++) { const later=[];
    for (const s of now) { const k=String(s); if (cost.get(k)!==n) continue; if (goal.has(k)) { plastic=n; break; }
      for (const [i,e] of [[0,1],[0,-1],[1,1],[1,-1],[2,1],[2,-1],[3,1],[3,-1]]) { const t=s.slice(); t[i]+=e; if (i===2) t[2]=(t[2]+A)%A; if (t[3]<0||t[3]>2||t[0]<0||t[1]<0) continue;
        const q=String(t),m=n+(String(cell(s))===String(cell(t))?0:1); if ((cost.get(q)??1e9)<=m||!free(...t)) continue; cost.set(q,m); (m===n?now:later).push(t); } }
    now=later; }
  const D=new Map([[b.start,0]]); let rule=null; for (const u of D.keys()) { if (L.exits(b).includes(u)) { rule=D.get(u); break; } L.each(b,u,(t,k,n)=>{ if (n===1&&!D.has(t)) D.set(t,D.get(u)+1); }); }
  return {rule,plastic,poses:cost.size};
}
const boards=[b,L.deal(0,1),L.deal(2,1),L.deal(3,1)],half=boards.map(q=>halfway(q,gap));
for (const h of half) assert(h.plastic>=h.rule,"the outline needs "+h.plastic+" steps, the rule "+h.rule);
say("half-way positions: single steps by the rule "+half.map(h=>h.rule)+", by the real outline "+half.map(h=>h.plastic)+", over "+half.reduce((n,h)=>n+h.poses,0)+" poses");
const thin=boards.map(q=>halfway(q,gap,3.2)); assert(thin.some(h=>h.plastic<h.rule),"arms 3.2 mm too thin must open short cuts"); say("the same test catches arms 3.2 mm too thin: "+thin.map(h=>h.plastic)+" steps");

// ---- 5. Cases that must fail. ----
for (const f of [0,1]) { const q=L.copy(b); q.F[f].fill(0); assert(L.solve(q).moves<L.solve(b).moves,"one smooth face must make it easier"); }
{ const q=L.copy(b); for (const s of [1,-1,b.N,-b.N]) q.F[0][q.e+s]=q.F[1][q.e+s]=q.F[0][q.k+s]=q.F[1][q.k+s]=1; q.F[0][q.e]=q.F[1][q.e]=q.F[0][q.k]=q.F[1][q.k]=1; assert.equal(L.solve(q),null); }
say("a smooth face makes it easier, and a walled keyhole has no answer");
{ // A straight slot, the key pointing along it. Arms wider than the slot are held. Arms as narrow as the slot fall out anywhere.
  const along=L.distances(b).Q.find(u=>{ const {p,d}=L.open(u),s=[b.N,1,-b.N,-1][d]; return b.slot[p]&&b.slot[p+s]&&p!==b.e&&p!==b.k&&p+s!==b.e&&b.slot[p+2*s]; });
  const held=n=>{ const key=globalThis.PuzzleCheck.world(PuzzleGeometry.part("Key",n,"#fff",PuzzleGeometry.bounds(n.v).size.map((s,i)=>PuzzleGeometry.bounds(n.v).lo[i]+s/2))); return straight(key,parts["Back plate"],[0,0,60],{poseA:rig.pose(along).Key,grid:.1}).width; };
  const good=held(MESH.key(gap)); assert(good>=1,"held by "+good);
  const c0=MESH.sizes(gap),narrow=MESH.key(gap).v; const thin={v:narrow.map(([x,y,z])=>[x,y,c0.wide+(z-c0.wide)*(MESH.SLOT-.75)/c0.wide]),f:MESH.key(gap).f};
  const low=held(thin); assert(low<.6,"an arm narrower than the slot must slip through the slot, held by "+low); say("arms are held by "+good+" mm along the "+2*MESH.SLOT+" mm slot. Arms of "+(2*MESH.SLOT-1.5)+" mm would fall through");
}
// ---- 6. Friction. A key that is pushed tips until the front edge of its foot and the back edge of the other arm wedge on
// the two faces of the plate. It slides while friction stays below (width of the foot) / (2 x height of the push over the
// middle of the plate). Measured on the real mesh. A simulation with walls gave about 0.85 of these numbers.
{ const s=MESH.sizes(gap),v=MESH.key(gap).v,g=s.gap/2,foot=side=>{ const on=v.filter(([x,y])=>Math.abs(y-side*g)<.01&&Math.abs(x)<=s.reach).map(p=>p[2]); return Math.max(...on)-Math.min(...on); };
  const width=Math.min(foot(1),foot(-1)),base=MESH.Z.plate+MESH.Z.arm,mu=h=>+(width/(2*h)).toFixed(2);
  const near={"the head, pushed in":mu(base+MESH.HEAD.high/2),"the back arm, pulled out":mu(base+MESH.TIP/2)}; for (const [n,x] of Object.entries(near)) assert(x>=.55,n+" locks at friction "+x);
  const far=mu(base+MESH.Z.wall+MESH.HEAD.high/2); assert(far<.5);
  say("one finger across the arms, by the formula: "+Object.entries(near).map(([n,x])=>n+" locks at friction "+x).join(", ")+". The head when the key is pulled out is a bad place to push: "+far); }
console.log("All Latchkey tests passed.");
