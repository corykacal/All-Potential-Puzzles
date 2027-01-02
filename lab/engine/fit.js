// Can it be put together, do legal moves slide freely, and does plastic stop the rest?
//
//   assembly(parts,{directions,press,together,twist})
//       takes the finished object apart one pull at a time and returns the
//       order to build it: {ok,base,steps:[{part,from}],stuck,why}
//   play(parts,rig,{walks,length,seed,limit})
//       replays the solution and wanders at random. Every legal move must be
//       free along its whole path and every blocked move must hit something.
//
// Straight pushes and turns are exact (sweep.js). Parts that move in different
// ways at the same time, and moves given as dense lists, are stepped.
// Poses are those of classics/lib/check.js, applied to world(parts).
"use strict";
const {motion}=require("./load.js"),{straight,turn,resting}=require("./sweep.js");
const C=()=>globalThis.PuzzleCheck;
const axes={"+z":[0,0,1],"-z":[0,0,-1],"+x":[1,0,0],"-x":[-1,0,0],"+y":[0,1,0],"-y":[0,-1,0]};
const like=(n,p)=>p.endsWith("*")?n.startsWith(p.slice(0,-1)):n===p;
// press: {"Cap|Post*":.3} lets those two flex past each other by .3 mm.
const pressOf=press=>{
  const list=Object.entries(press||{}).map(([k,d])=>[...k.split("|"),d]);
  return (a,b)=>{ for (const [p,q,d] of list) if (like(a,p)&&like(b,q) || like(a,q)&&like(b,p)) return d; return 0; };
};
function box(p,pose) {
  const {m,t}=motion(pose),lo=[Infinity,Infinity,Infinity],hi=[-Infinity,-Infinity,-Infinity];
  for (const [x,y,z] of p.v) for (let i=0;i<3;i++) { const q=m[3*i]*x+m[3*i+1]*y+m[3*i+2]*z+t[i]; if (q<lo[i]) lo[i]=q; if (q>hi[i]) hi[i]=q; }
  return {lo,hi};
}
const apart=(a,b,pad=0)=>[0,1,2].some(i=>a.hi[i]+pad<b.lo[i] || b.hi[i]+pad<a.lo[i]);
const named=parts=>{ const o={}; for (const p of parts) { if (o[p.name]) throw Error("Two parts are both called "+p.name); o[p.name]=p; } return o; };

function assembly(raw,{directions=Object.keys(axes),press={},together=[],twist={},grid=.15}={}) {
  const parts=raw.map(C().world),P=named(parts),B=Object.fromEntries(parts.map(p=>[p.name,box(p)]));
  const give=pressOf(press),left=new Set(parts.map(p=>p.name)),steps=[],memo=new Map();
  const size=n=>B[n].hi.reduce((s,x,i)=>s*(x-B[n].lo[i]),1),name=d=>typeof d==="string"?d:"("+d.map(x=>+x.toFixed(2)).join(" ")+")";
  // Whether b stops a on its way out never depends on the other parts.
  function stops(a,b,dir,pose) {
    const k=a+"|"+b+"|"+name(dir)+(pose?"t":"");
    if (!memo.has(k)) {
      const d=axes[dir]||dir,r=straight(P[a],P[b],d.map(x=>x*600/Math.hypot(...d)),{poseA:pose,grid});
      memo.set(k,r.width>give(a,b)+1e-6?r.at:null);
    }
    return memo.get(k);
  }
  const free=(group,dir,pose)=>{ for (const a of group) for (const b of left) if (!group.includes(b)) { const at=stops(a,b,dir,pose); if (at!==null) return {by:b,at}; } return null; };
  // A pin that locks with a turn: {"Pin*":{rotate,axis,pivot}} unlocks it before the pull.
  const twistOf=n=>{ for (const [k,v] of Object.entries(twist)) if (like(n,k)) return typeof v==="function"?v(n,P[n]):v; return null; };
  function turnsFree(n,t) {
    for (const b of left) if (b!==n) { const r=turn(P[n],P[b],{axis:t.axis,pivot:t.pivot,angle:t.rotate},{grid:.1}); if (r.width>give(n,b)+1e-6) return b; }
    return null;
  }
  const why={};
  while (left.size>1) {
    const names=[...left].sort((a,b)=>size(a)-size(b)),sets=[...names.map(n=>[n]),...together.filter(g=>g.length<left.size && g.every(n=>left.has(n)))];
    let done=false;
    for (const g of sets) {
      const t=g.length===1?twistOf(g[0]):null,jam=t&&turnsFree(g[0],t);
      for (const pose of t&&!jam?[null,t]:[null]) { for (const dir of directions) {
        const stop=free(g,dir,pose);
        if (stop) { (why[g.join("+")]||={})[name(dir)]=stop.by+" after "+stop.at.toFixed(1)+" mm"; continue; }
        steps.push({part:g.join("+"),from:name(dir),...(pose&&{twist:+(t.rotate*180/Math.PI).toFixed(0)})}); g.forEach(n=>left.delete(n)); done=true;
        // A group that came off is itself taken apart afterwards.
        if (g.length>1) {
          const inner=assembly(raw.filter(p=>g.includes(p.name)),{directions,press,twist,grid});
          steps.push({part:"("+g.join("+")+")",from:"built first",inner:inner.steps});
          if (!inner.ok) return {ok:false,steps,stuck:inner.stuck,why:inner.why};
        }
        break;
      } if (done) break; }
      if (jam) (why[g[0]]||={}).twist=jam;
      if (done) break;
    }
    if (!done) return {ok:false,steps,stuck:[...left],why:Object.fromEntries(Object.entries(why).filter(([k])=>k.split("+").every(n=>left.has(n))))};
  }
  return {ok:true,base:[...left][0],steps:steps.reverse()};
}

// ---- Moves ----
const same=(a,b)=>JSON.stringify(a||null)===JSON.stringify(b||null);
const plain=p=>({rotate:0,dx:0,dy:0,dz:0,...p});
// What one part does on one leg: a push, a turn, or something that must be stepped.
function legOf(n,a,b) {
  if (a?.matrix || b?.matrix) return {kind:"step"};
  const A=plain(a),B=plain(b),by=[B.dx-A.dx,B.dy-A.dy,B.dz-A.dz],angle=B.rotate-A.rotate,far=Math.hypot(...by);
  if (A.rotate && B.rotate && (!same(A.pivot,B.pivot) || !same(A.axis,B.axis))) throw Error(n+" turns about two different lines in one leg. Add a way-point with rotate 0, or give matrices");
  const axis=(B.rotate?B:A).axis||[0,0,1],pivot=((B.rotate?B:A).pivot||[0,0,0]).concat(0).slice(0,3);
  if (Math.abs(angle)<1e-9) return {kind:"push",by,id:"p"+by.map(x=>x.toFixed(4))};
  if (far<1e-9) { const o=pivot.map((x,i)=>x+[A.dx,A.dy,A.dz][i]); return {kind:"turn",axis,pivot:o,angle,id:"t"+[...axis,...o,angle].map(x=>x.toFixed(4))}; }
  return {kind:"step"};
}
// Poses between two poses, close enough that no corner jumps more than step.
function between(p,a,b,step=.4) {
  if (a?.matrix || b?.matrix) return {n:1,at:()=>b};
  const A=plain(a),B=plain(b),pivot=B.pivot||A.pivot,axis=B.axis||A.axis,angle=B.rotate-A.rotate; let far=0;
  if (angle) { const o=pivot||[0,0,0],u=axis||[0,0,1],L=Math.hypot(...u); for (const q of p.v) { const r=q.map((x,i)=>x-(o[i]||0)),k=(r[0]*u[0]+r[1]*u[1]+r[2]*u[2])/L/L; far=Math.max(far,Math.hypot(...r.map((x,i)=>x-k*u[i]))); } }
  const n=Math.max(1,Math.ceil((far*Math.abs(angle)+Math.hypot(B.dx-A.dx,B.dy-A.dy,B.dz-A.dz))/step));
  return {n,at:t=>{ const o={}; if (pivot) o.pivot=pivot; if (axis) o.axis=axis; for (const k of ["rotate","dx","dy","dz"]) o[k]=A[k]+(B[k]-A[k])*t; return o; }};
}
// The first thing that gets in the way on one leg, or null.
function along(parts,P,now,next,give,limit,step) {
  const moving=parts.map(p=>p.name).filter(n=>now[n]!==false && next[n]!==false && !same(now[n],next[n])),legs=new Map(moving.map(n=>[n,legOf(n,now[n],next[n])]));
  const B=new Map(parts.filter(p=>now[p.name]!==false).map(p=>[p.name,box(p,now[p.name])]));
  let worst=null;
  const tell=(a,b,r,part)=>{ if (r.width>limit+give(a,b)+1e-6 && (!worst || r.width>worst.width)) worst={a,b,width:r.width,part}; };
  for (const a of moving) for (const q of parts) {
    const b=q.name; if (a===b || now[b]===false || next[b]===false) continue;
    const la=legs.get(a),lb=legs.get(b);
    if (lb && (lb.id&&lb.id===la.id || a>b)) continue;   // One body, or seen from the other side.
    if (!lb && la.kind==="push") {
      const A=B.get(a),s={lo:A.lo.map((x,i)=>x+Math.min(0,la.by[i])),hi:A.hi.map((x,i)=>x+Math.max(0,la.by[i]))};
      if (apart(s,B.get(b),-.02)) continue;
      const r=straight(P[a],P[b],la.by,{poseA:now[a],poseB:now[b]}); if (r.width) tell(a,b,r,r.at/Math.hypot(...la.by));
    } else if (!lb && la.kind==="turn") {
      const r=turn(P[a],P[b],la,{poseA:now[a],poseB:now[b]}); if (r.width) tell(a,b,r,r.at/Math.abs(la.angle));
    } else {
      const pa=between(P[a],now[a],next[a],step),pb=lb?between(P[b],now[b],next[b],step):{n:1,at:()=>now[b]},n=Math.max(pa.n,pb.n);
      for (let k=1;k<=n;k++) { const x=pa.at(k/n),y=pb.at(k/n); if (apart(box(P[a],x),box(P[b],y))) continue; const w=resting(P[a],P[b],{poseA:x,poseB:y,grid:.12}); if (w) { tell(a,b,{width:w},k/n); if (worst) break; } }
    }
  }
  return worst;
}
function play(raw,rig,{walks=6,length=25,seed=7,limit=400,stop=.6,step=.4}={}) {
  const parts=raw.map(C().world),P=named(parts),give=pressOf(rig.press),faults=[],seen=new Set(),tried=new Set();
  const everyone=parts.map(p=>p.name),rand=globalThis.PuzzleLab.random(seed),key=s=>JSON.stringify(s),short=s=>key(s).slice(0,120);
  let legal=0,stopped=0,tested=0,weakest=null,latest=null;
  const fault=(kind,text)=>{ if (faults.length<12) faults.push({kind,text}); };
  function poses(state) {
    const p=rig.pose(state)||{};
    for (const n of Object.keys(p)) if (!P[n]) throw Error("The rig poses a part called "+n+", which does not exist");
    return p;
  }
  function visit(state) {
    const k=key(state); if (seen.has(k)) return; seen.add(k);
    const p=poses(state),b=new Map(everyone.filter(n=>p[n]!==false).map(n=>[n,box(P[n],p[n])])),list=[...b.keys()];
    list.forEach((x,i)=>list.slice(i+1).forEach(y=>{ if (apart(b.get(x),b.get(y),-.03)) return;
      const w=resting(P[x],P[y],{poseA:p[x],poseB:p[y]}); if (w>give(x,y)+1e-6) fault("overlap",x+" and "+y+" share "+w+" mm while at rest in "+short(state)); }));
  }
  // Walk a path leg by leg. Parts not named stay where the state puts them.
  function follow(state,m,limitWidth) {
    let now={...poses(state),...(m.path[0]||{})}; const total=Math.max(1,m.path.length-1);
    for (let i=1;i<m.path.length;i++) {
      const next={...now,...m.path[i]}; let hit;
      if (m.dense) {
        const moving=Object.keys(m.path[i]); hit=null;
        for (const a of moving) for (const b of everyone) { if (a===b || next[b]===false || next[a]===false || moving.includes(b)&&a>b) continue; if (apart(box(P[a],next[a]),box(P[b],next[b]))) continue; const w=resting(P[a],P[b],{poseA:next[a],poseB:next[b],grid:.12}); if (w>limitWidth+give(a,b)+1e-6) hit={a,b,width:w,part:1}; }
      } else hit=along(parts,P,now,next,give,limitWidth,step);
      if (hit) return {hit:{...hit,part:(i-1+(hit.part??1))/total}};
      now=next;
    }
    return {end:now};
  }
  function legalMove(state,m) {
    const k=key(state)+">"+m.id; if (tried.has(k)) return; tried.add(k); legal++;
    const r=follow(state,m,0);
    if (r.hit) return fault("jam","legal move "+m.id+": "+r.hit.a+" meets "+r.hit.b+" by "+r.hit.width+" mm, "+Math.round(100*r.hit.part)+"% along, from "+short(state));
    const want=poses(m.to);
    for (const n of everyone) {
      if ((r.end[n]===false)!==(want[n]===false)) { fault("rig","move "+m.id+" leaves "+n+" in a different place than its state says"); continue; }
      if (r.end[n]===false) continue;
      const a=box(P[n],r.end[n]),b=box(P[n],want[n]);
      if ([0,1,2].some(i=>Math.abs(a.lo[i]-b.lo[i])>.02 || Math.abs(a.hi[i]-b.hi[i])>.02)) fault("rig","move "+m.id+" ends with "+n+" off its stop");
    }
  }
  function blockedMove(state,m) {
    const k=key(state)+"!"+m.id; if (tried.has(k)) return; tried.add(k); tested++;
    const r=follow(state,m,0);
    if (!r.hit) return fault("cheat","blocked move "+m.id+" goes straight through from "+short(state));
    if (r.hit.width<stop) return fault("cheat","blocked move "+m.id+" is stopped by only "+r.hit.width+" mm of "+r.hit.b+" from "+short(state));
    stopped++; if (!weakest || r.hit.width<weakest.width) weakest={width:r.hit.width,move:m.id,a:r.hit.a,b:r.hit.b};
    if (!latest || r.hit.part>latest.part) latest={part:+r.hit.part.toFixed(2),move:m.id};
  }
  let s=rig.start; visit(s);
  const route=rig.solution||[];
  for (const id of route) {
    const m=rig.moves(s).find(m=>m.id===id);
    if (!m) { fault("solution","step "+id+" is not a legal move from "+short(s)); break; }
    legalMove(s,m); s=m.to; visit(s);
  }
  const won=route.length?!!rig.won(s):null;
  if (route.length && !won) fault("solution","the listed solution does not win");
  for (let w=0;w<walks && legal+tested<limit;w++) {
    s=rig.start;
    for (let i=0;i<length && legal+tested<limit;i++) {
      visit(s);
      const list=rig.moves(s); for (const m of list) if (legal+tested<limit) legalMove(s,m);
      for (const m of (rig.blocked?.(s)||[])) if (legal+tested<limit) blockedMove(s,m);
      if (!list.length) break;
      s=list[rand(list.length)].to;
    }
  }
  return {ok:!faults.length,faults,solution:route.length,won,places:seen.size,legal,blocked:tested,stopped,weakest,latest};
}
module.exports={assembly,play,along,between,box,pressOf};
