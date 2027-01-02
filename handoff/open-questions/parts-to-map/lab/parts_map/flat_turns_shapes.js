// Flat outlines of a repository puzzle, cut out of the finished meshes that would be printed.
//
//   node flat_turns_shapes.js roundblock            flower bed: board, blocks, hedge and petal at street height
//   node flat_turns_shapes.js gears 42 0            gear maze: discs, tray and puck at the two heights that matter
//   node flat_turns_shapes.js moonlock 42 1         the six moons
//   node flat_turns_shapes.js dials                 three discs with their slots and the pin of the dial puzzle
//
// Prints JSON: {puzzle, cuts:{name:[loops]}, rule:{...}}. Material lies to the left of every loop.
"use strict";
const path=require("node:path"), root=process.env.PUZZLE_REPO||path.resolve(__dirname,"../..");
const {load}=require(path.join(root,"lab/engine/load.js"));
// Section of a closed mesh {v,f} at height z. z must miss every vertex.
function section({v,f},z) {
  const next=new Map(), key=(a,b)=>a<b?a+"_"+b:b+"_"+a, at=new Map();
  for (const t of f) for (let k=1;k+1<t.length;k++) {
    const q=[t[0],t[k],t[k+1]], up=q.map(i=>v[i][2]>z); if (up[0]===up[1] && up[1]===up[2]) continue;
    let from,to;
    for (let i=0;i<3;i++) { const a=q[i],b=q[(i+1)%3]; if (up[i]===up[(i+1)%3]) continue;
      const s=(z-v[a][2])/(v[b][2]-v[a][2]), k=key(a,b); at.set(k,[v[a][0]+s*(v[b][0]-v[a][0]),v[a][1]+s*(v[b][1]-v[a][1])]);
      if (up[i]) from=k; else to=k; }
    if (next.has(from)) throw Error("The section branches."); next.set(from,to);
  }
  const loops=[]; while (next.size) { const loop=[]; let k=next.keys().next().value; while (next.has(k)) { loop.push(at.get(k)); const n=next.get(k); next.delete(k); k=n; } loops.push(tidy(loop)); }
  return loops.filter(l=>l.length>2);
}
// Drop repeated points and points on straight lines.
function tidy(l) {
  for (let again=true;again;) { again=false; const n=l.length; l=l.filter((b,i)=>{ const a=l[(i+n-1)%n],c=l[(i+1)%n]; if (again) return true; const d=Math.hypot(b[0]-a[0],b[1]-a[1]),e=Math.hypot(c[0]-a[0],c[1]-a[1]); if (d<1e-7 || Math.abs((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]))<1e-9*Math.max(1,e)) { again=true; return false; } return true; }); }
  return l;
}
const placed=p=>({v:p.v.map(q=>{ const r=p.rotate||0,c=Math.cos(r),s=Math.sin(r),[x,y,z]=p.invert?[q[0],-q[1],-q[2]]:q; return [x*c-y*s,x*s+y*c,z]; }),f:p.f});
const [which="roundblock",seed="42",level="0"]=process.argv.slice(2), out={puzzle:which,cuts:{}};
if (which==="roundblock") {
  load(path.join(root,"lab/engine/roundblock"),{level:0});
  const R=globalThis.Roundblock,M=globalThis.RoundblockMesh,p={W:18,clearance:.35}; if (process.argv[3]) p.W=+process.argv[3]; if (process.argv[4]) p.clearance=+process.argv[4];
  const h=1.5;                                   // above the street floor, below every lip and above the small bevels
  out.size=p; out.cuts.board=section(M.board(p),M.z.floor+h); out.cuts.block=section(M.block(p,null),h); out.cuts.petal=section(M.petal(p,0),h);
  const H=M.hedge(p), top=M.flatOf(p.W)+2.4; out.cuts.hedge=section({v:H.v.map(([x,y,z])=>[x,-y,z]),f:H.f.map(t=>[...t].reverse())},top-h-.3);
  out.rule={streets:R.streets,table:Object.keys(R.table),places:R.places.map(({cells,lean,block,parked,turn,hinge,steps})=>({cells,lean,block,parked,turn,hinge,steps}))};
}
if (which==="gears") {
  load(path.join(root,"classics/gears"),{seed:+seed,level:+level});
  const e=PuzzleLab.engines.gears, p={clearance:.8,...e.defaults(+level)}, layout=GearMaze.search(p.gears,p.changes,+seed), model=GearMaze.graph(layout);
  out.layout=layout; out.p=p; const world=GearMesh.world(layout,p); out.heights={flange:GearMesh.z.puck+.9,stem:GearMesh.z.top-GearMesh.z.groove-.1};
  for (const w of world) if (/Disc|Tray|Puck/.test(w.name)) for (const [k,z] of Object.entries(out.heights)) out.cuts[w.name+" "+k]=section(w,z+.00137);
  out.rule={L:model.L,unit:GearMaze.unit,arcs:model.arcs.map(a=>({...a,lo:Number.isFinite(a.lo)?a.lo:null,hi:Number.isFinite(a.hi)?a.hi:null})),starts:model.starts,reached:[...model.dist.keys()],solution:GearMaze.solve(layout,model)};
}
if (which==="moonlock") {
  const {result}=load(path.join(root,"lab/engine/moonlock"),{seed:+seed,level:+level}), parts=result.parts;
  out.keys=Object.keys(result); out.layout=result.layout; out.names=parts.map(p=>p.name);
  // Every moon about its own shaft, turned back to click 0 and to the direction of hour 3.
  for (const [i,p] of parts.filter(p=>/^Moon/.test(p.name)).entries()) {
    const a=(60-60*i)*Math.PI/180, at=[36.25*Math.cos(a),36.25*Math.sin(a)], b=p.v.map(([x,y,z])=>p.invert?[x,-y,-z]:[x,y,z]), r=p.rotate||0;
    const lo=Math.min(...b.map(q=>q[2])), hi=Math.max(...b.map(q=>q[2])), mid=k=>(Math.min(...b.map(q=>q[k]))+Math.max(...b.map(q=>q[k])))/2, m=[mid(0),mid(1)];
    const back=-(a-result.layout.moons[i].start*Math.PI/3), c=Math.cos(back), s=Math.sin(back);
    const v=b.map(([x,y,z])=>{ const u=x-m[0]+p.center[0]-at[0], w=y-m[1]+p.center[1]-at[1]; return [u*c-w*s,u*s+w*c,z-hi+29.4]; });
    // turning a part over also turns its faces inside out
    out.cuts[p.name]=section({v,f:p.f},25.1);
  }
}
console.log(JSON.stringify(out));
