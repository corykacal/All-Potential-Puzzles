// One moving model of a puzzle. The page plays it, the pictures pose it and the
// checker in lab/engine sweeps it, so the animation is the motion that was tested.
//
// result.rig (an object, or a function that returns it) holds
//   start, won(state), solution:[move ids]
//   pose(state)   {part name: pose, or false while that part is off the puzzle}
//   moves(state)  [{id,to,path:[{name:pose},...],say}]   the legal moves
// A pose moves a part from where it stands in result.parts:
//   {rotate,pivot:[x,y,z],axis:[x,y,z],dx,dy,dz}  turn about a line, then shift
//   {matrix:[9 numbers],t:[x,y,z]}                p -> matrix p + t
// path runs through way-points, the first one being the place it starts from.
(() => {
  "use strict";
  const G=PuzzleGeometry, still={m:[1,0,0,0,1,0,0,0,1],t:[0,0,0]};
  const rigOf=r=>typeof r.rig==="function"?r.rig():r.rig;
  function motion(p) {
    if (!p) return still;
    if (p.matrix) return {m:p.matrix.flat(),t:p.t||[0,0,0]};
    const {rotate=0,pivot=[0,0,0],axis=[0,0,1],dx=0,dy=0,dz=0}=p, n=Math.hypot(...axis), [x,y,z]=axis.map(a=>a/n);
    const c=Math.cos(rotate), s=Math.sin(rotate), k=1-c, o=[pivot[0],pivot[1],pivot[2]||0];
    const m=[c+x*x*k,x*y*k-z*s,x*z*k+y*s,y*x*k+z*s,c+y*y*k,y*z*k-x*s,z*x*k-y*s,z*y*k+x*s,c+z*z*k];
    return {m,t:[dx,dy,dz].map((d,i)=>o[i]+d-m[3*i]*o[0]-m[3*i+1]*o[1]-m[3*i+2]*o[2])};
  }
  // The same part standing somewhere else, in the page's own format.
  function posed(part,pose) {
    if (!pose) return part;
    const {m,t}=motion(pose);
    const v=G.assemble(part).v.map(([x,y,z])=>[0,1,2].map(i=>m[3*i]*x+m[3*i+1]*y+m[3*i+2]*z+t[i]));
    const {lo,size}=G.bounds(v);
    return {...part,v:v.map(p=>G.sub(p,lo)),size,center:lo.map((x,i)=>x+size[i]/2),rotate:0,invert:false};
  }
  // Parts that are off the puzzle wait in a row on the right, on the floor.
  function beside(parts,poses) {
    if (!parts.some(p=>poses[p.name]===false)) return {};
    const on=parts.filter(p=>poses[p.name]!==false).map(p=>posed(p,poses[p.name]));
    const {lo,size}=G.bounds((on.length?on:parts).flatMap(p=>G.assemble(p).v)), out={};
    let x=lo[0]+size[0]+8;
    for (const p of parts) if (poses[p.name]===false) {
      const b=G.bounds(G.assemble(p).v);
      out[p.name]={dx:x-b.lo[0],dy:-b.lo[1]-b.size[1]/2,dz:lo[2]-b.lo[2]}; x+=b.size[0]+6;
    }
    return out;
  }
  function frame(parts,rig,state) {
    const poses=rig.pose(state)||{}, off={...beside(parts,poses),...(rig.away?.(state)||{})};
    return parts.map(p=>posed(p,poses[p.name]===false?off[p.name]:poses[p.name]));
  }
  const blend=(a,b,t)=>{
    if (a?.matrix || b?.matrix) return t<.5?a:b;
    const A={rotate:0,dx:0,dy:0,dz:0,...a}, B={rotate:0,dx:0,dy:0,dz:0,...b}, o={...A,...B};
    if (A.rotate && !B.rotate) { o.pivot=A.pivot; o.axis=A.axis; }
    for (const k of ["rotate","dx","dy","dz"]) o[k]=A[k]+(B[k]-A[k])*t;
    return o;
  };
  const way=(a,b)=>{
    if (a?.matrix || b?.matrix) return 1;
    const A={rotate:0,dx:0,dy:0,dz:0,...a}, B={rotate:0,dx:0,dy:0,dz:0,...b};
    return Math.hypot(B.dx-A.dx,B.dy-A.dy,B.dz-A.dz)+25*Math.abs(B.rotate-A.rotate);
  };
  // All way-points of a move, filled in for every part, and the length of each leg.
  function legs(parts,rig,state,move) {
    const first={...rig.pose(state),...move.path[0]}, list=[first];
    for (const p of move.path.slice(1)) list.push({...list[list.length-1],...p});
    const last=rig.pose(move.to), off={...beside(parts,last),...(rig.away?.(move.to)||{})}, end={...last}; let extra=false;
    const begin={...beside(parts,first),...(rig.away?.(state)||{})};
    for (const {name} of parts) {
      if (last[name]===false && list[list.length-1][name]!==false) { end[name]=off[name]; extra=true; }
      if (first[name]===false) list[0][name]=begin[name];
    }
    if (extra) list.push(end);
    for (const p of list) for (const {name} of parts) if (p[name]===false) p[name]=off[name]||begin[name];
    const length=list.slice(1).map((p,i)=>Math.max(1,...parts.map(({name})=>way(list[i][name],p[name]))));
    return {list,length};
  }
  // Walkthrough frames for result.walkthrough, from a list of move ids.
  function walkthrough(parts,rig,{route=rig.solution,start="",end=""}={}) {
    let state=rig.start; const steps=[{parts:frame(parts,rig,state),state,caption:start}];
    for (const id of route) {
      const move=rig.moves(state).find(m=>m.id===id);
      if (!move) throw Error("Step "+id+" is not a legal move.");
      const {length}=legs(parts,rig,state,move), from=state; state=move.to;
      steps.push({parts:frame(parts,rig,state),state,from,move:id,caption:move.say||"",duration:Math.round(Math.min(2600,420+11*length.reduce((a,b)=>a+b,0)))});
    }
    if (end) steps[steps.length-1].caption=(steps[steps.length-1].caption+" "+end).trim();
    return steps;
  }
  // The player's in-between picture: the real path, eased at both ends.
  function pose(result,step,t) {
    const now=result.walkthrough[step];
    if (!step || t>=1 || now.move===undefined) return now.parts;
    if (t<=0) return result.walkthrough[step-1].parts;
    const rig=rigOf(result), move=rig.moves(now.from).find(m=>m.id===now.move), {list,length}=legs(result.parts,rig,now.from,move);
    let s=t*t*(3-2*t)*length.reduce((a,b)=>a+b,0), i=0;
    while (i<length.length-1 && s>length[i]) s-=length[i++];
    const u=Math.min(1,s/length[i]);
    return result.parts.map(p=>posed(p,blend(list[i][p.name],list[i+1][p.name],u)));
  }
  globalThis.PuzzleRig={rigOf,motion,posed,frame,walkthrough,pose,legs};
  if (typeof module==="object" && module.exports) module.exports=globalThis.PuzzleRig;
})();
