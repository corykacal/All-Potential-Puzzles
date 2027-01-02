// Tests of the printed parts of Landslide that the shared checker cannot make, because they
// depend on friction and on tipping. Run: node lab/landslide/test_landslide_parts.js
// Everything is measured on the meshes, in millimetres, for gaps of 0.2, 0.35 and 0.55.
// Still missing: tipping, the coin and the cup.
//
// Wedging. A bar between posts that leans as far as it can touches one post on each side.
// It is wedged, and no push along the lane frees it, when the line between the two contacts
// lies inside both friction cones: V.-D. Nguyen, Constructing force-closure grasps, IJRR 1988,
// and D. E. Whitney, Quasi-static assembly of compliantly supported rigid parts, 1982. So each
// place has a least friction below which it cannot wedge. The smallest one counts.
// Drawer effect. A push at a distance D beside the guide jams when the guide is not longer
// than 2 x friction x D: J. Schroeder, Demystifying the 2:1 ratio, PBC Linear, equation 13.
"use strict";
const assert=require("assert"),path=require("path"),root=path.join(__dirname,"..","..");
for (const f of ["geometry","solid","core","rig"]) require(path.join(root,"docs",f+".js"));
require("./landslide.js");
const G=PuzzleGeometry,R=Landslide,rad=Math.PI/180,PLA=Math.tan(21*rad),gaps=[.2,.35,.55],engine=PuzzleLab.engines.landslide;
const build=(clearance,level=1,seed=42)=>engine.build({...engine.defaults(level),clearance},level,seed);
const range=n=>Array.from({length:n},(_,i)=>i);

// The cut through a part at one height, as loose segments.
function cut(part,z) {
  const {v,f}=G.assemble(part),list=[];
  for (const t of f) {
    const hit=[];
    for (let i=0;i<3;i++) {
      const a=v[t[i]],b=v[t[(i+1)%3]];
      if ((a[2]<z)!==(b[2]<z)) { const s=(z-a[2])/(b[2]-a[2]); hit.push([a[0]+s*(b[0]-a[0]),a[1]+s*(b[1]-a[1])]); }
    }
    if (hit.length===2) list.push(hit);
  }
  return list;
}
// Corners of the hull, counter-clockwise. A keel has no hollows, so the hull is its outline.
function hull(points) {
  const p=[...points].sort((a,b)=>a[0]-b[0] || a[1]-b[1]),half=q=>{
    const h=[];
    for (const c of q) {
      while (h.length>1) { const [a,b]=h.slice(-2); if ((b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])>1e-7) break; h.pop(); }
      h.push(c);
    }
    return h.slice(0,-1);
  };
  return [...half(p),...half([...p].reverse())];
}

// The bar lies along x. walls are the segments of the posts and rails beside it. For one place
// and one turn: how far it can still shift up, with the contact that stops it.
function room(bar,walls,up) {
  let best={gap:Infinity};
  const upper=[];
  for (let i=0;i<bar.length;i++) { const a=bar[i],b=bar[(i+1)%bar.length]; if (up?a[0]>b[0]:a[0]<b[0]) upper.push(a[0]<b[0]?[a,b]:[b,a]); }
  // The normal points into the bar. A short chord stands for a round corner drawn in steps of 30
  // degrees, so the true normal there may lie 15 degrees to either side.
  const see=(gap,x,y,a,b)=>{
    if (gap>=best.gap) return;
    const dx=b[0]-a[0],dy=b[1]-a[1],l=Math.hypot(dx,dy)||1,n=[-dy/l,dx/l],s=n[1]*(up?-1:1)>0?1:-1;
    best={gap,x,y,n:[n[0]*s,n[1]*s],loose:l<.6?15*rad:0};
  };
  const height=([a,b],x)=>a[1]+(b[1]-a[1])*(x-a[0])/(b[0]-a[0]);
  for (const w of walls) for (const e of upper) {
    const [p,q]=w[0][0]<=w[1][0]?w:[w[1],w[0]];
    for (const x of [e[0][0],e[1][0]]) if (q[0]>p[0] && x>=p[0] && x<=q[0]) { const y=height(e,x); see((height([p,q],x)-y)*(up?1:-1),x,y,p,q); }
    for (const c of [p,q]) if (c[0]>=e[0][0] && c[0]<=e[1][0]) { const y=height(e,c[0]); see((c[1]-y)*(up?1:-1),c[0],y,...e); }
  }
  return best;
}
// The largest turn at one place, and the least friction with which the bar could wedge there.
function lean(keel,walls,x,sign) {
  const high=walls.filter(w=>w[0][1]+w[1][1]>0),low=walls.filter(w=>w[0][1]+w[1][1]<0);
  const at=t=>{
    const c=Math.cos(t),s=Math.sin(t)*sign,bar=keel.map(([u,v])=>[x+u*c-v*s,u*s+v*c]);
    return [room(bar,high,true),room(bar,low,false)];
  };
  let a=0,b=.7;
  for (let i=0;i<34;i++) { const m=(a+b)/2,[u,v]=at(m); if (u.gap+v.gap>=0) a=m; else b=m; }
  const [u,v]=at(a),dx=v.x-u.x,dy=v.y-v.gap-u.y-u.gap,l=Math.hypot(dx,dy);
  const off=(q,s)=>Math.max(0,Math.acos(Math.max(-1,Math.min(1,s*(q.n[0]*dx+q.n[1]*dy)/l)))-q.loose),need=Math.max(off(u,1),off(v,-1));
  return {turn:a,need:need<Math.PI/2?Math.tan(need):Infinity,guide:Math.abs(dx)};
}

// Least friction that could wedge one bar: every place along one cell, both ways of leaning,
// at the height where the keel passes the posts.
function wedge(keel,walls,pitch,steps=68) {
  let worst={need:Infinity,turn:0};
  for (const i of range(steps)) for (const sign of [1,-1]) {
    const x=(i/steps-.5)*pitch,l=lean(keel,walls,x,sign);
    if (l.need<worst.need) worst={need:l.need,x,guide:l.guide,turn:Math.max(worst.turn,l.turn)}; else worst.turn=Math.max(worst.turn,l.turn);
  }
  return worst;
}
// A rectangle with round corners as a loop of segments or as points, for the deliberate failure.
const rounded=(x,y,a,b,r)=>range(4).flatMap(q=>range(4).map(i=>{ const t=(q+i/3)*Math.PI/2; return [x+[1,-1,-1,1][q]*(a-r)+r*Math.cos(t),y+[1,1,-1,-1][q]*(b-r)+r*Math.sin(t)]; }));
const loop=p=>p.map((q,i)=>[q,p[(i+1)%p.length]]);
// A lane of any length: one post repeated along both sides.
const lane=(post,pitch)=>range(7).flatMap(i=>[1,-1].flatMap(s=>post.filter(e=>s*(e[0][1]+e[1][1])<0).map(e=>e.map(([x,y])=>[x+(i-3)*pitch,y+s*pitch/2]))));

function wedging() {
  const rows=[];
  for (const clearance of gaps) {
    const r=build(clearance),P=engine.defaults(1).pitch,tray=r.parts.find(p=>p.name==="Tray");
    const post=cut(tray,4).filter(s=>s.every(([x,y])=>Math.hypot(x,y)<LandslideMesh.post)),walls=lane(post,P),seen=new Set();
    for (const part of r.parts.filter(p=>/^(Blue|Green)/.test(p.name))) {
      const flip=/^Green/.test(part.name),cells=Math.round(part.size[0]/P);
      if (seen.has(cells)) continue; seen.add(cells); // Bars across and upright are the same solid.
      const [cx,cy]=part.center,keel=hull(cut(part,4).flat().map(([x,y])=>flip?[-(y-cy),x-cx]:[x-cx,y-cy]));
      const w=wedge(keel,walls,P),side=Math.max(...part.v.map(p=>Math.abs(p[1]-part.size[1]/2)));
      rows.push({gap:clearance,cells,friction:w.need,wedge:w.need/PLA,drawer:w.guide/(2*PLA*side),turn:w.turn/rad,guide:w.guide});
    }
  }
  return rows;
}
if (require.main===module && process.argv[2]==="wedge") {
  console.table(wedging());
  console.log("old",wedge(rounded(0,0,16.1,7.2,2),lane(loop(rounded(0,0,1.5,1.5,.5)),18),18));
}
