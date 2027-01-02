// The outline of a dial, and a check that two outlines obey the rule.
//
//   outline(site)              site = {full,bites:[{at,far,reach}]}
//                              the rim as a function: direction -> how far out
//   obey(one,two,opts)         turns both dials through every pair of angles
//
// Distances are mm in a tray and radians on a ball. A ball's caps are cones
// that meet at the centre, so what happens on the sphere happens at every depth
// and two angles per contact say everything.
//
// A bite is the neighbour's own circle, widened by a gap and by a few degrees of
// careless turning. So a dial that shows a bite never touches its neighbour,
// whatever the neighbour does. That half is true by construction.
//
// The other half is measured. If the dials do not overlap, at least one of them
// must be within `near` of a setting where it shows a bite. When `near` is less
// than half a step, round every dial to its nearest setting: no contact ever
// gets two teeth, and a dial passes half-way only while its neighbours show it
// bites. So every motion of the plastic, however careless, is a sequence of
// legal turns.
"use strict";
const TAU=2*Math.PI,wrap=a=>a-TAU*Math.round(a/TAU);

// How far one can go in direction a from a dial before meeting the circle of
// radius `reach` around a point that is `far` away in direction 0.
function until(ball,a,far,reach) {
  a=Math.abs(a); if (a>Math.PI/2) return Infinity;
  if (!ball) { const s=far*Math.sin(a); return s>=reach?Infinity:far*Math.cos(a)-Math.sqrt(reach*reach-s*s); }
  // cos t cos far + sin t sin far cos a = cos reach
  const x=Math.cos(far),y=Math.sin(far)*Math.cos(a),c=Math.cos(reach)/Math.hypot(x,y);
  return c>=1?Infinity:Math.atan2(y,x)-Math.acos(c);
}
function outline({full,bites},ball,slack=0) {
  return a=>{ let r=full; for (const b of bites) r=Math.min(r,until(ball,Math.max(0,Math.abs(wrap(a-b.at))-slack),b.far,b.reach)); return r; };
}
// one, two: {rim,angle,bites,full}. rim is the outline function in the dial's
// own frame, angle the direction of the other dial, bites the turns at which a
// bite faces it. mm turns a length on the surface into the units of the outline.
function obey(one,two,far,ball,{mm=1,bite=.3,step=1,grid=.45}={}) {
  // Points of the lens where the two full circles cross, seen from both dials.
  const pts=[],g=grid/mm,deep=bite/mm,from=(t,a)=>{
    if (!ball) { const x=far-t*Math.cos(a),y=-t*Math.sin(a); return [Math.hypot(x,y),Math.atan2(y,x)]; }
    const c=Math.cos(t)*Math.cos(far)+Math.sin(t)*Math.sin(far)*Math.cos(a),s=Math.acos(Math.max(-1,Math.min(1,c)));
    return [s,Math.atan2(-Math.sin(t)*Math.sin(a),(Math.cos(t)-Math.cos(far)*c)/Math.sin(far))];
  };
  const base=ball?Math.sin(one.full):one.full;
  for (let t=one.full-deep;t>far-two.full;t-=g) for (let a=0;a<Math.PI/3;a+=g/base) { const [s]=from(t,a); if (s>two.full-deep) break; for (const q of a?[a,-a]:[0]) pts.push([t,q,...from(t,q)]); }
  // Each outline is pulled in by `bite` first, so touching at a sample means at
  // least twice that much plastic in the way, also between two samples.
  const words=Math.ceil(pts.length/32),N=Math.round(360/step);
  const pull=(rim,full)=>{ const M=2880,raw=Float64Array.from({length:M},(_,i)=>rim(i*TAU/M)),w=Math.ceil(deep/(ball?Math.sin(full):full)/(TAU/M)); return a=>{ const c=Math.round(a/TAU*M); let r=Infinity; for (let k=-w;k<=w;k++) r=Math.min(r,raw[((c+k)%M+M)%M]); return r-deep; }; };
  const bits=(d,which)=>{ const inner=pull(d.rim,d.full),out=new Int32Array(N*words); for (let u=0;u<N;u++) pts.forEach((p,i)=>{ if (p[2*which]<inner(p[2*which+1]+d.angle-u*TAU/N)) out[u*words+(i>>5)]|=1<<(i&31); }); return out; };
  const A=bits(one,0),B=bits(two,1),away=d=>Float64Array.from({length:N},(_,u)=>Math.min(Math.PI,...d.bites.map(b=>Math.abs(wrap(u*TAU/N-b))))),da=away(one),db=away(two);
  let near=0,at=null;
  for (let u=0;u<N;u++) for (let v=0;v<N;v++) {
    const m=Math.min(da[u],db[v]); if (m<=near) continue;
    let hit=false; for (let w=0;w<words && !hit;w++) hit=(A[u*words+w]&B[v*words+w])!==0;
    if (!hit) { near=m; at=[u*step,v*step]; }
  }
  return {near:near*360/TAU,at,points:pts.length};
}
module.exports={until,outline,obey,wrap,TAU};
