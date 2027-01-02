// Spread a solid over the dials of a ball, so that it is whole at one setting.
//
//   pieceOf(faces,axis,h)   what the dial around `axis` carries of the solid
//                           n.x<=d for every [n,d] in faces, seen on the plane
//                           h from the middle, in the frame of that dial
//                           -> {height(x,y),edges}
//   cube(half,turn)         the faces of a cube, turned by a matrix
//
// Everything a cap carries lies inside its own cone from the middle, so it can
// reach any height without touching a neighbour. Any solid that can be seen
// whole from its middle will do.
"use strict";
const {frame,dot}=require("./web.js");
// A solid with flat faces around the middle of the ball, as what one dial
// carries of it. `faces` are [normal,distance]. On a plane in front of the
// middle its edges are straight lines, so every face stays exactly flat.
function pieceOf(faces,axis,h) {
  const {e1,e2}=frame(axis),own=faces.map(([n,d])=>[dot(n,e1),dot(n,e2),dot(n,axis)*h,d*h]),edges=[];
  const height=(x,y)=>{ let w=Infinity; for (const [a,b,c,d] of own) { const k=a*x+b*y+c; if (k>1e-9) w=Math.min(w,d/k); } return w; };
  // Two faces are level where (a x + b y + c)/d agrees.
  for (let i=0;i<own.length;i++) for (let j=i+1;j<own.length;j++) {
    const [p,q]=[own[i],own[j]],a=p[0]/p[3]-q[0]/q[3],b=p[1]/p[3]-q[1]/q[3],c=p[2]/p[3]-q[2]/q[3],m=Math.hypot(a,b); if (m<1e-9) continue;
    const at=t=>[-a*c/m/m-b/m*t,-b*c/m/m+a/m*t]; let lo=-3*h,hi=3*h;
    // Keep the stretch where no other face is nearer.
    for (const r of own) if (r!==p && r!==q) {
      const f=t=>{ const [x,y]=at(t); return (p[0]*x+p[1]*y+p[2])/p[3]-(r[0]*x+r[1]*y+r[2])/r[3]; },f0=f(0),k=f(1)-f0;
      if (Math.abs(k)<1e-12) { if (f0<0) hi=lo; } else if (k>0) lo=Math.max(lo,-f0/k); else hi=Math.min(hi,-f0/k);
    }
    if (hi-lo>1e-6 && own[i][0]*at((lo+hi)/2)[0]+own[i][1]*at((lo+hi)/2)[1]+own[i][2]>0) edges.push([at(lo),at(hi)]);
  }
  return {height,edges};
}
const cube=(half,m=[1,0,0,0,1,0,0,0,1])=>[0,1,2].flatMap(k=>[1,-1].map(s=>[[0,1,2].map(r=>s*m[3*r+k]),half]));
module.exports={pieceOf,cube};
