// Do two rigid parts overlap? Exact facets, any pose, no physics.
//
// Parts are {v,f} closed outward meshes in millimetres, in world coordinates.
// Engine parts straight from generate() are put at their assembled pose first.
// Trees are cached per part object, so reuse the objects and never edit them.
//
// A pose is a rigid motion of the world applied to a part where it stands:
//   null                                     stay
//   {rotate, pivot:[x,y], dx, dy, dz}        turn about a vertical axis, then shift
//   {rotate, axis:[x,y,z], pivot:[x,y,z], dx, dy, dz}   turn about any axis
//   {matrix:[[..],[..],[..]], t:[x,y,z]}     p -> matrix p + t
// Angles are radians. A pose list entry [poseA,poseB] moves both parts.
//
//   overlap(A,B,poseB,{tol,poseA})    null, or {point} inside both parts
//   sweep(A,B,poses,{tol})            null, or the first {index,point}
//   path(part,poses,step)             poses filled in so no point moves over step
//   clearance(A,B,poseB,{poseA,limit})   least distance, 0 when they meet or overlap
//   collisions(parts,{name:pose},{tol,ignore:[[a,b]]})   every overlapping pair
//   world(part)                       plain {name,color,v,f} at the assembled pose
//
// A reported point always has a ball of radius tol around it inside BOTH parts, so
// touching and tol-deep facet noise never count. Overlaps thinner than about
// 3 tol can go unreported. Use clearance() when a fit is that tight.
// A sweep tests the listed poses only. path() sets how far apart they are.
(() => {
"use strict";
if (!globalThis.PuzzleGeometry && typeof require==="function") require("../../docs/geometry.js");
const G=PuzzleGeometry, {dot,sub,cross}=G, leaf=4;
const still={m:[1,0,0,0,1,0,0,0,1],t:[0,0,0]};

function world(p) {
  const {name,color,f}=p;
  if (!p.center) return {name,color,v:p.v,f};
  // assemble() keeps center on its output. Local vertices always fill [0,size].
  const lo=[Infinity,Infinity,Infinity],hi=lo.map(x=>-x);
  for (const q of p.v) for (let i=0;i<3;i++) { lo[i]=Math.min(lo[i],q[i]); hi[i]=Math.max(hi[i],q[i]); }
  const local=lo.every((x,i)=>Math.abs(x)<1e-3 && Math.abs(hi[i]-p.size[i])<1e-3);
  return {name,color,v:local?G.assemble(p).v:p.v,f};
}

const trees=new WeakMap();
function tree(part) {
  let T=trees.get(part);
  if (T) return T;
  const {v,f}=world(part),n=f.length;
  if (!n) throw Error("Empty mesh "+(part.name||""));
  const P=new Float64Array(9*n),N=new Float64Array(3*n),mid=new Float64Array(3*n);
  let volume=0;
  const order=Uint32Array.from(f.keys());
  f.forEach((t,i)=>{
    const [a,b,c]=t.map(k=>v[k]),w=cross(sub(b,a),sub(c,a)),len=Math.hypot(...w);
    volume+=dot(a,cross(b,c))/6;
    for (let k=0;k<3;k++) {
      P[9*i+k]=a[k]; P[9*i+3+k]=b[k]; P[9*i+6+k]=c[k];
      N[3*i+k]=len?w[k]/len:0; mid[3*i+k]=(a[k]+b[k]+c[k])/3;
    }
  });
  if (!(volume>0)) throw Error("Mesh "+(part.name||"")+" is not closed and outward");
  // Nodes: centre and half size of the box, then children or a run of triangles.
  const C=[],H=[],kid=[],from=[],to=[];
  function build(a,b) {
    const id=kid.length, lo=[Infinity,Infinity,Infinity],hi=lo.map(x=>-x),l=[...lo],h=[...hi];
    for (let q=a;q<b;q++) { const i=order[q]; for (let k=0;k<3;k++) {
      for (let j=0;j<9;j+=3) { const x=P[9*i+j+k]; if (x<lo[k]) lo[k]=x; if (x>hi[k]) hi[k]=x; }
      const x=mid[3*i+k]; if (x<l[k]) l[k]=x; if (x>h[k]) h[k]=x;
    } }
    for (let k=0;k<3;k++) { C.push((lo[k]+hi[k])/2); H.push((hi[k]-lo[k])/2); }
    kid.push(0); from.push(a); to.push(b);
    if (b-a<=leaf) return id;
    const spread=h.map((x,i)=>x-l[i]),k=spread.indexOf(Math.max(...spread)),m=(a+b)>>1;
    order.subarray(a,b).sort((i,j)=>mid[3*i+k]-mid[3*j+k]);
    build(a,m); kid[id]=build(m,b); // The left child is always id+1.
    return id;
  }
  build(0,n);
  T={P,N,order,C:Float64Array.from(C),H:Float64Array.from(H),kid:Uint32Array.from(kid),
    from:Uint32Array.from(from),to:Uint32Array.from(to)};
  T.reach=Math.max(T.H[0],T.H[1],T.H[2])*4;
  T.deep=deepest(T);
  trees.set(part,T);
  return T;
}

// Signed crossings of a skew ray. Callers keep p off the surface.
const ray=[.5393710264,.3178264915,.7797820417];
function inside(T,x,y,z) {
  const [dx,dy,dz]=ray,{P,C,H,kid,from,to,order}=T,stack=[0]; let sum=0;
  while (stack.length) {
    const n=stack.pop(); let a=0,b=Infinity;
    for (let k=0;k<3;k++) {
      const o=C[3*n+k]-(k?k>1?z:y:x),h=H[3*n+k]+1e-9,d=ray[k];
      a=Math.max(a,(o-h)/d); b=Math.min(b,(o+h)/d);
    }
    if (a>b) continue;
    if (kid[n]) { stack.push(n+1,kid[n]); continue; }
    for (let q=from[n];q<to[n];q++) {
      const i=9*order[q],ax=P[i]-x,ay=P[i+1]-y,az=P[i+2]-z,bx=P[i+3]-x,by=P[i+4]-y,bz=P[i+5]-z,
        cx=P[i+6]-x,cy=P[i+7]-y,cz=P[i+8]-z;
      // Same formula and operand order up to sign on a shared edge.
      const u=dx*(by*cz-bz*cy)+dy*(bz*cx-bx*cz)+dz*(bx*cy-by*cx);
      const v=dx*(cy*az-cz*ay)+dy*(cz*ax-cx*az)+dz*(cx*ay-cy*ax);
      const w=dx*(ay*bz-az*by)+dy*(az*bx-ax*bz)+dz*(ax*by-ay*bx);
      if (!(u>0&&v>0&&w>0 || u<0&&v<0&&w<0)) continue;
      const t=u*(ax*dx+ay*dy+az*dz)+v*(bx*dx+by*dy+bz*dz)+w*(cx*dx+cy*dy+cz*dz);
      if (t/(u+v+w)>0) sum+=u>0?1:-1;
    }
  }
  return sum>0;
}

// Squared distance from a point to triangle i.
function pointTriangle(P,i,x,y,z) {
  const ax=P[i],ay=P[i+1],az=P[i+2],ux=P[i+3]-ax,uy=P[i+4]-ay,uz=P[i+5]-az,
    vx=P[i+6]-ax,vy=P[i+7]-ay,vz=P[i+8]-az,px=x-ax,py=y-ay,pz=z-az;
  const uu=ux*ux+uy*uy+uz*uz,uv=ux*vx+uy*vy+uz*vz,vv=vx*vx+vy*vy+vz*vz,
    pu=px*ux+py*uy+pz*uz,pv=px*vx+py*vy+pz*vz,D=uu*vv-uv*uv;
  const at=(s,t)=>{ const a=px-s*ux-t*vx,b=py-s*uy-t*vy,c=pz-s*uz-t*vz; return a*a+b*b+c*c; };
  if (D>0) {
    const s=(vv*pu-uv*pv)/D,t=(uu*pv-uv*pu)/D;
    if (s>=0 && t>=0 && s+t<=1) return at(s,t);
  }
  const clip=q=>q>0?q<1?q:1:0,ww=uu-2*uv+vv;
  const s=clip(pu/uu||0),t=clip(pv/vv||0),r=clip((pv-pu-uv+uu)/ww||0);
  return Math.min(at(s,0),at(0,t),at(1-r,r));
}
// Is any surface closer than r? With best, the squared distance instead.
function near(T,x,y,z,r,best=false) {
  const {P,C,H,kid,from,to,order}=T,stack=[0]; let r2=r*r;
  while (stack.length) {
    const n=stack.pop(),k=3*n;
    const a=Math.max(0,Math.abs(x-C[k])-H[k]),b=Math.max(0,Math.abs(y-C[k+1])-H[k+1]),c=Math.max(0,Math.abs(z-C[k+2])-H[k+2]);
    if (a*a+b*b+c*c>=r2) continue;
    if (kid[n]) { stack.push(n+1,kid[n]); continue; }
    for (let q=from[n];q<to[n];q++) {
      const d=pointTriangle(P,9*order[q],x,y,z);
      if (d<r2) { if (!best) return true; r2=d; }
    }
  }
  return best?r2:false;
}
// A point well inside, for parts that swallow each other without crossing.
function deepest(T) {
  const {P,N}=T,n=N.length/3; let point=null,depth=0;
  for (let j=0;j<Math.min(n,48);j++) {
    const i=Math.floor(j*n/Math.min(n,48)),c=[0,1,2].map(k=>(P[9*i+k]+P[9*i+3+k]+P[9*i+6+k])/3);
    // Halve the first wall met below this facet.
    for (const step of [8,4,2,1,.5,.2,.05]) {
      const p=c.map((x,k)=>x-N[3*i+k]*step), d=Math.sqrt(near(T,...p,T.reach,true));
      if (d>depth && inside(T,...p)) { depth=d; point=p; }
    }
  }
  return point;
}

function motion(p) {
  if (!p) return still;
  if (p.matrix) return {m:p.matrix.flat(),t:p.t||[0,0,0]};
  const {rotate=0,pivot=[0,0,0],axis=[0,0,1],dx=0,dy=0,dz=0}=p;
  const len=Math.hypot(...axis),[x,y,z]=axis.map(a=>a/len),c=Math.cos(rotate),s=Math.sin(rotate),k=1-c;
  const m=[c+x*x*k,x*y*k-z*s,x*z*k+y*s, y*x*k+z*s,c+y*y*k,y*z*k-x*s, z*x*k-y*s,z*y*k+x*s,c+z*z*k];
  const o=[pivot[0],pivot[1],pivot[2]||0],r=apply({m,t:[0,0,0]},...o);
  const t=[dx,dy,dz].map((d,i)=>o[i]-r[i]+d);
  if (![...m,...t].every(Number.isFinite)) throw Error("Bad pose "+JSON.stringify(p));
  return {m,t};
}
const apply=({m,t},x,y,z)=>[m[0]*x+m[1]*y+m[2]*z+t[0],m[3]*x+m[4]*y+m[5]*z+t[1],m[6]*x+m[7]*y+m[8]*z+t[2]];
const back=({m,t},x,y,z)=>{ x-=t[0]; y-=t[1]; z-=t[2];
  return [m[0]*x+m[3]*y+m[6]*z,m[1]*x+m[4]*y+m[7]*z,m[2]*x+m[5]*y+m[8]*z]; };
// B's motion seen from A's own frame.
function relative(a,b) {
  if (a===still) return b;
  const m=[];
  for (let i=0;i<3;i++) for (let j=0;j<3;j++)
    m.push(a.m[i]*b.m[j]+a.m[3+i]*b.m[3+j]+a.m[6+i]*b.m[6+j]);
  return {m,t:back(a,...b.t)};
}

// Visit node pairs whose boxes are closer than reach(). B's boxes are turned into
// A's frame and boxed again, which only ever makes them larger.
function pairs(A,B,R,reach,visit) {
  const abs=R.m.map(Math.abs),stack=[0,0];
  const box=(i,j)=>{
    const q=3*j,c=apply(R,B.C[q],B.C[q+1],B.C[q+2]); let d=0;
    for (let k=0;k<3;k++) {
      const h=abs[3*k]*B.H[q]+abs[3*k+1]*B.H[q+1]+abs[3*k+2]*B.H[q+2];
      const g=Math.abs(c[k]-A.C[3*i+k])-h-A.H[3*i+k];
      if (g>0) d+=g*g;
    }
    return d;
  };
  while (stack.length) {
    const j=stack.pop(),i=stack.pop();
    if (box(i,j)>reach()) continue;
    const ki=A.kid[i],kj=B.kid[j];
    if (!ki && !kj) { if (visit(i,j)) return true; continue; }
    const big=(T,n)=>T.H[3*n]+T.H[3*n+1]+T.H[3*n+2];
    const next=ki && (!kj || big(A,i)>=big(B,j))?[[i+1,j],[ki,j]]:[[i,j+1],[i,kj]];
    // Nearest first, so the distance search shrinks its reach early.
    if (box(...next[0])<box(...next[1])) next.reverse();
    stack.push(...next[0],...next[1]);
  }
  return false;
}
function leafTriangles(B,j,R) {
  const list=[];
  for (let q=B.from[j];q<B.to[j];q++) {
    const i=B.order[q],p=new Float64Array(9);
    for (let k=0;k<9;k+=3) p.set(apply(R,B.P[9*i+k],B.P[9*i+k+1],B.P[9*i+k+2]),k);
    const n=3*i; list.push([p,apply({m:R.m,t:[0,0,0]},B.N[n],B.N[n+1],B.N[n+2])]);
  }
  return list;
}
// Where the edges of triangle p (at i) meet the plane through o with normal n.
function cut(p,i,n,o) {
  const d=[0,3,6].map(k=>(p[i+k]-o[0])*n[0]+(p[i+k+1]-o[1])*n[1]+(p[i+k+2]-o[2])*n[2]);
  const s=d.map(x=>x>=-1e-10);
  if (s[0]===s[1] && s[1]===s[2]) return null;
  const out=[];
  for (let a=0;a<3;a++) { const b=(a+1)%3; if (s[a]!==s[b]) {
    const t=d[a]/(d[a]-d[b]);
    out.push([0,1,2].map(k=>p[i+3*a+k]+t*(p[i+3*b+k]-p[i+3*a+k])));
  } }
  return out;
}
// Common segment of triangle i of P (normal n) and triangle q (normal m).
function crossing(P,i,n,q,m) {
  const a=cut(q,0,n,[P[i],P[i+1],P[i+2]]); if (!a) return null;
  const b=cut(P,i,m,q); if (!b) return null;
  const d=cross(n,m),by=(x,y)=>dot(x,d)-dot(y,d);
  a.sort(by); b.sort(by);
  const lo=by(a[0],b[0])>0?a[0]:b[0],hi=by(a[1],b[1])<0?a[1]:b[1];
  return by(lo,hi)<=0?[lo,hi]:null;
}

function overlap(a,b,poseB=null,{tol=.02,poseA=null}={}) {
  if (!(tol>0)) throw Error("tol must be positive");
  const A=tree(a),B=tree(b),pa=motion(poseA),R=relative(pa,motion(poseB));
  let point=null;
  const both=p=>{
    if (near(A,...p,tol)) return false;
    const q=back(R,...p);
    if (near(B,...q,tol) || !inside(A,...p) || !inside(B,...q)) return false;
    point=p; return true;
  };
  // Step off the crossing segment to the inner side of both facets.
  const found=pairs(A,B,R,()=>0,(i,j)=>{
    for (const [q,m] of leafTriangles(B,j,R)) for (let s=A.from[i];s<A.to[i];s++) {
      const k=A.order[s],n=[A.N[3*k],A.N[3*k+1],A.N[3*k+2]],c=1+dot(n,m);
      if (c<1e-4 || c>2-1e-9) continue; // Facing each other, or the same plane.
      const e=crossing(A.P,9*k,n,q,m); if (!e) continue;
      for (const depth of [1.05,3]) for (const u of [.5,.15,.85])
        if (both([0,1,2].map(x=>e[0][x]+u*(e[1][x]-e[0][x])-depth*tol*(n[x]+m[x])/c))) return true;
    }
  }) || A.deep && both(A.deep) || B.deep && both(apply(R,...B.deep));
  return found?{point:apply(pa,...point)}:null;
}

function sweep(a,b,poses,opts={}) {
  for (let index=0;index<poses.length;index++) {
    const p=poses[index],[poseA,poseB]=Array.isArray(p)?p:[opts.poseA||null,p];
    const hit=overlap(a,b,poseB,{...opts,poseA});
    if (hit) return {index,...hit};
  }
  return null;
}
// Fill in between poses that share an axis and pivot.
function path(part,poses,step=.25) {
  if (!(step>0)) throw Error("step must be positive");
  const T=tree(part),full=poses.map(p=>({rotate:0,dx:0,dy:0,dz:0,...p})),out=[full[0]];
  for (let i=1;i<full.length;i++) {
    const a=full[i-1],b=full[i];
    if (a.matrix || b.matrix) throw Error("path() needs rotate and shift poses");
    const turn=b.rotate-a.rotate,from=a.rotate?a:b,to=b.rotate?b:a;
    for (const k of ["axis","pivot"])
      if (a.rotate && b.rotate && JSON.stringify(from[k])!==JSON.stringify(to[k]))
        throw Error("Poses "+(i-1)+" and "+i+" turn about different lines. Split the path there");
    const hinge=turn?{...(from.axis&&{axis:from.axis}),...(from.pivot&&{pivot:from.pivot})}:null;
    const axis=from.axis||[0,0,1],o=from.pivot||[0,0,0],len=Math.hypot(...axis);
    let far=0;
    if (turn) for (let c=0;c<8;c++) far=Math.max(far,Math.hypot(...cross(axis,
      [0,1,2].map(k=>T.C[k]+(c>>k&1?1:-1)*T.H[k]-(o[k]||0))))/len);
    const n=Math.max(1,Math.ceil((far*Math.abs(turn)+Math.hypot(b.dx-a.dx,b.dy-a.dy,b.dz-a.dz))/step-1e-9));
    for (let j=1;j<=n;j++) {
      const p={...b,...hinge};
      for (const k of ["rotate","dx","dy","dz"]) p[k]=j===n?b[k]:a[k]+(b[k]-a[k])*j/n;
      out.push(p);
    }
  }
  return out;
}

// Squared distance between segments p+s u and q+t v, 0<=s,t<=1.
function segments(p,i,i2,q,j,j2) {
  const ux=p[i2]-p[i],uy=p[i2+1]-p[i+1],uz=p[i2+2]-p[i+2],vx=q[j2]-q[j],vy=q[j2+1]-q[j+1],vz=q[j2+2]-q[j+2],
    wx=p[i]-q[j],wy=p[i+1]-q[j+1],wz=p[i+2]-q[j+2];
  const a=ux*ux+uy*uy+uz*uz,b=ux*vx+uy*vy+uz*vz,c=vx*vx+vy*vy+vz*vz,
    d=ux*wx+uy*wy+uz*wz,e=vx*wx+vy*wy+vz*wz,D=a*c-b*b,clip=x=>x>0?x<1?x:1:0;
  let s=D>1e-14*a*c?clip((b*e-c*d)/D):0;
  const t=clip((b*s+e)/c||0); s=clip((b*t-d)/a||0);
  const x=wx+s*ux-t*vx,y=wy+s*uy-t*vy,z=wz+s*uz-t*vz;
  return x*x+y*y+z*z;
}
function clearance(a,b,poseB=null,{poseA=null,limit=Infinity}={}) {
  const A=tree(a),B=tree(b),R=relative(motion(poseA),motion(poseB));
  if (A.deep && inside(B,...back(R,...A.deep)) || B.deep && inside(A,...apply(R,...B.deep))) return 0;
  let best=limit*limit;
  const zero=pairs(A,B,R,()=>best,(i,j)=>{
    for (const [q,m] of leafTriangles(B,j,R)) for (let s=A.from[i];s<A.to[i];s++) {
      const k=A.order[s],P=A.P,o=9*k;
      if (crossing(P,o,[A.N[3*k],A.N[3*k+1],A.N[3*k+2]],q,m)) return true;
      for (let x=0;x<3;x++) {
        best=Math.min(best,pointTriangle(P,o,q[3*x],q[3*x+1],q[3*x+2]),
          pointTriangle(q,0,P[o+3*x],P[o+3*x+1],P[o+3*x+2]));
        for (let y=0;y<3;y++) best=Math.min(best,segments(P,o+3*x,o+3*((x+1)%3),q,3*y,3*((y+1)%3)));
      }
    }
    return best===0;
  });
  return zero?0:Math.sqrt(best);
}

function collisions(parts,poses={},{tol,ignore=[]}={}) {
  const out=[],skip=new Set(ignore.flatMap(([a,b])=>[a+"\0"+b,b+"\0"+a]));
  for (const k of Object.keys(poses)) if (!parts.some(p=>p.name===k)) throw Error("No part named "+k);
  parts.forEach((a,i)=>parts.slice(i+1).forEach(b=>{
    if (skip.has(a.name+"\0"+b.name)) return;
    const hit=overlap(a,b,poses[b.name],{tol,poseA:poses[a.name]});
    if (hit) out.push({a:a.name,b:b.name,...hit});
  }));
  return out;
}
globalThis.PuzzleCheck={overlap,sweep,path,clearance,collisions,world};
if (typeof module==="object") module.exports=globalThis.PuzzleCheck;
})();
