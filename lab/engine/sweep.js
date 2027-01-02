// Exact sweeps for straight pushes and for turns, with no time steps.
//
// A point of a part that is pushed along a line traces that line. A point of a
// part that turns about an axis traces a circle. So lay a fine grid of lines
// (or circles) through both parts. On each one the moving part hits the other
// exactly when some front face of the moving part has a near face of the other
// part ahead of it, closer than the travel. Nothing between the start and the
// end of the move is skipped, and one test costs a few milliseconds.
//
//   straight(A,B,by,{poseA,poseB,grid})            push A by the vector `by`
//   turn(A,B,{axis,pivot,angle},{poseA,poseB,grid})  turn A about a line
//       both give {width,at}: the widest spot that gets in the way, in mm, and
//       the travel in mm or radians at which it is met. width 0 means free.
//   resting(A,B,{poseA,poseB,grid})                deepest overlap at rest, mm
//
// width is how far plastic would have to bend to let the part past, so it is
// also the strength of a stop. Parts are {v,f} in world millimetres.
"use strict";
const {motion}=require("./load.js");
const tau=2*Math.PI,shift=[.38196601,.27201965];   // Grid lines never meet a face edge-on.
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
function basis(w) {
  const L=Math.hypot(...w),d=w.map(x=>x/L),k=d.map(Math.abs).indexOf(Math.min(...d.map(Math.abs)));
  const e=[0,0,0]; e[k]=1;
  const a=cross(e,d),l=Math.hypot(...a),u=a.map(x=>x/l);
  return [u,cross(d,u),d];   // Right-handed: u x v = d
}
// Vertices seen from the sweep's own frame, and their box.
function seen(part,pose,[e,f,g],o) {
  const {m,t}=motion(pose),n=part.v.length,out=new Float64Array(3*n),lo=[Infinity,Infinity,Infinity],hi=[-Infinity,-Infinity,-Infinity];
  const r=[e,f,g].map(a=>[0,1,2].map(j=>a[0]*m[j]+a[1]*m[3+j]+a[2]*m[6+j])),s=[e,f,g].map(a=>a[0]*(t[0]-o[0])+a[1]*(t[1]-o[1])+a[2]*(t[2]-o[2]));
  for (let i=0;i<n;i++) { const p=part.v[i]; for (let k=0;k<3;k++) {
    const x=r[k][0]*p[0]+r[k][1]*p[1]+r[k][2]*p[2]+s[k]; out[3*i+k]=x; if (x<lo[k]) lo[k]=x; if (x>hi[k]) hi[k]=x;
  } }
  return {q:out,f:part.f,lo,hi};
}
class Lists {
  constructor(n) { this.head=new Int32Array(n).fill(-1); this.next=new Int32Array(1024); this.value=new Float64Array(1024); this.n=0; }
  add(i,x) {
    if (this.n===this.next.length) { const a=new Int32Array(2*this.n),b=new Float64Array(2*this.n); a.set(this.next); b.set(this.value); this.next=a; this.value=b; }
    this.value[this.n]=x; this.next[this.n]=this.head[i]; this.head[i]=this.n++;
  }
}
// Visit every grid line that passes through a face looking along `side` (+1 front, -1 back).
function faces({q,f},W,side,visit) {
  const {u0,v0,nu,nv,g}=W,X=[0,0];
  for (const [a,b,c] of f) {
    const A=3*a,B=3*b,D=3*c,au=q[A],av=q[A+1],aw=q[A+2],bu=q[B],bv=q[B+1],bw=q[B+2],cu=q[D],cv=q[D+1],cw=q[D+2];
    const area=(bu-au)*(cv-av)-(bv-av)*(cu-au);
    if (!(area*side>0)) continue;
    const lo=Math.min(av,bv,cv),hi=Math.max(av,bv,cv),j0=Math.max(0,Math.ceil((lo-v0)/g)),j1=Math.min(nv-1,Math.floor((hi-v0)/g));
    if (j0>j1 || Math.max(au,bu,cu)<u0 || Math.min(au,bu,cu)>u0+nu*g) continue;
    // Height over the plane of the face.
    const su=((bw-aw)*(cv-av)-(bv-av)*(cw-aw))/area,sv=((bu-au)*(cw-aw)-(bw-aw)*(cu-au))/area,wl=Math.min(aw,bw,cw),wh=Math.max(aw,bw,cw);
    for (let j=j0;j<=j1;j++) {
      const v=v0+j*g; let k=0;
      // An edge is always cut from its lower end, so neighbours agree exactly.
      for (let e=0;e<3;e++) {
        const pu=e===0?au:e===1?bu:cu,pv=e===0?av:e===1?bv:cv,ru=e===0?bu:e===1?cu:au,rv=e===0?bv:e===1?cv:av;
        if ((pv<=v)===(rv<=v)) continue;
        X[k++]=pv<rv || pv===rv&&pu<ru?pu+(v-pv)/(rv-pv)*(ru-pu):ru+(v-rv)/(pv-rv)*(pu-ru);
      }
      if (k<2) continue;
      const l=Math.min(X[0],X[1]),r=Math.max(X[0],X[1]),i0=Math.max(0,Math.ceil((l-u0)/g)),i1=Math.min(nu-1,Math.ceil((r-u0)/g)-1);
      for (let i=i0;i<=i1;i++) { const w=aw+su*(u0+i*g-au)+sv*(v-av); visit(j*nu+i,w<wl?wl:w>wh?wh:w); }
    }
  }
}
// The same for circles about the third axis: u is the radius, v the height.
function rims({q,f},W,side,visit) {
  const {u0,v0,nu,nv,g}=W;
  for (const [a,b,c] of f) {
    const A=3*a,B=3*b,D=3*c,az=q[A+2],bz=q[B+2],cz=q[D+2];
    const j0=Math.max(0,Math.ceil((Math.min(az,bz,cz)-v0)/g)),j1=Math.min(nv-1,Math.floor((Math.max(az,bz,cz)-v0)/g));
    for (let j=j0;j<=j1;j++) {
      const z=v0+j*g; let px=0,py=0,qx=0,qy=0,k=0;
      for (let e=0;e<3;e++) {
        const P=e===0?A:e===1?B:D,R=e===0?B:e===1?D:A,pz=q[P+2],rz=q[R+2];
        if ((pz<=z)===(rz<=z)) continue;
        const up=pz<=z,L=up?P:R,H=up?R:P,t=(z-q[L+2])/(q[H+2]-q[L+2]),x=q[L]+t*(q[H]-q[L]),y=q[L+1]+t*(q[H+1]-q[L+1]);
        // Plastic lies to the left of the cut from the falling edge to the rising one.
        if (up) { qx=x; qy=y; } else { px=x; py=y; }
        k++;
      }
      if (k<2) continue;
      const dx=qx-px,dy=qy-py,AA=dx*dx+dy*dy; if (!(AA>0)) continue;
      const rp=px*px+py*py,rq=qx*qx+qy*qy,BB=px*dx+py*dy,s=-BB/AA,near=s>0&&s<1?Math.max(0,rp-BB*BB/AA):Math.min(rp,rq);
      const i0=Math.max(0,Math.ceil((Math.sqrt(near)-u0)/g)),i1=Math.min(nu-1,Math.floor((Math.sqrt(Math.max(rp,rq))-u0)/g));
      for (let i=i0;i<=i1;i++) {
        const r=u0+i*g,r2=r*r,P=rp<=r2,Q=rq<=r2;
        if (P && Q) continue;
        const d=BB*BB-AA*(rp-r2); if (d<0) continue;
        const h=Math.sqrt(d);
        // A cut heading outward has its plastic ahead in the turning direction.
        if (side<0) { if (!Q && (P || s>0&&s<1)) { const t=(h-BB)/AA; visit(j*nu+i,Math.atan2(py+t*dy,px+t*dx),r); } }
        else if (!P && (Q || s>0&&s<1)) { const t=(-h-BB)/AA; visit(j*nu+i,Math.atan2(py+t*dy,px+t*dx),r); }
      }
    }
  }
}
// Largest square of blocked grid lines, and the earliest travel among the big ones.
function widest(gap,W,limit) {
  const {nu,nv,g}=W; let prev=new Int32Array(nu+1),row=new Int32Array(nu+1),top=0,count=0,at=Infinity,spot=null;
  for (let j=0;j<nv;j++) {
    for (let i=0;i<nu;i++) {
      const x=gap[j*nu+i];
      if (x<limit) { const s=1+Math.min(prev[i],prev[i+1],row[i]); row[i+1]=s; count++; if (s>top) { top=s; spot=[i,j]; } } else row[i+1]=0;
    }
    [prev,row]=[row,prev]; row[0]=0; prev[0]=0;
  }
  // One grid line alone is facet noise or a rub, not a stop.
  if (top<2) return {width:0,at:null,rub:count*g*g};
  for (let j=Math.max(0,spot[1]-top+1);j<=spot[1];j++) for (let i=Math.max(0,spot[0]-top+1);i<=spot[0];i++) at=Math.min(at,gap[j*nu+i]);
  return {width:+(top*g).toFixed(3),at:Math.max(0,at),rub:count*g*g,spot};
}
function windowOf(a,b,g,pad=0) {
  const u=Math.max(a[0],b[0])-pad,U=Math.min(a[1],b[1])+pad,v=Math.max(a[2],b[2])-pad,V=Math.min(a[3],b[3])+pad;
  if (!(U>u && V>v)) return null;
  const u0=(Math.floor(u/g)+shift[0])*g,v0=(Math.floor(v/g)+shift[1])*g;
  const nu=Math.floor((U-u0)/g)+1,nv=Math.floor((V-v0)/g)+1;
  return nu>0&&nv>0?{u0,v0,nu,nv,g}:null;
}
const none={width:0,at:null,rub:0};
function straight(A,B,by,{poseA=null,poseB=null,grid=.1,tol=.03}={}) {
  const travel=Math.hypot(...by); if (!(travel>0)) return none;
  const e=basis(by),o=[0,0,0],a=seen(A,poseA,e,o),b=seen(B,poseB,e,o);
  // Nothing ahead, or nothing within reach.
  if (b.hi[2]<=a.lo[2]+tol || b.lo[2]>=a.hi[2]+travel) return none;
  const W=windowOf([a.lo[0],a.hi[0],a.lo[1],a.hi[1]],[b.lo[0],b.hi[0],b.lo[1],b.hi[1]],grid); if (!W) return none;
  const L=new Lists(W.nu*W.nv),gap=new Float64Array(W.nu*W.nv).fill(Infinity),{head,next}=L;
  faces(b,W,-1,(i,w)=>L.add(i,w));
  const value=L.value;
  faces(a,W,1,(i,w)=>{ for (let k=head[i];k>=0;k=L.next[k]) { const g=L.value[k]-w; if (g>=-tol && g<gap[i]) gap[i]=g; } });
  void next; void value;
  return widest(gap,W,travel-1e-9);
}
function radii({q,f},lo,hi) {
  let near=Infinity,far=0;
  for (let i=0;i<q.length;i+=3) far=Math.max(far,q[i]*q[i]+q[i+1]*q[i+1]);
  // The nearest point can lie inside a face, so bound it by the box as well.
  const x=lo[0]>0?lo[0]:hi[0]<0?-hi[0]:0,y=lo[1]>0?lo[1]:hi[1]<0?-hi[1]:0;
  near=Math.hypot(x,y); void f;
  return [near,Math.sqrt(far)];
}
function turn(A,B,{axis=[0,0,1],pivot=[0,0,0],angle},{poseA=null,poseB=null,grid=.1,tol=.03}={}) {
  if (!angle) return none;
  const w=angle<0?axis.map(x=>-x):axis,T=Math.abs(angle),e=basis(w),o=[pivot[0],pivot[1],pivot[2]||0];
  const a=seen(A,poseA,e,o),b=seen(B,poseB,e,o),ra=radii(a,a.lo,a.hi),rb=radii(b,b.lo,b.hi);
  const W=windowOf([...ra,a.lo[2],a.hi[2]],[...rb,b.lo[2],b.hi[2]],grid); if (!W) return none;
  const L=new Lists(W.nu*W.nv),gap=new Float64Array(W.nu*W.nv).fill(Infinity);
  rims(b,W,-1,(i,t)=>L.add(i,t));
  rims(a,W,1,(i,t,r)=>{
    const slack=tol/r;
    for (let k=L.head[i];k>=0;k=L.next[k]) { let g=(L.value[k]-t+slack)%tau; if (g<0) g+=tau; g-=slack; if (g<gap[i]) gap[i]=g; }
  });
  return widest(gap,W,T-1e-9);
}
// Overlap of two parts where they stand: the widest column in which both are solid.
function resting(A,B,{poseA=null,poseB=null,grid=.15,tol=.03}={}) {
  let worst=Infinity;
  for (const d of [[0,0,1],[1,.0007,.0003]]) {
    const e=basis(d),o=[0,0,0],a=seen(A,poseA,e,o),b=seen(B,poseB,e,o);
    if ([0,1,2].some(k=>a.hi[k]<b.lo[k]+tol || b.hi[k]<a.lo[k]+tol)) return 0;
    const W=windowOf([a.lo[0],a.hi[0],a.lo[1],a.hi[1]],[b.lo[0],b.hi[0],b.lo[1],b.hi[1]],grid); if (!W) return 0;
    const N=W.nu*W.nv,spans=s=>{
      const In=new Lists(N),Out=new Lists(N); faces(s,W,-1,(i,w)=>In.add(i,w)); faces(s,W,1,(i,w)=>Out.add(i,w));
      const list=(L,i)=>{ const r=[]; for (let k=L.head[i];k>=0;k=L.next[k]) r.push(L.value[k]); return r.sort((x,y)=>x-y); };
      return i=>{ const x=list(In,i),y=list(Out,i); return x.length===y.length?x.map((p,k)=>[p,y[k]]):[]; };
    };
    const sa=spans(a),sb=spans(b),gap=new Float64Array(N).fill(Infinity);
    for (let i=0;i<N;i++) { const p=sa(i); if (!p.length) continue; const q=sb(i); for (const [x,X] of p) for (const [y,Y] of q) if (Math.min(X,Y)-Math.max(x,y)>tol) gap[i]=0; }
    worst=Math.min(worst,widest(gap,W,1).width); if (!worst) return 0;
  }
  return worst;
}
module.exports={straight,turn,resting,basis};
