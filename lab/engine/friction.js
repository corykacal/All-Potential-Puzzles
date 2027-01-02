// Does friction let every move through? Critical friction from the real shapes.
//
//   node lab/engine/friction.js FOLDER [seed] [--level N] [--size N] [--set k=v]
//     --moves 24     how many different moves to look at
//     --only TEXT    just the moves whose id starts with TEXT
//     --seconds 90   stop looking at new moves after this long
//     --all 1        one line for every move and finger place
//     --json FILE    also write the full report
//   friction(parts,rig,{moves,only,design,clearance,places})
//
// A jam is geometry. Above the critical friction no push is strong enough, so the
// answer is a friction value and not a force. Dry printed plastic needs 0.5.
//
// How it works, and why the answer is right
//  1. Faces of the moving part that look at faces standing still, closer than the
//     gap plus 0.3 mm, are clipped against each other. Two flat faces can only touch
//     first at a corner of their overlap, so the corners stand for the whole face.
//  2. The play: a small shift and turn x is possible while  -n.(x at c) <= gap  holds
//     at every corner c with normal n. That is a convex polytope in 6 numbers.
//  3. The push makes the part settle in the corner of that polytope that lies furthest
//     along the push (a linear program, with the move itself taken out). Its
//     multipliers are the normal forces. Opposite walls are never both touched
//     unless the part really can wedge across them, so a plain channel is no jam.
//  4. Every touching corner drags with mu N against its own slide. The drag is added to
//     the push and the part settles again until nothing changes. At that fixed point
//     all forces balance except along the move. What is left along the move is the push
//     minus the drag. Everything scales with the push, so its sign says whether any
//     push works. The smallest mu that makes it zero is the critical friction.
//  5. Parts that move in different ways at once (a ramp and its follower) get 6 numbers
//     each and share one linear program.
//  The full friction cone on the same touching corners gives `holds`, a lower value
//  from which the part can also stay wedged after it was squeezed or twisted.
//
// Where the finger goes: rig.grip, either {"Key*":[[x,y,z],...]} in the coordinates in which
// `parts` stand, or (partName,move)=>points. An entry may also be a list of points that
// push at the same time, such as thumb and finger on a knob, or the word "tip" or {tip:[x,y,z]}
// when the puzzle is tipped and the weight does the work ([x,y,z] is then the way down).
// Without rig.grip it tries the middles of the faces a finger can reach, and the top.
"use strict";
const fs=require("node:fs");
const {load,rigOf,motion,arguments:args}=require("./load.js"),{between}=require("./fit.js");
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2],cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const sub=(a,b)=>[a[0]-b[0],a[1]-b[1],a[2]-b[2]],add=(a,b,k=1)=>[a[0]+k*b[0],a[1]+k*b[1],a[2]+k*b[2]],len=a=>Math.hypot(a[0],a[1],a[2]);
const unit=a=>{ const l=len(a)||1; return [a[0]/l,a[1]/l,a[2]/l]; },same=(a,b)=>JSON.stringify(a||null)===JSON.stringify(b||null);
const like=(n,p)=>p.endsWith("*")?n.startsWith(p.slice(0,-1)):n===p;
const mul=(m,p)=>[m[0]*p[0]+m[1]*p[1]+m[2]*p[2],m[3]*p[0]+m[4]*p[1]+m[5]*p[2],m[6]*p[0]+m[7]*p[1]+m[8]*p[2]];
const put=({m,t},p)=>add(mul(m,p),t);
const times=(a,b)=>{ const o=[]; for (let i=0;i<3;i++) for (let j=0;j<3;j++) o.push(a[3*i]*b[j]+a[3*i+1]*b[3+j]+a[3*i+2]*b[6+j]); return o; };
const flip=m=>[m[0],m[3],m[6],m[1],m[4],m[7],m[2],m[5],m[8]];

// ---- The linear program ----
// Largest c.y with A y <= b and every |y| <= box. Dual simplex from the corner of the
// box that c points at, so it is always at the best point of the limits it knows.
function furthest(A,m,n,b,c,box) {
  const V=new Float64Array(n*n),rhs=new Float64Array(n),who=new Int32Array(n),l=new Float64Array(n),y=new Float64Array(n),al=new Float64Array(n);
  let big=0; for (let j=0;j<n;j++) big=Math.max(big,Math.abs(c[j]));
  for (let j=0;j<n;j++) { const w=c[j]+1e-9*big*Math.sin(j*7.3+1.1),s=w<0?-1:1; V[j*n+j]=s; rhs[j]=box; who[j]=-1-j; l[j]=Math.abs(w); }
  let steps=0;
  for (;;) {
    for (let j=0;j<n;j++) { let s=0; for (let r=0;r<n;r++) s+=V[j*n+r]*rhs[r]; y[j]=s; }
    let worst=1e-7,k=-1;
    for (let i=0;i<m;i++) { let s=-b[i]; for (let j=0;j<n;j++) s+=A[i*n+j]*y[j]; if (s>worst) { worst=s; k=i; } }
    for (let j=0;j<n;j++) if (Math.abs(y[j])-box>worst) { worst=Math.abs(y[j])-box; k=-1-j-(y[j]<0?n:0); }
    if (worst<=1e-7 || ++steps>600) break;
    const row=j=>k>=0?A[k*n+j]:(-1-k)%n===j?(k<-n?-1:1):0;
    let out=-1,best=Infinity;
    for (let r=0;r<n;r++) { let s=0; for (let j=0;j<n;j++) s+=V[j*n+r]*row(j); al[r]=s; if (s>1e-9) { const q=l[r]/s; if (q<best-1e-12 || q<best+1e-12 && s>al[out]) { best=q; out=r; } } }
    if (out<0) return {y,l,who,steps,ok:false};
    for (let r=0;r<n;r++) l[r]=r===out?best:Math.max(0,l[r]-best*al[r]);
    for (let j=0;j<n;j++) { const p=V[j*n+out]/al[out]; for (let r=0;r<n;r++) V[j*n+r]=r===out?p:V[j*n+r]-p*al[r]; }
    rhs[out]=k>=0?b[k]:box; who[out]=k;
  }
  return {y,l,who,steps,ok:steps<=600};
}

// ---- Shapes ----
const shapes=new WeakMap();
// Welded corners, triangles with normals, and the neighbours of every corner.
function shape(p) {
  let s=shapes.get(p); if (s) return s;
  const key=new Map(),v=[],of=p.v.map(q=>{ const k=q.map(x=>Math.round(x*2e3)).join(); let i=key.get(k); if (i===undefined) { i=v.length; key.set(k,i); v.push(q); } return i; });
  const f=[],n=[],near=v.map(()=>new Set()); let vol=0,mid=[0,0,0];
  for (const t of p.f) {
    const q=t.map(i=>of[i]); if (q[0]===q[1]||q[1]===q[2]||q[0]===q[2]) continue;
    const [a,b,c]=q.map(i=>v[i]),w=cross(sub(b,a),sub(c,a)),l=len(w); if (l<1e-9) continue;
    f.push(q); n.push([w[0]/l,w[1]/l,w[2]/l,l/2]); q.forEach((i,k)=>{ near[i].add(q[(k+1)%3]); near[i].add(q[(k+2)%3]); });
    const d=dot(a,cross(b,c))/6; vol+=d; for (let k=0;k<3;k++) mid[k]+=d*(a[k]+b[k]+c[k])/4;
  }
  const lo=[0,1,2].map(i=>v.reduce((m,q)=>Math.min(m,q[i]),Infinity)),hi=[0,1,2].map(i=>v.reduce((m,q)=>Math.max(m,q[i]),-Infinity));
  s={v,f,n,near:near.map(x=>[...x]),vol,mid:mid.map(x=>x/vol),lo,hi,reach:len(sub(hi,lo))/2}; shapes.set(p,s); return s;
}
// The same shape where it stands now, cut down to what lies inside a box.
function placed(s,pose,lo,hi) {
  const v=s.v.map(p=>put(pose,p)),f=[];
  for (let i=0;i<s.f.length;i++) {
    const [a,b,c]=s.f[i],A=v[a],B=v[b],C=v[c]; let ok=true;
    const l=[0,0,0],h=[0,0,0]; for (let k=0;k<3&&ok;k++) { l[k]=Math.min(A[k],B[k],C[k]); h[k]=Math.max(A[k],B[k],C[k]); if (h[k]<lo[k] || l[k]>hi[k]) ok=false; }
    if (ok) f.push({t:s.f[i],n:mul(pose.m,s.n[i]),l,h,p:[A,B,C]});
  }
  return {v,f,near:s.near};
}
const boxOf=(s,pose)=>{ const lo=[Infinity,Infinity,Infinity],hi=[-Infinity,-Infinity,-Infinity]; for (const p of s.v) { const q=put(pose,p); for (let k=0;k<3;k++) { if (q[k]<lo[k]) lo[k]=q[k]; if (q[k]>hi[k]) hi[k]=q[k]; } } return {lo,hi}; };

// ---- Contacts ----
// Corners of the overlap of two triangles seen along n, each with its gap.
function clip(P,Q,n,emit,exact) {
  const e=Math.abs(n[0])<.6?[1,0,0]:[0,1,0],u=unit(cross(n,e)),w=cross(n,u),flat=T=>T.map(p=>[dot(p,u),dot(p,w),dot(p,n)]);
  let a=flat(P),b=flat(Q); const area=t=>(t[1][0]-t[0][0])*(t[2][1]-t[0][1])-(t[1][1]-t[0][1])*(t[2][0]-t[0][0]);
  const level=t=>{ const d=area(t); if (Math.abs(d)<1e-9) return null; const s=((t[1][2]-t[0][2])*(t[2][1]-t[0][1])-(t[1][1]-t[0][1])*(t[2][2]-t[0][2]))/d,r=((t[1][0]-t[0][0])*(t[2][2]-t[0][2])-(t[1][2]-t[0][2])*(t[2][0]-t[0][0]))/d; return (x,y)=>t[0][2]+s*(x-t[0][0])+r*(y-t[0][1]); };
  const za=level(a),zb=level(b); if (!za || !zb) return;
  if (area(b)<0) b=[b[0],b[2],b[1]];
  let poly=a.map(p=>[p[0],p[1]]);
  for (let i=0;i<3&&poly.length;i++) {
    const p=b[i],q=b[(i+1)%3],side=x=>(q[0]-p[0])*(x[1]-p[1])-(q[1]-p[1])*(x[0]-p[0]),o=[];
    for (let k=0;k<poly.length;k++) { const x=poly[k],y=poly[(k+1)%poly.length],s=side(x),t=side(y); if (s>=-1e-9) o.push(x); if (s>1e-9&&t<-1e-9 || s<-1e-9&&t>1e-9) { const r=s/(s-t); o.push([x[0]+r*(y[0]-x[0]),x[1]+r*(y[1]-x[1])]); } }
    poly=o;
  }
  for (const [x,y] of poly) { const A=za(x,y),B=zb(x,y),z=(A+B)/2; emit([x*u[0]+y*w[0]+z*n[0],x*u[1]+y*w[1]+z*n[1],x*u[2]+y*w[2]+z*n[2]],A-B,exact&&exact(a,b,x,y)); }
}
// Two faces that are not quite parallel touch at a corner of one (push square to the other face)
// or where two edges cross (push square to both edges).
const trueNormal=(PA,PB,na,nb,n)=>(a,b,x,y)=>{
  const at=(t)=>t.some(p=>Math.abs(p[0]-x)+Math.abs(p[1]-y)<1e-6),on=(t)=>{ let e=0,best=Infinity; for (let i=0;i<3;i++) { const p=t[i],q=t[(i+1)%3],l=Math.hypot(q[0]-p[0],q[1]-p[1])||1,d=Math.abs((q[0]-p[0])*(y-p[1])-(q[1]-p[1])*(x-p[0]))/l; if (d<best) { best=d; e=i; } } return [t[e],t[(e+1)%3]]; };
  const inA=at(a),inB=at(b); if (inA && !inB) return nb; if (inB && !inA) return na.slice(0,3).map(v=>-v); if (inA) return n;
  const [p,q]=on(a),[r,s]=on(b),c=cross(sub(q,p),sub(s,r)),l=len(c); if (l<1e-3*len(sub(q,p))*len(sub(s,r))) return n;
  const e=Math.abs(n[0])<.6?[1,0,0]:[0,1,0],u=unit(cross(n,e)),w=cross(n,u),k=(c[2]<0?-1:1)/l; return [0,1,2].map(i=>k*(c[0]*u[i]+c[1]*w[i]+c[2]*n[i]));
};
// Everything of `a` (moving) that could touch `b`: {c,n,g}, n points into a.
function contacts(a,b,reach) {
  const out=[],emit=n=>(c,g,m)=>{ if (g>-.06 && g<reach) out.push({c,n:m||n,g:Math.max(0,g)}); };
  const B=b.f.slice().sort((x,y)=>x.l[0]-y.l[0]); let widest=0; for (const t of B) widest=Math.max(widest,t.h[0]-t.l[0]);
  const inside=(p,A,N)=>{ for (let k=0;k<3;k++) if (dot(cross(sub(A[(k+1)%3],A[k]),sub(p,A[k])),N)<-1e-7) return false; return true; };
  const foremost=(s,i,n)=>s.near[i].every(j=>dot(sub(s.v[j],s.v[i]),n)>-1e-4);
  // Each corner is tried once against each face.
  const triedA=new Set(),triedB=new Set(),wide=B.length+1,many=a.f.length+1;
  for (let ai=0;ai<a.f.length;ai++) {
    const A=a.f[ai],PA=A.p; let lo=0,hi=B.length; const from=A.l[0]-reach-widest; while (lo<hi) { const m=lo+hi>>1; if (B[m].l[0]<from) lo=m+1; else hi=m; }
    for (let k=lo;k<B.length && B[k].l[0]<=A.h[0]+reach;k++) {
      const T=B[k]; if (T.h[0]<A.l[0]-reach || T.h[1]<A.l[1]-reach || T.l[1]>A.h[1]+reach || T.h[2]<A.l[2]-reach || T.l[2]>A.h[2]+reach) continue;
      const d=dot(A.n,T.n),PB=T.p;
      if (d<-.9) {
        // Skip pairs of planes that are nowhere close.
        const q=PB[0],g=(PA[0][0]-q[0])*T.n[0]+(PA[0][1]-q[1])*T.n[1]+(PA[0][2]-q[2])*T.n[2]; if (d<-.9998 && (g>reach+1 || g<-1)) continue;
        const n=unit(sub(T.n,A.n)); clip(PA,PB,n,emit(n),d<-.9998?null:trueNormal(PA,PB,A.n,T.n,n)); continue;
      }
      // A sharp corner of one against a face of the other.
      const q=PB[0],u=T.n,v=A.n;
      for (let j=0;j<3;j++) { const p=PA[j],g=(p[0]-q[0])*u[0]+(p[1]-q[1])*u[1]+(p[2]-q[2])*u[2]; if (g<-.06 || g>reach) continue; const i=A.t[j],key=i*wide+k; if (triedA.has(key)) continue; triedA.add(key); if (!inside(p,PB,u) || !foremost(a,i,u)) continue; emit(u)(p,g); }
      for (let j=0;j<3;j++) { const p=PB[j],g=(p[0]-PA[0][0])*v[0]+(p[1]-PA[0][1])*v[1]+(p[2]-PA[0][2])*v[2]; if (g<-.06 || g>reach) continue; const i=T.t[j],key=i*many+ai; if (triedB.has(key)) continue; triedB.add(key); if (!inside(p,PA,v) || !foremost(b,i,v)) continue; emit([-v[0],-v[1],-v[2]])(p,g); }
    }
  }
  return out;
}
// Corners of one flat contact patch say it all. Others that nearly coincide count once.
function thin(list) {
  const flat=new Map(),out=[];
  for (const c of list) { const n=c.n,q=c.c,k=(((Math.round(n[0]*200)+200)*401+Math.round(n[1]*200)+200)*401+Math.round(n[2]*200)+200)*1e6+(Math.round((n[0]*q[0]+n[1]*q[1]+n[2]*q[2])*40)+5e3)*100+Math.round(c.g*40)+10; (flat.get(k)||flat.set(k,[]).get(k)).push(c); }
  for (const g of flat.values()) {
    if (g.length<4) { out.push(...g); continue; }
    const n=g[0].n,u=unit(cross(n,Math.abs(n[0])<.6?[1,0,0]:[0,1,0])),w=cross(n,u),p=g.map(c=>({c,x:dot(c.c,u),y:dot(c.c,w)})).sort((a,b)=>a.x-b.x||a.y-b.y);
    const half=q=>{ const h=[]; for (const s of q) { while (h.length>1 && (h[h.length-1].x-h[h.length-2].x)*(s.y-h[h.length-2].y)-(h[h.length-1].y-h[h.length-2].y)*(s.x-h[h.length-2].x)<=1e-6) h.pop(); h.push(s); } h.pop(); return h; };
    const hull=[...half(p),...half(p.slice().reverse())]; out.push(...(hull.length>1?hull:[p[0],p[p.length-1]]).map(s=>s.c));
  }
  const grid=new Map(),keep=[];
  for (const c of out.sort((a,b)=>a.g-b.g)) { const n=c.n,q=c.c,k=((((Math.round(q[0]*3)+1e3)*2e3+Math.round(q[1]*3)+1e3)*2e3+Math.round(q[2]*3)+1e3)*25+Math.round(n[0]*12)+12)*625+(Math.round(n[1]*12)+12)*25+Math.round(n[2]*12)+12; if (grid.has(k)) continue; grid.set(k,1); keep.push({...c,n:c.n.slice(0,3)}); }
  return keep;
}

// ---- One place along a move ----
// A body: {names,o,v,w,size}: a point o of it, how it moves (speed v at o, turning w).
function scene(shapesOf,now,bodies,all,reach) {
  const list=[],of=new Map(); bodies.forEach((b,i)=>b.names.forEach(n=>of.set(n,i)));
  const box=new Map(all.map(n=>[n,boxOf(shapesOf[n],now[n])]));
  for (const a of all) if (of.has(a)) for (const b of all) {
    if (a===b || of.get(a)===of.get(b) || of.has(b)&&a>b) continue;
    const A=box.get(a),B=box.get(b),lo=[0,1,2].map(k=>Math.max(A.lo[k],B.lo[k])-reach),hi=[0,1,2].map(k=>Math.min(A.hi[k],B.hi[k])+reach);
    if (lo.some((x,k)=>x>hi[k])) continue;
    for (const c of thin(contacts(placed(shapesOf[a],now[a],lo,hi),placed(shapesOf[b],now[b],lo,hi),reach))) list.push({...c,a,b});
  }
  const rows=[];
  for (const c of list) {
    const i=of.get(c.a),j=of.has(c.b)?of.get(c.b):-1,speed=(b,p)=>add(b.v,cross(b.w,sub(p,b.o)));
    let s=speed(bodies[i],c.c); if (j>=0) s=sub(s,speed(bodies[j],c.c));
    const l=len(s),into=l>1e-9?dot(s,c.n)/l:0;
    // A stop ahead or a wall left behind is no guide. A nearly parallel facet is one.
    if (Math.abs(into)>.2) continue;
    const n=l>1e-9?unit(add(c.n,s,-into/l)):c.n; rows.push({...c,n,i,j,slip:l>1e-9?unit(s):null,l});
  }
  return rows;
}
// Wrench of a force at a point on body i, in numbers that are all millimetres.
function wrench(bodies,i,p,f,out=new Float64Array(6*bodies.length),k=1) {
  const b=bodies[i],q=cross(sub(p,b.o),f); for (let t=0;t<3;t++) { out[6*i+t]+=k*f[t]; out[6*i+3+t]+=k*q[t]/b.size; } return out;
}
function solver(bodies,rows,{box=4}={}) {
  const N=6*bodies.length,n=N-1,m=rows.length,V=new Float64Array(N);
  bodies.forEach((b,i)=>{ for (let t=0;t<3;t++) { V[6*i+t]=b.v[t]; V[6*i+3+t]=b.w[t]*b.size; } });
  let L=Math.hypot(...V); for (let i=0;i<N;i++) V[i]/=L;
  // Reflection that sends the move to the last axis. The other axes span everything else.
  const h=V.slice(),sign=h[N-1]>0?1:-1; h[N-1]+=sign; const hh=h.reduce((s,x)=>s+x*x,0),turn=x=>{ let d=0; for (let i=0;i<N;i++) d+=h[i]*x[i]; d*=2/hh; const y=new Float64Array(N); for (let i=0;i<N;i++) y[i]=x[i]-d*h[i]; return y; };
  const A=new Float64Array(m*n),b=new Float64Array(m),drag=[],press=[];
  rows.forEach((c,i)=>{
    const w=wrench(bodies,c.i,c.c,c.n); if (c.j>=0) wrench(bodies,c.j,c.c,c.n,w,-1); press.push(w);
    const r=turn(w); for (let j=0;j<n;j++) A[i*n+j]=-r[j]; b[i]=c.g+1e-6*(1+Math.sin(i*12.9898)*.9);
    const f=new Float64Array(N); if (c.slip) { const s=c.slip.map(x=>-x); wrench(bodies,c.i,c.c,s,f); if (c.j>=0) wrench(bodies,c.j,c.c,s,f,-1); } drag.push(f);
  });
  const along=w=>{ let s=0; for (let i=0;i<N;i++) s+=w[i]*V[i]; return s; };
  const D=new Float64Array(m*n); drag.forEach((f,i)=>{ const r=turn(f); for (let j=0;j<n;j++) D[i*n+j]=r[j]; });
  // Plastic gives a little: a corner pressed in by d pushes back with K d. That shares the load
  // between corners that touch together, as real faces do. K is per unit of push.
  const K=400,soft=K*1e-7,N0=new Float64Array(m),r=new Float64Array(n),J=new Float64Array(n*(n+1));
  function force(x,t,mu,out) {
    for (let j=0;j<n;j++) out[j]=t[j]-soft*x[j]-(x[j]>box?K*(x[j]-box):x[j]<-box?K*(x[j]+box):0);
    for (let i=0;i<m;i++) { let d=-b[i]; for (let j=0;j<n;j++) d+=A[i*n+j]*x[j]; if (d<=0) { N0[i]=0; continue; } const q=N0[i]=K*d; for (let j=0;j<n;j++) out[j]-=q*(A[i*n+j]-mu*D[i*n+j]); }
    let s=0; for (let j=0;j<n;j++) s+=out[j]*out[j]; return Math.sqrt(s);
  }
  function solve(x,mu) {
    const q=n+1; J.fill(0); for (let j=0;j<n;j++) { J[j*q+j]=soft+(Math.abs(x[j])>box?K:0); J[j*q+n]=r[j]; }
    for (let i=0;i<m;i++) if (N0[i]>0) for (let j=0;j<n;j++) { const c=K*(A[i*n+j]-mu*D[i*n+j]); if (c) for (let k=0;k<n;k++) J[j*q+k]+=c*A[i*n+k]; }
    for (let c=0;c<n;c++) {
      let p=c; for (let j=c+1;j<n;j++) if (Math.abs(J[j*q+c])>Math.abs(J[p*q+c])) p=j; if (Math.abs(J[p*q+c])<1e-14) return null;
      if (p!==c) for (let k=c;k<q;k++) { const t=J[c*q+k]; J[c*q+k]=J[p*q+k]; J[p*q+k]=t; }
      for (let j=c+1;j<n;j++) { const g=J[j*q+c]/J[c*q+c]; if (g) for (let k=c;k<q;k++) J[j*q+k]-=g*J[c*q+k]; }
    }
    const d=new Float64Array(n); for (let c=n-1;c>=0;c--) { let t=J[c*q+n]; for (let k=c+1;k<n;k++) t-=J[c*q+k]*d[k]; d[c]=t/J[c*q+c]; } return d;
  }
  // Newton steps to the place where all forces balance. Returns what is left over.
  function newton(x,t,mu,most=60) {
    const trial=new Float64Array(n); let e=force(x,t,mu,r);
    for (let loops=0;e>1e-7 && loops<most;loops++) {
      const d=solve(x,mu); if (!d) break; let k=1,ok=false,q=0;
      for (let h=0;h<16;h++,k/=2) { for (let j=0;j<n;j++) trial[j]=x[j]+k*d[j]; q=force(trial,t,mu,r); if (q<e*(1-1e-4*k)) { ok=true; break; } }
      if (!ok) break; e=q; x.set(trial);
    }
    return e;
  }
  // Without friction the balance is the lowest point of a bowl, so this one always arrives.
  function bowl(x,t) {
    const trial=new Float64Array(n),energy=x=>{ let s=0; for (let j=0;j<n;j++) { const o=Math.max(0,Math.abs(x[j])-box); s+=soft*x[j]*x[j]/2+K*o*o/2-t[j]*x[j]; } for (let i=0;i<m;i++) { let d=-b[i]; for (let j=0;j<n;j++) d+=A[i*n+j]*x[j]; if (d>0) s+=K*d*d/2; } return s; };
    let now=energy(x),e=force(x,t,0,r);
    for (let loops=0;e>1e-7 && loops<200;loops++) { const d=solve(x,0); if (!d) break; let g=0; for (let j=0;j<n;j++) g+=d[j]*r[j]; let k=1,ok=false; for (let h=0;h<30;h++,k/=2) { for (let j=0;j<n;j++) trial[j]=x[j]+k*d[j]; const q=energy(trial); if (q<=now-1e-4*k*g) { now=q; ok=true; break; } } if (!ok) break; x.set(trial); e=force(x,t,0,r); }
    return e;
  }
  const fine=1e-5;
  // Settle under the push w with friction mu. left: what remains along the move, as a share of the push.
  // `known` keeps the places found for other friction values, as starting points.
  function settle(w,mu,known=[]) {
    const size=Math.hypot(...w)||1,t=turn(w).map(x=>x/size).slice(0,n),crowd=n>30;
    let x=null,e=Infinity,wedged=false; const near=known.filter(k=>k.mu<=mu).sort((a,b)=>b.mu-a.mu)[0];
    if (near) { x=near.x.slice(); e=newton(x,t,mu); }
    if (!(e<fine) && !crowd) { x=furthest(A,m,n,b,t,box).y.slice(); e=newton(x,t,mu); }
    if (!(e<fine)) {
      // Start again from no friction and raise it little by little.
      if (near) { x=near.x.slice(); e=newton(x,t,near.mu); } else { x=new Float64Array(n); e=bowl(x,t); }
      const from=near?near.mu:0; for (let k=1;k<=10 && e<fine;k++) e=newton(x,t,from+(mu-from)*k/10);
      if (!(e<fine) && !crowd) {
        // Last way: add the drag of the round before to the push, and settle without friction.
        const p=t.slice(),f=new Float64Array(n); let mix=1,last=Infinity;
        for (let k=0;k<40;k++) { if (Math.hypot(...f)>30) { wedged=true; break; } for (let j=0;j<n;j++) p[j]=t[j]+f[j]; bowl(x,p); e=force(x,t,mu,r); if (e<fine) break; if (e>.9*last) mix=Math.max(.05,mix*.7); last=e; for (let j=0;j<n;j++) { let g=0; for (let i=0;i<m;i++) if (N0[i]>0) g+=mu*N0[i]*D[i*n+j]; f[j]+=mix*(g-f[j]); } }
      }
    }
    // The drag feeds on itself: each round presses harder. No push gets through that.
    if (wedged) return {left:-1,force:N0.slice(),y:x,free:0,open:new Float64Array(N),move:new Float64Array(N),error:0};
    if (e<fine) known.push({mu,x:x.slice()});
    e=force(x,t,mu,r); const loops=0;
    const un=new Float64Array(N); let free=0; for (let j=0;j<n;j++) if (Math.abs(x[j])>box) { const q=K*(Math.abs(x[j])-box); free+=q; un[j]=x[j]>0?q:-q; }
    let left=along(w)/size; for (let i=0;i<m;i++) if (N0[i]>0) left+=mu*N0[i]*along(drag[i]);
    const z=new Float64Array(N); z.set(x); return {left,force:N0.slice(),y:x,free,open:free?turn(un):un,move:turn(z),loops,error:e};
  }
  // Can full friction cones on these touching corners hold the push w?
  function holds(w,touching,mu) {
    const k=8,M=touching.length*k,G=new Float64Array(M*N),z=new Float64Array(M);
    touching.forEach((i,q)=>{ const c=rows[i],e=c.slip||unit(cross(c.n,Math.abs(c.n[0])<.6?[1,0,0]:[0,1,0])),d=cross(c.n,e); for (let a=0;a<k;a++) {
      const s=add(add(c.n,e,mu*Math.cos(a*Math.PI/4)),d,mu*Math.sin(a*Math.PI/4)),x=wrench(bodies,c.i,c.c,s); if (c.j>=0) wrench(bodies,c.j,c.c,s,x,-1); const l=Math.hypot(...x); for (let j=0;j<N;j++) G[(q*k+a)*N+j]=-x[j]/l; } });
    const s=furthest(G,M,N,z,w,1); let v=0; for (let j=0;j<N;j++) v+=w[j]*s.y[j]; return v<1e-4*Math.hypot(...w);
  }
  return {settle,holds,along,rows,N};
}
const steps=[.1,.2,.3,.4,.5,.6,.75,1,1.4,2,3];
// Smallest friction at which f(mu) fails, by steps and then by halving.
function first(f,halves=8) {
  let lo=0,hi=null; for (const mu of steps) { if (!f(mu)) { hi=mu; break; } lo=mu; }
  if (hi===null) return Infinity;
  for (let k=0;k<halves;k++) { const mu=(lo+hi)/2; if (f(mu)) lo=mu; else hi=mu; }
  return (lo+hi)/2;
}
// The push of one finger place, weight included. A place is a list of points, or a way down.
function pushes(bodies,driver,place,weight) {
  const b=bodies[driver],w=new Float64Array(6*bodies.length);
  if (place.tip) return {push:w,rest:w};
  for (const p of place.at) { const s=add(b.v,cross(b.w,sub(p,b.o))); if (len(s)<1e-9) continue; wrench(bodies,driver,p,unit(s),w,1/place.at.length); if (place.press) wrench(bodies,driver,p,place.press,w,1/place.at.length); }
  return {push:w,rest:weight([0,0,-1])};
}
function judge(bodies,driver,rows,place,weight,design) {
  const S=solver(bodies,rows),sum=(a,b,k)=>a.map((x,i)=>x+k*b[i]);
  if (place.tip) {
    // The weight drives. Lean from flat towards the way down until it slides.
    const go=unit(bodies[driver].w.some(Boolean)&&!bodies[driver].v.some(Boolean)?add(bodies[driver].v,cross(bodies[driver].w,sub(bodies[driver].c,bodies[driver].o))):bodies[driver].v),down=place.tip===true?null:unit(place.tip);
    const way=down||unit([go[0],go[1],Math.min(0,go[2])-1e-6]),level=unit([way[0],way[1],0]),runs=(d,mu)=>S.settle(weight(d),mu).left>1e-4;
    let tip=null; for (let a=2;a<=90;a+=2) { const r=a*Math.PI/180,d=[level[0]*Math.sin(r),level[1]*Math.sin(r),-Math.cos(r)]; if (runs(d,design)) { tip=a; break; } }
    const crit=down?first(mu=>runs(down,mu)):null,s=S.settle(weight(down||way),design); return {critical:crit,holds:crit,tip,push:null,by:held(s,rows),free:0};
  }
  const {push,rest}=pushes(bodies,driver,place,weight),W=Math.hypot(...rest)||1,w=sum(push,rest,1e-4/W);
  let unsure=bodies.length>5; const known=[],state=mu=>S.settle(w,mu,known),loose=state(0),runs=mu=>{ const s=state(mu); if (mu<1 && s.error>1e-3 && s.error>Math.abs(s.left)) unsure=true; return s.left>1e-3; };
  let critical=first(runs),topples=false;
  // Push needed for a load of one: the smallest push that still gains ground.
  const need=mu=>{ const near=known.filter(k=>k.mu<=mu).slice(-3),ok=F=>S.settle(sum(rest,push,F),mu,near.slice()).left>1e-3; let lo=-7,hi=null; for (let e=-7;e<=9;e+=bodies.length>3?2:1) if (ok(2**e*W)) { hi=e; break; } else lo=e; if (hi===null) return Infinity; for (let k=0;k<(bodies.length>3?2:5);k++) { const e=(lo+hi)/2; if (ok(2**e*W)) hi=e; else lo=e; } return 2**hi*W; };
  const load=critical<design?Infinity:need(design)/W;
  let hand=false;
  if (loose.free>.02) {
    const go=unit(bodies[driver].v),floor=rows.some(c=>c.i===driver && c.n[2]>.7);
    if (Math.abs(go[2])<.5 && floor) {
      // It stands on a floor and nothing holds it down but its weight, so it may tip over instead of sliding.
      const k=6*driver,stands=mu=>{ const F=need(mu); if (F===Infinity) return false; const w=sum(rest,push,F*1.02),s=S.settle(w,mu); return Math.hypot(s.open[k+2],s.open[k+3],s.open[k+4])*Math.hypot(...w)<.03*W; };
      const t=bodies.length>3?Infinity:first(stands,4); if (t<critical) { critical=t; topples=true; }
    } else if (Math.hypot(...loose.move.slice(6*driver+3,6*driver+6))/bodies[driver].size>.1) { hand=true; critical=Infinity; }   // In the open the hand that carries it also steers it.
  }
  const at=Math.min(critical,design),s=state(Number.isFinite(at)?at*.98:design),touching=rows.map((_,i)=>i).filter(i=>s.force[i]>1e-6);
  const holds=touching.length?first(mu=>!S.holds(w,touching,mu),5):Infinity;
  return {critical,holds:hand?Infinity:Math.min(critical,holds),push:load,topples,hand,unsure,by:held(s,rows),free:loose.free,tilt:Math.hypot(...s.move.slice(6*driver+3,6*driver+6))/bodies[driver].size};
}
// The touching corners that carry most, as text.
function held(s,rows) {
  const top=rows.map((c,i)=>({c,N:s.force[i]})).filter(x=>x.N>1e-6).sort((a,b)=>b.N-a.N),all=top.reduce((t,x)=>t+x.N,0),out=[];
  for (const {c,N} of top) { const near=out.find(o=>o.part===c.b && len(sub(o.at,c.c))<2.5); if (near) near.share+=N/all; else if (out.length<4) out.push({part:c.b,on:c.a,at:c.c.map(x=>+x.toFixed(1)),n:c.n.map(x=>+x.toFixed(2)),share:N/all}); }
  return out.filter(o=>o.share>.08).map(o=>({...o,share:+o.share.toFixed(2)}));
}

// ---- Finger places ----
function hits(s,o,d,far) {
  for (let i=0;i<s.f.length;i++) {
    const [a,b,c]=s.f[i],A=s.v[a],e1=sub(s.v[b],A),e2=sub(s.v[c],A),p=cross(d,e2),q=dot(e1,p); if (Math.abs(q)<1e-9) continue;
    const t=sub(o,A),u=dot(t,p)/q; if (u<0||u>1) continue; const r=cross(t,e1),v=dot(d,r)/q; if (v<0||u+v>1) continue; const k=dot(e2,r)/q; if (k>1e-3 && k<far) return true;
  }
  return false;
}
// Middles of faces that look back along the move, and the top, where a finger fits.
function guess(body,name,S,now,world) {
  const s=S[name],pose=now[name],speed=p=>add(body.v,cross(body.w,sub(p,body.o))),groups=new Map();
  for (let i=0;i<s.f.length;i++) {
    const [a,b,c]=s.f[i].map(k=>put(pose,s.v[k])),n=mul(pose.m,s.n[i]),m=[0,1,2].map(k=>(a[k]+b[k]+c[k])/3),k=n.map(x=>Math.round(x*12)).join()+"|"+Math.round(dot(n,a)*2);
    const g=groups.get(k)||groups.set(k,{n,area:0,m:[0,0,0]}).get(k); g.area+=s.n[i][3]; for (let j=0;j<3;j++) g.m[j]+=s.n[i][3]*m[j];
  }
  const others=world.filter(n=>now[n]),clear=(p,n)=>{ const o=add(p,n,.3); const free=(q,d,far)=>others.every(x=>{ const P=now[x],r=flip(P.m); return !hits(S[x],mul(r,sub(q,P.t)),mul(r,d),far); }); if (!free(o,n,9)) return false; const q=add(p,n,6); return [[0,0,1],[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],n].some(d=>free(q,d,400)); };
  // Nobody turns a part by pushing beside its axle, so slow places do not count.
  const turns=len(body.w)>1e-9,rim=turns?s.v.map(p=>put(pose,p)).reduce((b,p)=>{ const l=len(speed(p)); return l>b.l?{l,p}:b; },{l:0,p:null}):{l:0},slow=turns?.35*rim.l:1e-9;
  const back=[],top=[]; for (const g of groups.values()) { g.m=g.m.map(x=>x/g.area); if (g.area<12) continue; const v=speed(g.m),l=len(v); if (l>slow && dot(g.n,v)/l<-.5) back.push(g); if (g.n[2]>.9) top.push(g); }
  const out=[],up=unit(speed(put(pose,s.mid)))[2]>.7; if (up) back.length=0;   // A lifted part is held by its top.
  for (const g of back.sort((a,b)=>b.area-a.area)) { if (out.length>=5) break; if (clear(g.m,g.n)) out.push({at:[g.m],kind:"back face"}); }
  top.sort((a,b)=>b.m[2]-a.m[2]||b.area-a.area); for (const g of top.slice(0,4)) if (len(speed(g.m))>slow && clear(g.m,g.n)) { out.push({at:[g.m],kind:"top"}); break; }
  if (!out.length) out.push(turns?{at:[rim.p],kind:"rim"}:{at:[body.c],kind:"middle"});
  return out;
}
function given(grip,name,move,pose) {
  const g=typeof grip==="function"?grip(name,move):Object.entries(grip||{}).find(([k])=>like(name,k))?.[1]; if (!g) return null;
  const A=Array.isArray,num=q=>A(q)&&typeof q[0]==="number",list=!A(g)||num(g)?[g]:g;
  return list.map(p=>{ if (p==="tip" || !A(p)&&p.tip) return {tip:p.tip||true,kind:"tip"}; const at=A(p)?p:p.at; return {at:(num(at)?[at]:at).map(q=>put(pose,q)),press:A(p)?undefined:p.press,kind:"grip"}; });
}

// ---- A whole move ----
// Pose of a part part of the way along a leg, also for poses given as matrices.
function partWay(p,a,b,t) {
  if (!a?.matrix && !b?.matrix) return motion(between({v:[]},a,b).at(t));
  const A=motion(a),B=motion(b),R=times(B.m,flip(A.m)),c=Math.max(-1,Math.min(1,(R[0]+R[4]+R[8]-1)/2)),angle=Math.acos(c);
  const ax=angle>1e-7?unit([R[7]-R[5],R[2]-R[6],R[3]-R[1]]):[0,0,1],r=motion({rotate:angle*t,axis:ax}).m,m=times(r,A.m),o=p.mid,from=put(A,o),to=put(B,o),now=add(from,sub(to,from),t),q=mul(m,o); return {m,t:sub(now,q)};
}
function study(S,everyone,now,next,m,o) {
  const moving=everyone.filter(n=>now[n]!==false && next[n]!==false && !same(now[n],next[n])),standing=everyone.filter(n=>now[n]!==false && next[n]!==false),out=[];
  if (!moving.length) return out;
  for (const t of o.at) {
    const h=1e-3,at={},bodies=[]; for (const n of standing) at[n]=moving.includes(n)?partWay(S[n],now[n],next[n],t):motion(now[n]);
    for (const n of moving) {
      const A=partWay(S[n],now[n],next[n],t-h),B=partWay(S[n],now[n],next[n],t+h),R=times(B.m,flip(A.m)),w=[(R[7]-R[5])/(4*h),(R[2]-R[6])/(4*h),(R[3]-R[1])/(4*h)],c=put(at[n],S[n].mid),v=sub(put(B,S[n].mid),put(A,S[n].mid)).map(x=>x/(2*h));
      if (len(v)<1e-7 && len(w)<1e-9) continue;
      const twin=bodies.find(b=>len(sub(b.w,w))<1e-6*(1+len(w)) && len(sub(add(b.v,cross(b.w,sub(c,b.o))),v))<1e-5*(1+len(v)));
      if (twin) { twin.names.push(n); continue; }
      bodies.push({names:[n],o:c,c,v,w,size:S[n].reach});
    }
    if (!bodies.length) continue;
    if (Date.now()>o.until && o.seen.n) return out;
    const rows=scene(S,at,bodies,standing,o.clearance+.3); if (rows.length>1500) rows.length=1500;
    const weight=d=>{ const w=new Float64Array(6*bodies.length); bodies.forEach((b,i)=>b.names.forEach(n=>wrench(bodies,i,put(at[n],S[n].mid),d,w,S[n].vol*7.5e-4))); return w; };
    // The finger drives the part that the path names first.
    const order=Object.keys(m.path.find((p,i)=>i && Object.keys(p).length)||{}),lead=order.find(n=>bodies.some(b=>b.names.includes(n)))||bodies[0].names[0];
    const who=o.grip&&bodies.flatMap(b=>b.names).find(n=>given(o.grip,n,m,at[n]))||lead,driver=bodies.findIndex(b=>b.names.includes(who));
    let named=given(o.grip,who,m,at[who]); const rise=unit(bodies[driver].v)[2];
    // Nothing tips straight up. Those moves are made by hand.
    if (named && Math.abs(rise)>.7 && named.every(p=>p.tip===true)) named=null;
    const places=named||guess(bodies[driver],who,S,at,standing);
    for (const place of places) if (Date.now()<o.until || !o.seen.n++) out.push({move:m.id,part:who,t,kind:place.kind,at:place.at?place.at[0].map(x=>+x.toFixed(1)):null,named:!!named,bodies:bodies.length,contacts:rows.length,...judge(bodies,driver,rows,place,weight,o.design)});
  }
  return out;
}
// Different moves worth a look: the solution first, then whatever else is legal on the way.
function collect(rig,everyone,S,limit,only) {
  const out=new Map(),kind=(s,m)=>{ const p={...rig.pose(s),...(m.path[0]||{})}; let k=""; for (const q of m.path.slice(1,m.dense?3:9)) for (const n of Object.keys(q)) { const a=p[n],b=q[n]; if (b===false||a===false||same(a,b)) continue; const A=motion(a),B=motion(b),c=put(A,S[n].mid),d=sub(put(B,S[n].mid),c),r=times(B.m,flip(A.m)); k+=Math.round(S[n].vol)+":"+S[n].f.length+":"+[...d.map(x=>Math.round(x)),Math.round(2*(r[0]+r[4]+r[8])),Math.round(c[2])].join()+";"; } return k||m.id; };
  const take=(s,list)=>{ for (const m of list) { if (only && !String(m.id).startsWith(only)) continue; const k=kind(s,m),g=out.get(k)||out.set(k,[]).get(k); if (g.length<2 && !g.some(x=>x.m.id===m.id)) g.push({s,m}); } };
  let s=rig.start; const states=[s]; for (const id of rig.solution||[]) { const m=rig.moves(s).find(m=>m.id===id); if (!m) break; take(s,[m]); s=m.to; states.push(s); if (states.length>80) break; }
  for (const q of states.filter((_,i)=>i%Math.ceil(states.length/24)===0)) take(q,rig.moves(q));
  const groups=[...out.values()]; return [...groups.map(g=>g[0]),...groups.flatMap(g=>g.slice(1))].slice(0,limit);
}
function friction(raw,rig,{moves=24,seconds=Infinity,only=null,design=.5,clearance=.4,at=[.03,.5,.97],grip=rig.grip}={}) {
  const parts=raw.map(globalThis.PuzzleCheck.world),S=Object.fromEntries(parts.map(p=>[p.name,shape(p)])),everyone=parts.map(p=>p.name),rows=[],from=Date.now(),found=collect(rig,everyone,S,moves,only); const seen={n:0}; let looked=0;
  for (const {s,m} of found) {
    if (Date.now()-from>seconds*1e3) break; looked++;
    let now={...Object.fromEntries(everyone.map(n=>[n,null])),...rig.pose(s),...(m.path[0]||{})}; const legs=[]; for (const q of m.path.slice(1)) { const next={...now,...q}; legs.push([now,next]); now=next; }
    const pick=legs.length>5?legs.filter((_,i)=>i%Math.ceil(legs.length/5)===0):legs,when=legs.length>3?[.5]:at;
    for (const [a,b] of pick) rows.push(...study(S,everyone,a,b,m,{at:when,clearance,design,grip,until:from+seconds*1e3,seen}));
  }
  // One line per move: its weakest and its best finger place, each at its weakest moment.
  const byMove=new Map(); for (const r of rows) (byMove.get(r.move)||byMove.set(r.move,[]).get(r.move)).push(r);
  const list=[...byMove].map(([move,all])=>{
    const places=new Map(); let i=0,lastT=null; for (const r of all) { if (r.t!==lastT) { i=0; lastT=r.t; } const k=r.named?"g"+i++:r.kind+(i++); const q=places.get(k); if (!q || (r.critical??9)<(q.critical??9)) places.set(k,{...r,loose:(q?.loose||0)+(r.free>.02)}); }
    const p=[...places.values()].sort((a,b)=>(a.critical??9)-(b.critical??9)),worst=p[0],best=p[p.length-1];
    return {move,part:worst.part,named:worst.named,worst,best,all:p};
  }).sort((a,b)=>(a.worst.critical??9)-(b.worst.critical??9));
  const weakest=list[0]||null; return {ok:!list.some(l=>l.named && l.all.some(w=>!w.unsure && w.critical!==null && w.critical<design)),named:list.some(l=>l.named),design,looked,left:found.length-looked,weakest,list,rows};
}
const shown=x=>x===null||x===undefined?"--":x===Infinity||x>=3?"never":x.toFixed(2);
function table(r,{most=14,all=false}={}) {
  const lines=[["move","part","finger at","locks at","best place","holds from","push at "+r.design,"held by"]];
  const row=(l,w,b)=>lines.push([String(l.move).slice(0,22),w.part.slice(0,16),w.kind==="tip"?"tipped":w.kind+" "+w.at.map(x=>x.toFixed(0)).join(","),w.critical===null?"tip "+(w.tip??"over 90"):w.hand?"loose":shown(w.critical)+(w.topples?" topples":"")+(w.unsure?" ?":""),b?shown(b.critical):"",shown(w.holds),w.push===null?(w.tip?"tip "+w.tip+" deg":"stays"):w.push===Infinity?"stuck":w.push.toFixed(1)+" x",w.by.slice(0,3).map(h=>h.part+" "+h.at.map(x=>x.toFixed(0)).join(",")).join(" + ")||"nothing"]);
  for (const l of r.list.slice(0,all?999:most)) if (all) l.all.forEach(w=>row(l,w)); else row(l,l.worst,l.best);
  const wide=lines[0].map((_,i)=>Math.max(...lines.map(x=>x[i].length))); return lines.map(x=>x.map((t,i)=>i===x.length-1?t:t.padEnd(wide[i])).join("  ")).join("\n");
}
// One line for check.js: [mark, text].
function summary(r) {
  if (!r.weakest) return ["note","friction: no moves to look at"];
  // Once the rig names finger places, only those moves are judged.
  const mine=r.list.filter(l=>!r.named||l.named),l=mine.find(l=>l.worst.critical!==null),tips=mine.flatMap(l=>l.all).filter(w=>w.kind==="tip" && w.tip),tip=tips.length?Math.max(...tips.map(w=>w.tip)):0;
  const w=l?.worst,t="friction, "+r.looked+" kinds of move"+(l?": weakest move "+l.move+" locks at "+shown(w.critical)+(w.topples?" (tips over)":"")+(w.unsure?" (unsure)":"")+" when pushed at "+(w.kind==="tip"?"a tip":w.kind+" "+w.at.map(x=>x.toFixed(0)).join(","))+", best place "+shown(l.best.critical):"")+(tip?(l?". ":": ")+"Tipped parts slide from "+tip+" degrees at most":"");
  return r.named?[!r.ok?"NO ":w?.unsure && w.critical<r.design?"note":"yes",t]:["note",t+" (rig.grip names no finger place)"];
}
module.exports={friction,table,summary,furthest,solver,shown};
if (require.main===module) {
  const a=args(process.argv.slice(2)),{result}=load(a.folder,a),rig=rigOf(result); if (!rig) { console.log("No rig, so there are no moves to look at"); process.exit(0); }
  const t=Date.now(),r=friction(result.parts,rig,{moves:+(a.opt.moves||24),seconds:+(a.opt.seconds||90),only:a.opt.only||null,clearance:result.recipe?.params?.clearance??.4});
  console.log(table(r,{all:!!+(a.opt.all||0)})); const [mark,text]=summary(r); console.log("\n"+mark+"  "+text+"   ("+r.rows.length+" places, "+(Date.now()-t)+" ms)");
  if (a.opt.json) fs.writeFileSync(a.opt.json,JSON.stringify(r,null,1)); process.exitCode=r.ok?0:1;
}
