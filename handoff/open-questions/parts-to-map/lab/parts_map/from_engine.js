// Turn a puzzle of this library into a parts file for the map makers in this folder.
//
//   node lab/parts_map/from_engine.js FOLDER [seed] [--level N] [--size N] [--set k=v] [--shape exact|inner|outer]
//        [--lid 1] [--fixed Tray,Lid] [--glue "Peg 1+Cap 1,Peg 2+Cap 2"] [--drop "Key P"] [--to FILE]
//
// The shapes come from the finished closed meshes, the ones that would be printed. Numbers are micrometres.
//
// --shape exact   Convex pieces. Cut the mesh at the height of every corner. In each layer cut the outline into convex
//                 polygons. A piece is the convex hull of its lower and its upper polygon. Upright walls and 45 degree
//                 chamfers come out exactly, curved outlines stay the polygons of the mesh. Corners are rounded to 1 um.
// --shape inner   Boxes that lie inside the part. --shape outer: boxes that cover it. If every part is replaced by a
//                 smaller one, more motions are possible. If every part is replaced by a bigger one, fewer are. So when
//                 inner and outer give the same answer, the real part gives it too.
// --lid 1         Adds a fixed plate just above all parts. Use it for flat puzzles whose rules forbid lifting.
//
// Every run compares the pieces with the mesh: volume, and inside or outside at random points. The start is the first
// picture of the walkthrough or the start of the rig. The goal is a small region around the last picture, for the parts
// that the rule asks for (--goal NAME,...; default every part that has moved). `expect` holds the length and the number
// of positions that the puzzle's own rule gives.
"use strict";
const fs=require("node:fs"),path=require("node:path");
const root=[process.env.PUZZLE_REPO,path.resolve(__dirname,"../.."),path.join(process.env.HOME||"","work/repo")].find(p=>p && fs.existsSync(path.join(p,"lab/engine/load.js")));
const {load,rigOf,motion}=require(path.join(root,"lab/engine/load.js"));
const U=1000, EPS=1e-6;

// ---------- meshes ----------
const place=(v,{m,t})=>v.map(([x,y,z])=>[m[0]*x+m[1]*y+m[2]*z+t[0],m[3]*x+m[4]*y+m[5]*z+t[1],m[6]*x+m[7]*y+m[8]*z+t[2]]);
function volume({v,f}) { let s=0; for (const [i,j,k] of f) { const a=v[i],b=v[j],c=v[k]; s+=a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0]); } return s/6; }
function inside({v,f},p) {            // crossings of a slanted ray
  const d=[.5393710264,.3178264915,.7797820417]; let n=0;
  for (const t of f) { const [a,b,c]=t.map(i=>v[i].map((x,k)=>x-p[k])), x=(q,r)=>[q[1]*r[2]-q[2]*r[1],q[2]*r[0]-q[0]*r[2],q[0]*r[1]-q[1]*r[0]],dot=(q,r)=>q[0]*r[0]+q[1]*r[1]+q[2]*r[2];
    const u=dot(d,x(b,c)),w=dot(d,x(c,a)),s=dot(d,x(a,b)); if (!(u>0&&w>0&&s>0||u<0&&w<0&&s<0)) continue;
    if ((u*dot(a,d)+w*dot(b,d)+s*dot(c,d))/(u+w+s)>0) n+=u>0?1:-1; }
  return n>0;
}
const kind=({v,f})=>{ let box=true,upright=true;
  for (const t of f) { const [a,b,c]=t.map(i=>v[i]),u=b.map((x,k)=>x-a[k]),w=c.map((x,k)=>x-a[k]),n=[u[1]*w[2]-u[2]*w[1],u[2]*w[0]-u[0]*w[2],u[0]*w[1]-u[1]*w[0]].map(Math.abs),L=Math.hypot(...n); const zero=n.map(x=>x<1e-4*L); if (zero.filter(Boolean).length<2) { box=false; if (!zero[2]&&(!zero[0]||!zero[1])) upright=false; } }
  return box?"boxes":upright?"prisms":"general"; };

// ---------- exact convex pieces ----------
// Outline of one layer. Every crossing edge of the mesh gives a corner that runs from its low to its high place.
function section({v,f},z0,z1) {
  const z=(z0+z1)/2,next=new Map(),at=new Map(),key=(a,b)=>a<b?a+"_"+b:b+"_"+a;
  const on=(a,b,h)=>{ const s=(h-v[a][2])/(v[b][2]-v[a][2]); return [v[a][0]+s*(v[b][0]-v[a][0]),v[a][1]+s*(v[b][1]-v[a][1])]; };
  for (const q of f) { const up=q.map(i=>v[i][2]>z); if (up[0]===up[1]&&up[1]===up[2]) continue;
    let from,to; for (let i=0;i<3;i++) { const a=q[i],b=q[(i+1)%3]; if (up[i]===up[(i+1)%3]) continue; const k=key(a,b); if (!at.has(k)) at.set(k,{m:on(a,b,z),lo:on(a,b,z0),hi:on(a,b,z1)}); if (up[i]) from=k; else to=k; }
    if (next.has(from)) throw Error("A layer outline branches"); next.set(from,to); }
  const loops=[]; while (next.size) { const loop=[]; let k=next.keys().next().value; while (next.has(k)) { loop.push(at.get(k)); const n=next.get(k); next.delete(k); k=n; } loops.push(loop); }
  return loops.map(tidy).filter(l=>l.length>2);
}
const turn=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]), dist=(a,b)=>Math.hypot(a[0]-b[0],a[1]-b[1]);
function tidy(l) {                    // drop corners that are straight at every height
  const flat=(a,b,c)=>Math.abs(turn(a,b,c))<=2e-4*Math.max(dist(a,c),1e-3) || dist(a,b)<5e-4;
  for (let i=0;i<l.length&&l.length>3;) { const a=l[(i+l.length-1)%l.length],b=l[i],c=l[(i+1)%l.length]; if (["m","lo","hi"].every(k=>flat(a[k],b[k],c[k]))) { l.splice(i,1); i=Math.max(0,i-1); } else i++; }
  return l;
}
const area=l=>{ let s=0; l.forEach((p,i)=>{ const q=l[(i+1)%l.length]; s+=p.m[0]*q.m[1]-p.m[1]*q.m[0]; }); return s/2; };
function inLoop(p,l) { let c=false; l.forEach((a,i)=>{ const A=a.m,B=l[(i+1)%l.length].m; if (A[1]>p[1]!==B[1]>p[1] && p[0]<A[0]+(p[1]-A[1])/(B[1]-A[1])*(B[0]-A[0])) c=!c; }); return c; }
function convexParts(loops) {         // ears, then glue neighbours while the corners stay convex
  const outer=loops.filter(l=>area(l)>0),holes=loops.filter(l=>area(l)<0),out=[];
  for (const o of outer) {
    let mine=holes.filter(h=>inLoop(h[0].m,o) && !outer.some(q=>q!==o && area(q)<area(o) && inLoop(h[0].m,q)));
    let ring=[...o]; mine=mine.sort((a,b)=>Math.max(...b.map(p=>p.m[0]))-Math.max(...a.map(p=>p.m[0])));
    for (const h of mine) {           // bridge from the right end of the hole to a corner that sees it
      let i=0; h.forEach((p,k)=>{ if (p.m[0]>h[i].m[0]) i=k; }); const P=h[i].m; let best=-1,far=Infinity;
      const all=[ring,...mine.filter(q=>q!==h)];
      const sees=j=>{ const Q=ring[j].m; for (const l of [ring,...mine]) for (let k=0;k<l.length;k++) { const A=l[k].m,B=l[(k+1)%l.length].m; if (A===P||B===P||A===Q||B===Q) continue;
        const a=turn(P,Q,A),b=turn(P,Q,B),c=turn(A,B,P),d=turn(A,B,Q); if (a*b<=0&&c*d<=0&&!(a===0&&b===0&&(dist(A,P)+dist(A,Q)>dist(P,Q)+1e-9&&dist(B,P)+dist(B,Q)>dist(P,Q)+1e-9))) return false; }
        const n=ring.length,A=ring[(j+n-1)%n].m,B=ring[(j+1)%n].m,inn=turn(A,Q,B)>0?turn(A,Q,P)>0&&turn(Q,B,P)>0:turn(A,Q,P)>0||turn(Q,B,P)>0; return inn; };
      ring.forEach((q,j)=>{ const d=dist(q.m,P); if (d<far && sees(j)) { far=d; best=j; } });
      if (best<0) throw Error("No bridge to a hole"); void all;
      ring=[...ring.slice(0,best+1),...h.slice(i),...h.slice(0,i+1),...ring.slice(best)];
    }
    const tri=[]; let r=ring.map((p,i)=>i);
    const P=i=>ring[i].m;
    while (r.length>3) { let done=false,pick=-1,worst=-1;
      for (let i=0;i<r.length;i++) { const a=r[(i+r.length-1)%r.length],b=r[i],c=r[(i+1)%r.length]; const t=turn(P(a),P(b),P(c)); if (t<=1e-12) continue;
        if (r.some(q=>q!==a&&q!==b&&q!==c&&P(q)!==P(a)&&P(q)!==P(b)&&P(q)!==P(c)&&turn(P(a),P(b),P(q))>=-1e-12&&turn(P(b),P(c),P(q))>=-1e-12&&turn(P(c),P(a),P(q))>=-1e-12)) continue;
        const fat=t/Math.max(dist(P(a),P(b)),dist(P(b),P(c)),dist(P(a),P(c)))**2; if (fat>worst) { worst=fat; pick=i; } }
      if (pick>=0) { tri.push([r[(pick+r.length-1)%r.length],r[pick],r[(pick+1)%r.length]]); r.splice(pick,1); done=true; }
      if (!done) { let i=r.findIndex((b,i)=>Math.abs(turn(P(r[(i+r.length-1)%r.length]),P(b),P(r[(i+1)%r.length])))<=1e-9); if (i<0) throw Error("No ear"); r.splice(i,1); } }
    tri.push(r);
    // merge over shared diagonals
    const id=new Map(),num=ring.map(p=>{ const k=p.m.join(); if (!id.has(k)) id.set(k,id.size); return id.get(k); }),pt=[]; ring.forEach((p,i)=>pt[num[i]]=p);
    let polys=tri.map(t=>t.map(i=>num[i])).filter(t=>new Set(t).size>2);
    const ok=l=>["m","lo","hi"].every(k=>l.every((b,i)=>turn(pt[l[(i+l.length-1)%l.length]][k],pt[b][k],pt[l[(i+1)%l.length]][k])>=-1e-7));
    for (let again=true;again;) { again=false;
      const edge=new Map(); polys.forEach((p,i)=>p.forEach((a,k)=>edge.set(a+"_"+p[(k+1)%p.length],[i,k])));
      const cand=[]; for (const [e,[i,k]] of edge) { const [a,b]=e.split("_"),o=edge.get(b+"_"+a); if (o && i<o[0]) cand.push([dist(pt[a].m,pt[b].m),i,k,o[0],o[1]]); }
      cand.sort((a,b)=>b[0]-a[0]); const used=new Set();
      for (const [,i,k,j,l] of cand) { if (used.has(i)||used.has(j)) continue; const p=polys[i],q=polys[j],n=[...p.slice(k+1),...p.slice(0,k+1)],m=[...q.slice(l+1),...q.slice(0,l+1)]; // n: b..a , m: a..b
        const both=[...n,...m.slice(1,-1)]; if (new Set(both).size===both.length && ok(both)) { polys[i]=both; polys[j]=null; used.add(i); used.add(j); again=true; } }
      polys=polys.filter(Boolean); }
    out.push(...polys.map(p=>p.map(i=>pt[i])));
  }
  return out;
}
function levels(v) { const z=[...new Set(v.map(p=>Math.round(p[2]*1e5)/1e5))].sort((a,b)=>a-b),out=[]; for (const q of z) if (!out.length||q-out[out.length-1]>6e-4) out.push(q); return out; }
const R=x=>Math.round(x*U);
function exact(mesh) {
  const z=levels(mesh.v),open=new Map(),done=[];
  for (let i=0;i+1<z.length;i++) { const now=new Map();
    for (const p of convexParts(section(mesh,z[i]+1e-7,z[i+1]-1e-7))) {
      const lo=p.map(q=>[R(q.lo[0]),R(q.lo[1])]),hi=p.map(q=>[R(q.hi[0]),R(q.hi[1])]),same=lo.every((q,k)=>q[0]===hi[k][0]&&q[1]===hi[k][1]);
      if (same) { const k=[...lo].sort((a,b)=>a[0]-b[0]||a[1]-b[1]).join(";"); const old=open.get(k); if (old) { old.z1=R(z[i+1]); now.set(k,old); } else { const s={lo,hi,z0:R(z[i]),z1:R(z[i+1])}; now.set(k,s); done.push(s); } }
      else done.push({lo,hi,z0:R(z[i]),z1:R(z[i+1])}); }
    open.clear(); for (const [k,s] of now) open.set(k,s); }
  const uniq=l=>{ const s=new Map(l.map(p=>[p.join(),p])); return [...s.values()]; };
  const flat=l=>{ let s=0; l.forEach((p,i)=>{ const q=l[(i+1)%l.length]; s+=p[0]*q[1]-p[1]*q[0]; }); return s/2; };
  exact.volume=done.reduce((v,s)=>{ const mid=s.lo.map((p,i)=>[(p[0]+s.hi[i][0])/2,(p[1]+s.hi[i][1])/2]); return v+(flat(s.lo)+4*flat(mid)+flat(s.hi))/6*(s.z1-s.z0)/1e9; },0);
  return done.filter(s=>s.z1>s.z0).map(s=>uniq([...s.lo.map(p=>[...p,s.z0]),...s.hi.map(p=>[...p,s.z1])])).filter(p=>p.length>3);
}

// ---------- boxes inside or around ----------
function grid(mesh) {                 // useful cuts: ends of long edges that run along an axis
  const cut=[new Map(),new Map(),new Map()],add=(k,x,w)=>{ const r=Math.round(x*U); cut[k].set(r,(cut[k].get(r)||0)+w); };
  for (const t of mesh.f) for (let i=0;i<3;i++) { const a=mesh.v[t[i]],b=mesh.v[t[(i+1)%3]],d=a.map((x,k)=>Math.abs(x-b[k])),k=d.indexOf(Math.max(...d)); if (d[(k+1)%3]<1e-4&&d[(k+2)%3]<1e-4) { add((k+1)%3,a[(k+1)%3],d[k]); add((k+2)%3,a[(k+2)%3],d[k]); } }
  for (let k=0;k<3;k++) { const w=mesh.v.map(p=>p[k]); let lo=Infinity,hi=-Infinity; for (const x of w) { lo=Math.min(lo,x); hi=Math.max(hi,x); } add(k,lo,1e9); add(k,hi,1e9); }
  return cut.map(m=>{ const s=[...m].filter(([,w])=>w>.9).sort((a,b)=>a[0]-b[0]).map(e=>e[0]),out=[]; for (const x of s) if (!out.length||x-out[out.length-1]>1) out.push(x); return out; });
}
function meets(T,lo,hi) {             // does a triangle meet the open box? separating axes
  const c=lo.map((x,k)=>(x+hi[k])/2),h=lo.map((x,k)=>(hi[k]-x)/2-.6),t=T.map(p=>p.map((x,k)=>x-c[k])); if (h.some(x=>x<=0)) return false;
  const cut=n=>{ const r=h[0]*Math.abs(n[0])+h[1]*Math.abs(n[1])+h[2]*Math.abs(n[2]),s=t.map(p=>p[0]*n[0]+p[1]*n[1]+p[2]*n[2]); return Math.min(...s)>=r||Math.max(...s)<=-r; };
  for (let k=0;k<3;k++) { const n=[0,0,0]; n[k]=1; if (cut(n)) return false; }
  const e=[0,1,2].map(i=>t[(i+1)%3].map((x,k)=>x-t[i][k])),x=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
  if (cut(x(e[0],e[1]))) return false;
  for (const a of e) for (let k=0;k<3;k++) { const n=[0,0,0]; n[k]=1; const q=x(a,n); if (Math.hypot(...q)>1e-9&&cut(q)) return false; }
  return true;
}
function boxes(mesh,outer) {
  const c=grid(mesh),n=c.map(l=>l.length-1),cell=new Int8Array(n[0]*n[1]*n[2]),at=(i,j,k)=>(i*n[1]+j)*n[2]+k;
  const find=(l,x)=>{ let a=0,b=l.length-1; while (b-a>1) { const m=(a+b)>>1; if (l[m]<=x) a=m; else b=m; } return a; };
  for (const f of mesh.f) { const T=f.map(i=>mesh.v[i].map(x=>x*U)),lo=[0,1,2].map(k=>find(c[k],Math.min(...T.map(p=>p[k]))-1)),hi=[0,1,2].map(k=>Math.min(n[k]-1,find(c[k],Math.max(...T.map(p=>p[k]))+1)));
    for (let i=lo[0];i<=hi[0];i++) for (let j=lo[1];j<=hi[1];j++) for (let k=lo[2];k<=hi[2];k++) if (!cell[at(i,j,k)] && meets(T,[c[0][i],c[1][j],c[2][k]],[c[0][i+1],c[1][j+1],c[2][k+1]])) cell[at(i,j,k)]=2; }
  const full=new Uint8Array(cell.length); let crossed=0;
  for (let i=0;i<n[0];i++) for (let j=0;j<n[1];j++) for (let k=0;k<n[2];k++) { const q=at(i,j,k); if (cell[q]===2) { crossed++; full[q]=outer?1:0; } else full[q]=inside(mesh,[(c[0][i]+c[0][i+1])/2/U+1e-5,(c[1][j]+c[1][j+1])/2/U+2e-5,(c[2][k]+c[2][k+1])/2/U+3e-5])?1:0; }
  let filled=0; for (let i=0;i<n[0];i++) for (let j=0;j<n[1];j++) for (let k=0;k<n[2];k++) if (full[at(i,j,k)]) filled+=(c[0][i+1]-c[0][i])*(c[1][j+1]-c[1][j])*(c[2][k+1]-c[2][k])/1e9;
  boxes.volume=filled;
  return {crossed,boxes:cover(full,n,at).map(b=>[c[0][b[0]],c[1][b[1]],c[2][b[2]],c[0][b[3]],c[1][b[4]],c[2][b[5]]])};
}
function cover(full,n,at) {           // few boxes, they may overlap: grow a largest box from every open cell
  const left=Uint8Array.from(full),out=[],orders=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  const all=(a,b,F)=>{ for (let i=a[0];i<b[0];i++) for (let j=a[1];j<b[1];j++) for (let k=a[2];k<b[2];k++) if (!F(at(i,j,k))) return false; return true; };
  const cells=[]; for (let i=0;i<n[0];i++) for (let j=0;j<n[1];j++) for (let k=0;k<n[2];k++) if (full[at(i,j,k)]) cells.push([i,j,k]);
  const cand=new Map(),step=Math.max(1,Math.floor(cells.length/4000));
  const grow=c=>{ for (const o of orders) { const a=[...c],b=c.map(x=>x+1); for (const k of o) { for (;;) { if (b[k]===n[k]) break; const p=[...a],q=[...b]; p[k]=b[k]; q[k]=b[k]+1; if (!all(p,q,i=>full[i])) break; b[k]++; } for (;;) { if (!a[k]) break; const p=[...a],q=[...b]; q[k]=a[k]; p[k]=a[k]-1; if (!all(p,q,i=>full[i])) break; a[k]--; } } cand.set([...a,...b].join(),[...a,...b]); } };
  cells.forEach((c,i)=>{ if (i%step===0) grow(c); });
  const gain=b=>{ let s=0; for (let i=b[0];i<b[3];i++) for (let j=b[1];j<b[4];j++) for (let k=b[2];k<b[5];k++) s+=left[at(i,j,k)]; return s; };
  let open=cells.length,list=[...cand.values()].map(b=>[gain(b),b]).sort((a,b)=>b[0]-a[0]);
  while (open) { if (!list.length) { const c=cells.find(c=>left[at(...c)]); cand.clear(); grow(c); list=[...cand.values()].map(b=>[gain(b),b]).sort((a,b)=>b[0]-a[0]); }
    let best=null; while (list.length) { const g=gain(list[0][1]); if (g===list[0][0]) { best=list.shift(); break; } list[0][0]=g; if (!g) { list.shift(); continue; } let i=0; while (i+1<list.length&&list[i+1][0]>g) { [list[i],list[i+1]]=[list[i+1],list[i]]; i++; } }
    if (!best||!best[0]) { list=[]; continue; } const b=best[1]; for (let i=b[0];i<b[3];i++) for (let j=b[1];j<b[4];j++) for (let k=b[2];k<b[5];k++) { const q=at(i,j,k); if (left[q]) { left[q]=0; open--; } } out.push(b); }
  return out;
}

// ---------- checks ----------
function hull(points) {               // planes of a small convex hull, in micrometres
  const P=points,planes=[],seen=new Set();
  for (let i=0;i<P.length;i++) for (let j=i+1;j<P.length;j++) for (let k=j+1;k<P.length;k++) { const u=P[j].map((x,q)=>x-P[i][q]),w=P[k].map((x,q)=>x-P[i][q]); let n=[u[1]*w[2]-u[2]*w[1],u[2]*w[0]-u[0]*w[2],u[0]*w[1]-u[1]*w[0]]; const L=Math.hypot(...n); if (L<1e-6) continue; n=n.map(x=>x/L); let d=n[0]*P[i][0]+n[1]*P[i][1]+n[2]*P[i][2],hi=0,lo=0; for (const p of P) { const s=n[0]*p[0]+n[1]*p[1]+n[2]*p[2]-d; hi=Math.max(hi,s); lo=Math.min(lo,s); }
    if (hi>.01&&lo<-.01) continue; if (hi>.01) { n=n.map(x=>-x); d=-d; } const key=n.map(x=>x.toFixed(5)).join()+d.toFixed(1); if (!seen.has(key)) { seen.add(key); planes.push([...n,d]); } }
  return planes;
}
function compare(mesh,part,shape,tries=1500) {
  const V=volume(mesh),b=[0,1,2].map(k=>{ let lo=Infinity,hi=-Infinity; for (const p of mesh.v) { lo=Math.min(lo,p[k]); hi=Math.max(hi,p[k]); } return [lo,hi]; });
  let seed=7; const rnd=()=>(seed=(seed*48271)%2147483647)/2147483647;
  const H=part.pieces?part.pieces.map(hull):null,test=H?p=>H.some(h=>h.every(q=>q[0]*p[0]+q[1]*p[1]+q[2]*p[2]<=q[3]+1e-6)):p=>part.boxes.some(q=>p.every((x,k)=>q[k]<=x&&x<=q[k+3]));
  const near=p=>{ for (const e of [[2,0,0],[-2,0,0],[0,2,0],[0,-2,0],[0,0,2],[0,0,-2]]) { const q=p.map((x,k)=>(x+e[k])/U); if (inside(mesh,q)!==inside(mesh,p.map(x=>x/U))) return true; } return false; };
  let wrong=0,extra=0,missing=0;
  for (let i=0;i<tries;i++) { const p=b.map(([lo,hi])=>(lo+rnd()*(hi-lo))*U),a=inside(mesh,p.map(x=>x/U)),c=test(p); if (a===c) continue; if (near(p)) continue; if (c) extra++; else missing++; if (shape==="exact"||shape==="inner"&&c||shape==="outer"&&a) wrong++; }
  return {mesh_mm3:+V.toFixed(2),tries,wrong,extra,missing};
}

// ---------- the puzzle ----------
function rigGraph(rig,limit=20000) {  // places and links of the puzzle's own rule
  const key=JSON.stringify,seen=new Map([[key(rig.start),0]]),list=[rig.start]; let links=0,shortest=rig.won(rig.start)?0:null;
  for (let q=0;q<list.length&&list.length<=limit;q++) for (const m of rig.moves(list[q])) { links++; const k=key(m.to); if (seen.has(k)) continue; const d=seen.get(key(list[q]))+1; seen.set(k,d); list.push(m.to); if (shortest===null&&rig.won(m.to)) shortest=d; }
  return {positions:list.length,links,shortest,complete:list.length<=limit,list};
}
function main() {
  const plain=[],o={},set={}; const a=process.argv.slice(2);
  for (let i=0;i<a.length;i++) if (a[i].startsWith("--")) { const k=a[i].slice(2),v=a[++i]; if (k==="set") { const [x,y]=v.split("="); set[x]=y!==""&&!isNaN(y)?+y:y; } else o[k]=v; } else plain.push(a[i]);
  if (!plain.length) { console.error("Name a puzzle folder or website id"); process.exit(2); }
  const folder=fs.existsSync(path.join(root,plain[0]))?path.join(root,plain[0]):plain[0],shape=o.shape||"exact",seed=+(plain[1]??42),level=+(o.level??1),size=+(o.size??1);
  const {id,result}=load(folder,{seed,level,size,set}),rig=rigOf(result),G=PuzzleGeometry;
  const shown=result.parts.map(p=>({name:p.name,v:G.assemble(p).v,f:p.f})),walk=result.walkthrough,find=(s,n)=>s.parts.find(p=>p.name===n);
  // where every part is at the start and at the end, as rigid motions of the shown place
  const still={m:[1,0,0,0,1,0,0,0,1],t:[0,0,0]},from={},to={}; let graph=null,ends=null;
  if (rig) { const win=(()=>{ let s=rig.start; for (const q of rig.solution) s=rig.moves(s).find(m=>m.id===q).to; return s; })(),P=rig.pose(rig.start),Q=rig.pose(win);
    for (const p of shown) { from[p.name]=P[p.name]===false?null:motion(P[p.name]); to[p.name]=Q[p.name]===false?null:motion(Q[p.name]); }
    graph=rigGraph(rig); ends=graph.list.map(s=>rig.pose(s)); }
  else { const first=+(o.step||0),A=walk[first],B=walk[walk.length-1]; for (const p of result.parts) { const s=q=>{ const c=Math.cos(q.rotate-p.rotate),n=Math.sin(q.rotate-p.rotate); if (!!q.invert!==!!p.invert) return null; const m=[c,-n,0,n,c,0,0,0,1],C=p.center; return {m,t:[q.center[0]-c*C[0]+n*C[1],q.center[1]-n*C[0]-c*C[1],q.center[2]-C[2]]}; }; from[p.name]=s(find(A,p.name)); to[p.name]=s(find(B,p.name)); } }
  const drop=new Set((o.drop||"").split(",").filter(Boolean)),glue=(o.glue||"").split(",").filter(Boolean).map(g=>g.split("+"));
  // a part is fixed when it never moves in any place of the rule
  const moves=n=>rig?ends.some(P=>{ const q=motion(P[n]||null),s=from[n]; return P[n]===false||s&&(q.m.some((x,i)=>Math.abs(x-s.m[i])>1e-6)||q.t.some((x,i)=>Math.abs(x-s.t[i])>1e-6)); }):walk.some(s=>{ const q=find(s,n),p=find(walk[0],n); return q.center.some((x,i)=>Math.abs(x-p.center[i])>1e-6); });
  const fixed=new Set(o.fixed?o.fixed.split(","):rig?shown.filter(p=>!moves(p.name)).map(p=>p.name):[shown[0].name]);
  const file={name:o.name||[id,seed,"l"+level,"s"+size].join("_")+(shape==="exact"?"":"_"+shape),unit:"um",note:"",parts:[],start:{},goal:null,expect:{}},report=[]; let top=-Infinity,box=[Infinity,Infinity,-Infinity,-Infinity];
  const made=new Map(),kinds={};
  for (const p of shown) { if (drop.has(p.name)||!from[p.name]) continue;
    const mesh={v:place(p.v,from[p.name]),f:p.f},k=kind(mesh); kinds[k]=(kinds[k]||0)+1;
    for (const q of mesh.v) { top=Math.max(top,q[2]); box=[Math.min(box[0],q[0]),Math.min(box[1],q[1]),Math.max(box[2],q[0]),Math.max(box[3],q[1])]; }
    const part={name:p.name}; if (fixed.has(p.name)) part.fixed=true;
    if (shape==="exact") part.pieces=exact(mesh); else part.boxes=boxes(mesh,shape==="outer").boxes;
    report.push({part:p.name,kind:k,volume:+(shape==="exact"?exact.volume:boxes.volume).toFixed(2),pieces:(part.pieces||part.boxes).length,...compare(mesh,part,shape)});
    made.set(p.name,part); }
  for (const g of glue) { const [h,...rest]=g; for (const n of rest) { const a=made.get(h),b=made.get(n); for (const k of ["pieces","boxes"]) if (a[k]) a[k].push(...b[k]); made.delete(n); } }
  file.parts=[...made.values()];
  if (o.lid) { const z=Math.ceil(top*U)+50,m=5000; file.parts.push({name:"Ceiling",fixed:true,boxes:[[R(box[0])-m,R(box[1])-m,z,R(box[2])+m,R(box[3])+m,z+2000]]}); }
  for (const p of file.parts) if (!p.fixed) file.start[p.name]=[0,0,0];
  // goal: near the last picture, for the named parts or for all that moved
  const wanted=o.goal?o.goal.split(","):file.parts.filter(p=>!p.fixed&&to[p.name]&&to[p.name].t.some((x,i)=>Math.abs(x-from[p.name].t[i])>1e-3)).map(p=>p.name),near=+(o.near||1)*U,region={};
  if (o.out) file.goal={out:o.out.split(",")};
  else { for (const n of wanted) { const d=to[n].t.map((x,i)=>R(x-from[n].t[i])); region[n]=[d.map(x=>x-near),d.map(x=>x+near)]; } file.goal={in:region}; }
  file.expect={mode:o.mode||"slide",solvable:true,rule_moves:graph?graph.shortest:result.metric[0],rule_unit:result.metric[1],...(graph?{rule_positions:graph.positions,rule_links:graph.links,rule_graph_complete:graph.complete}:{}),source:"the puzzle's own solver, "+(folder.startsWith(root)?path.relative(root,folder):"website puzzle "+folder)+" seed "+seed+" level "+level+" size "+size};
  file.note="From lab/engine/load.js. Faces of the meshes: "+Object.entries(kinds).map(([k,n])=>n+" "+k).join(", ")+". Shape "+shape+(o.lid?". A ceiling stops lifting.":".")+" Gap setting "+(result.recipe.params.gap??result.recipe.params.clearance??"?")+" mm.";
  const bad=report.reduce((s,r)=>s+r.wrong+(shape==="exact"&&Math.abs(r.volume-r.mesh_mm3)>.002*r.mesh_mm3||shape==="inner"&&r.volume>1.001*r.mesh_mm3||shape==="outer"&&r.volume<.999*r.mesh_mm3?1000:0),0);
  const text=JSON.stringify(file).replace(/\{"name"/g,'\n{"name"').replace(/,"start"/,',\n"start"').replace(/,"goal"/,',\n"goal"').replace(/,"expect"/,',\n"expect"');
  if (o.to) fs.writeFileSync(o.to,text+"\n"); else console.log(text);
  for (const r of report) console.error(r.part.padEnd(16),r.kind.padEnd(8),String(r.pieces).padStart(4),"pieces",r.volume,"mm3, mesh",r.mesh_mm3,"mm3, points wrong",r.wrong,"extra",r.extra,"missing",r.missing,"of",r.tries);
  console.error(file.name+": "+file.parts.filter(p=>!p.fixed).length+" loose, "+file.parts.filter(p=>p.fixed).length+" fixed, points wrong in all: "+bad+", rule "+JSON.stringify(file.expect));
  if (bad) process.exitCode=1;
}
if (require.main===module) main();
module.exports={exact,boxes,convexParts,section,compare,volume,inside,hull};
