// What a tray can do, worked out exactly from the shapes of its parts.
//
//   exact(plan,{slack,without}) -> {rooms, docks:[...], off:[...]}
//
// The bar moves along the tray (x) and up and down (h), every slider across it
// (t). For a fixed x and h the sliders do not touch each other, so the free
// values of each t are a few separate intervals. They only change where the edge
// of one box passes the edge of another. Between those values of x and h nothing
// changes. So the space falls into finitely many cells, and joining
// neighbouring cells gives all motions, not a sample of them.
//
// Every slope is left out and the bar is made thinner by `slack` on each side, on
// top of the gaps in the plan. So the check allows more than the plastic does. A
// slack of 0.4 stands for two parts that both print 0.2 thin. The bar moves
// without turning.
(() => {
  "use strict";
  const inside=(a,b,x)=>a+1e-5<x && x<b-1e-5;
  function cells(values,lo,hi) {
    const v=[...new Set([lo,hi,...values.filter(x=>x>lo&&x<hi)].map(x=>Math.round(x*1e6)/1e6))].sort((a,b)=>a-b),out=[];
    v.forEach((x,i)=>{ out.push(x); if (i+1<v.length) out.push((x+v[i+1])/2); });
    return out;                                     // even entries are edges, odd ones the open cells between
  }
  // Boxes [x0,x1,y0,y1,z0,z1] of a slider, its void rectangles turned into solids.
  function solids(p,i,without) {
    const {low,high,ledges}=PunchcardMesh.voids(p,i),{depth}=p.comps[i],{Z}=PunchcardMesh,out=[[p.x0,p.x1,0,depth,0,Z.floor]];
    const fill=(voids,z0,z1)=>{
      const xs=[...new Set([p.x0,p.x1,...voids.flatMap(r=>[r[0],r[2]])])].filter(x=>x>=p.x0&&x<=p.x1).sort((a,b)=>a-b);
      for (let k=0;k+1<xs.length;k++) {
        const x=(xs[k]+xs[k+1])/2,cut=voids.filter(r=>inside(r[0],r[2],x)).map(r=>[r[1],r[3]]).sort((a,b)=>a[0]-b[0]); let y=0;
        for (const [a,b] of [...cut,[depth,depth]]) { if (a>y) out.push([xs[k],xs[k+1],y,a,z0,z1]); y=Math.max(y,b); }
      }
    };
    fill(low,Z.floor,Z.lane); fill(high,Z.lane,Z.top);
    // A ledge is already solid in `high`, because the slot under it is narrower there.
    return without==="ledges"?out.filter(b=>!ledges.some(l=>b[4]===Z.lane&&b[0]<l[2]&&b[1]>l[0]&&b[2]<l[3]&&b[3]>l[1])):out;
  }
  function exact(p,{slack=.5,without}={}) {
    const {Z,NECK,TIP,TAB,NARROW}=PunchcardMesh,s=slack,n=p.comps.length,lo=-p.c-s,hi=i=>(p.comps[i].m-1)*p.step+p.c+s;
    const prong=[[-NECK+s,TIP-s,-TAB+s,TAB-s,s,Z.tip-s],[-NECK+s,NECK-s,-TAB+s,TAB-s,s,Z.under]];
    // For each slider: no-go boxes in x, h and t.
    const bans=p.comps.map((q,i)=>solids(p,i,without).flatMap(b=>prong.map(a=>({x:[b[0]-a[1],b[1]-a[0]],h:[b[4]-a[5],b[5]-a[4]],t:[q.prong+a[2]-q.at-b[3],q.prong+a[3]-q.at-b[2]]}))));
    const left=p.X[0]-.6-2*s,right=p.x1+NECK-s,top=Z.high+Z.lift+s,bottom=Z.low-.3-s;
    const X=cells([...bans.flat().flatMap(b=>b.x),...p.X.flatMap(x=>[x-NARROW+NECK-s,x+NARROW-NECK+s])],left,right),H=cells([...bans.flat().flatMap(b=>b.h),Z.high-.3-s],bottom,top);
    const down=Z.high-.3-s;                          // below this the foot is inside the card
    const tag=(x,h)=>{ if (h>=down) return -1; const e=p.X.findIndex(c=>Math.abs(x-c)<=NARROW-NECK+s+1e-9); return e<0?null:e; };
    const gaps=(i,x,h)=>{ const cut=bans[i].filter(b=>inside(...b.x,x)&&inside(...b.h,h)).map(b=>b.t).sort((a,b)=>a[0]-b[0]),out=[]; let y=lo;
      for (const [a,b] of cut) { if (Math.min(a,hi(i))>=y) out.push([y,Math.min(a,hi(i))]); y=Math.max(y,b); } if (y<=hi(i)) out.push([y,hi(i)]); return out; };
    const id=new Map(),at=[],up=[],find=a=>{ while (up[a]!==a) a=up[a]=up[up[a]]; return a; };
    const grid=X.map((x,a)=>H.map((h,b)=>{
      const e=tag(x,h); if (e===null) return null;
      let list=[[]]; for (let i=0;i<n;i++) { const g=gaps(i,x,h); list=list.flatMap(l=>g.map(k=>[...l,k])); }
      return {e,nodes:list.map(k=>{ at.push({a,b,e,k}); up.push(at.length-1); return at.length-1; })};
    }));
    // Neighbouring cells share a motion when one interval holds the other.
    const links=[],holds=(u,v)=>at[u].k.every((k,i)=>k[0]<=at[v].k[i][0]+1e-9&&k[1]>=at[v].k[i][1]-1e-9);
    X.forEach((_,a)=>H.forEach((_,b)=>{ const c=grid[a][b]; if (!c) return;
      for (const d of [grid[a+1]?.[b],grid[a][b+1]]) if (d) for (const u of c.nodes) for (const v of d.nodes) if (holds(u,v)||holds(v,u)) links.push([u,v]); }));
    // First the motions above the card, then what each hole adds. In the last column
    // the bar is clear of the tray.
    const end=X.length-1;
    for (const [u,v] of links) if (at[u].e<0&&at[v].e<0&&at[u].a<end&&at[v].a<end) up[find(u)]=find(v);
    const place=u=>at[u].k.map(k=>{ const i=at[u].k.indexOf(k),all=[]; for (let j=0;j<p.comps[i].m;j++) if (k[0]<=j*p.step&&k[1]>=j*p.step) all.push(j); return all; });
    const rooms=new Map(); at.forEach((c,u)=>{ if (c.e>=0||c.a===end) return; const r=find(u); if (!rooms.has(r)) rooms.set(r,new Set()); let t=[""]; for (const list of place(u)) t=t.flatMap(w=>list.map(j=>w+j)); t.forEach(w=>rooms.get(r).add(w)); });
    const off=new Set(); for (const [u,v] of links) if (at[u].e<0&&at[v].e<0&&at[u].a<end&&at[v].a===end) off.add(find(u));
    const docks=p.X.map((_,e)=>{ const own=new Map(),get=a=>{ if (!own.has(a)) own.set(a,a); while (own.get(a)!==a) a=own.get(a); return a; };
      for (const [u,v] of links) if (at[u].e===e||at[v].e===e) { const k=w=>at[w].e===e?w:at[w].e<0?find(w):null; if (k(u)!==null&&k(v)!==null) own.set(get(k(u)),get(k(v))); }
      const groups=new Map(); for (const a of own.keys()) if (rooms.has(a)) { const g=get(a); if (!groups.has(g)) groups.set(g,[]); groups.get(g).push(a); }
      return [...groups.values()].filter(g=>g.length>1); });
    return {rooms,docks,off:[...off],cells:at.length,size:[X.length,H.length]};
  }
  globalThis.PunchcardExact=Object.assign(exact,{solids});
  if (typeof module==="object") module.exports=exact;
})();
