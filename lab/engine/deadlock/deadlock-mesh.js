// Plates for Deadlock, in mm. Each plate prints flat, as one piece.
// A plate is a 9 x 9 grid of cells cut to a smooth outline. Every cell keeps more
// than half its width both ways, so the plastic follows the grid rule exactly.
(() => {
  "use strict";
  if (!globalThis.PuzzleSolid && typeof require==="function") require("../../../docs/solid.js");
  const {rect,disc,union,difference,intersection,offset,stroke,stack}=PuzzleSolid;
  const N=9, pitch=9, bevel=1, mark=.6;
  const thick=c=>pitch-c;
  const range=n=>Array.from({length:n},(_,i)=>i);
  // Cell units, x to the right and y down, to mm with y up and the centre at 0.
  const mm=([x,y])=>[(x-N/2)*pitch,(N/2-y)*pitch];
  // Closed smooth curve through points. A point with a third entry 1 is a corner.
  function curve(points,n=6) {
    const P=points.length,out=[];
    for (let i=0;i<P;i++) {
      const a=points[i],b=points[(i+1)%P],before=points[(i+P-1)%P],after=points[(i+2)%P];
      const ta=a[2]?[(b[0]-a[0])*.5,(b[1]-a[1])*.5]:[(b[0]-before[0])/2,(b[1]-before[1])/2];
      const tb=b[2]?[(b[0]-a[0])*.5,(b[1]-a[1])*.5]:[(after[0]-a[0])/2,(after[1]-a[1])/2];
      for (let k=0;k<n;k++) {
        const t=k/n,t2=t*t,t3=t2*t,h=[2*t3-3*t2+1,t3-2*t2+t,-2*t3+3*t2,t3-t2];
        out.push([0,1].map(c=>h[0]*a[c]+h[1]*ta[c]+h[2]*b[c]+h[3]*tb[c]));
      }
    }
    return [out.map(mm)];
  }
  const round=(x,y,r,n=96)=>disc(...mm([x,y]),r*pitch,n);
  const line=(points,w)=>stroke([points.map(mm)],w);
  const arc=(x,y,r,a,b,w)=>line(range(13).map(i=>{ const t=(a+(b-a)*i/12)*Math.PI/180; return [x+r*Math.cos(t),y+r*Math.sin(t)]; }),w);
  const mirror=points=>[...points,...points.slice().reverse().filter(p=>Math.abs(p[0]-4.5)>1e-9).map(p=>[9-p[0],...p.slice(1)])];
  const flip=(points,c)=>[...points,...points.slice().reverse().filter(p=>Math.abs(p[1]-c)>1e-9).map(p=>[p[0],2*c-p[1],...p.slice(2)])];
  const outlines={
    heart:()=>curve(mirror([[4.5,1.32,1],[3.97,1.02,1],[3.75,.52],[3.15,.17],[2.3,.05],[1.2,.17],[.5,.56],[.15,1.3],[.05,2.4],[.14,3.75],[1.07,4.93,1],[3.07,6.93,1],[3.8,7.62],[4.5,7.95]])),
    cat:()=>curve(mirror([[4.5,2.08],[3,2.07,1],[1.5,.5],[.95,.12],[.45,.1],[.1,.5],[.05,1.6],[.05,4.6],[.25,6],[1.07,6.95],[2.07,7.93],[3.2,8.72],[4.5,8.95]])),
    sun:()=>union(round(4.5,4.5,3.45),...range(4).flatMap(k=>[-2,0,2].map(s=>{
      const e=.09*s,p=[[s-.48,-2.3,1],[s-.48,-3.3,1],[s-.17+e,-4.42,1],[s+.17+e,-4.42,1],[s+.48,-3.3,1],[s+.48,-2.3,1]],c=[1,0,-1,0][k],d=[0,1,0,-1][k];
      return curve(p.map(([x,y,q])=>[4.5+x*c-y*d,4.5+x*d+y*c,q]),2); }))),
    moon:()=>curve(flip([[3.93,4.5],[3.93,3.2],[4.93,2.07,1],[5.93,1.07,1],[6.85,.42],[6.8,.1],[5,.05],[3.4,.3],[2.07,1.07],[1.07,2.07],[.3,3.2],[.05,4.5]],4.5)),
    fish:()=>curve(flip([[.05,4.5],[.3,3.75],[1.07,3.07],[2.07,2.07],[3.1,1.3],[4.1,1.05],[5.1,1.35],[5.93,2.07],[6.55,2.8],[7.1,2.95],[7.9,2.2],[8.2,1.4],[8.6,1.05],[8.93,1.4],[8.75,3],[8.55,4.5]],4.5))
  };
  // Cells an outline leaves at least 55% of, across and down. The rest stay empty.
  function mask(outline) {
    const shape=outlines[outline](),K=40,cell=(x,y)=>{
      const col=new Uint8Array(K),row=new Uint8Array(K);
      for (const i of range(K)) for (const j of range(K)) if (PuzzleSolid.within(shape,...mm([x+(i+.5)/K,y+(j+.5)/K]))) col[i]=row[j]=1;
      const n=a=>a.reduce((s,v)=>s+v,0)/K; return Math.min(n(col),n(row))>=.55;
    };
    const on=range(N).map(y=>range(N).map(x=>cell(x,y))),at=(x,y)=>!!on[y]?.[x];
    return on.map((r,y)=>r.map((v,x)=>!v?".":[[1,0],[-1,0],[0,1],[0,-1]].every(([a,b])=>at(x+a,y+b))?"?":"#").join(""));
  }
  const marks={
    heart:()=>[],
    cat:()=>[],sun:()=>[],moon:()=>[],fish:()=>[]
  };
  // Drop points that lie within tol of the line between their neighbours.
  function tidy(region,tol=.02) {
    const cut=(p,a,b)=>{
      let far=0,k=-1; const [x,y]=p[a],dx=p[b][0]-x,dy=p[b][1]-y,L=Math.hypot(dx,dy);
      for (let i=a+1;i<b;i++) { const u=p[i][0]-x,v=p[i][1]-y,d=L<1e-9?Math.hypot(u,v):Math.abs(u*dy-v*dx)/L; if (d>far) { far=d; k=i; } }
      return far<=tol?[p[a]]:[...cut(p,a,k),...cut(p,k,b)];
    };
    return region.map(l=>{
      let h=0,best=-1; l.forEach((q,i)=>{ const d=Math.hypot(q[0]-l[0][0],q[1]-l[0][1]); if (d>best) { best=d; h=i; } });
      return [...cut(l,0,h),...cut([...l.slice(h),l[0]],0,l.length-h)];
    }).filter(l=>l.length>2);
  }
  const solid=rows=>rows.flatMap((r,y)=>[...r].flatMap((c,x)=>c==="#"?[[x,y]]:[]));
  // The flat shape of a plate. gap is the free space per side.
  function region(rows,outline,gap,corner=1.4) {
    const cells=union(...solid(rows).map(([x,y])=>rect(...mm([x,y+1]),...mm([x+1,y]))));
    const body=tidy(intersection(tidy(offset(cells,-gap/2,8)),outlines[outline]()));
    return tidy(offset(tidy(offset(body,-corner,16)),corner,16));
  }
  function plate(rows,outline,gap) {
    const T=thick(gap),face=region(rows,outline,gap),art=marks[outline]();
    if (!art.length) return stack([{region:face,z0:0,z1:T,c0:bevel,c1:bevel}]);
    const pits=tidy(intersection(union(...art),offset(face,-1.8,16)));
    return stack([{region:difference(face,pits),z0:0,z1:T,c0:bevel,c1:bevel,rim:face},{region:pits,z0:mark,z1:T-mark}]);
  }
  globalThis.DeadlockMesh={N,pitch,thick,bevel,outlines,mask,tidy,region,plate,solid,mm,curve};
  if (typeof module==="object" && module.exports) module.exports=globalThis.DeadlockMesh;
})();
