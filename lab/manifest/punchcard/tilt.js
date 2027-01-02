// What the bar can do when it also leans and twists.
//
//   tilt(plan,{thin,level}) -> {rooms,docks,off,poses}   the same lists as exact.js
//
// exact.js keeps the bar level. Here each end has a height of its own and the bar
// may turn in the plane of the tray, so every prong has its own x and height. The
// bar's poses are cut into small cells. A slider counts as free at a place when
// any pose in the cell, any play of the slider in its room and any lean of the
// bar along the tray allow it, so the check finds more motions than the plastic
// has. `thin` is how much thinner the bar is on each side than planned. A thin of
// 0.4 stands for a bar and sliders that both print 0.2 too thin. `level` holds both
// ends at one height and stops the twist, which must give back what exact.js finds.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.PunchcardExact) require("./exact.js");
  function tilt(p,{thin=.4,fine=.1,a=.3,b=.25,level=false,without}={}) {
    const M=PunchcardMesh,{Z,NECK,TIP,TAB,NARROW,LIP,SHOE}=M,n=p.comps.length,g=fine,c=p.c,nose=p.shoe||SHOE;
    // Heights count from the raised bar. The shoes stop each end at `high`.
    const high=Z.lift+thin/2,low=Z.low-Z.high-.3-thin,yl=LIP/2,yr=p.width-LIP/2,part=y=>(y-yl)/(yr-yl);
    const twist=level?0:Math.min(.5,(2*c+thin)/nose)*(yr-yl)/2;            // how far one end can run ahead of the middle
    const lean=level?0:(Z.lift+Z.high-Z.lane+thin)/(NECK+TIP);             // along the tray, until the toe sits on the lane
    const roll=level?0:(high-low)/(yr-yl),yaw=2*twist/(yr-yl);
    const sx=thin+lean*1.2+yaw*TAB,sz=thin/2+lean*(NECK+TIP)/2+roll*TAB,sy=thin+yaw*(NECK+TIP)/2+roll*2.3+.15;
    // Each slider by itself: fine cells of x, height and its own place t.
    const x0=p.X[0]-6,x1=p.x1+NECK+4,NX=Math.ceil((x1-x0)/g),h0=low-1.2,NH=Math.ceil((high+1-h0)/g);
    const table=p.comps.map((q,i)=>{
      const lo=-c-thin,hi=(q.m-1)*p.step+c+thin,NT=Math.ceil((hi-lo)/g),ban=new Uint8Array(NX*NH*NT),first=(v,o)=>Math.max(0,Math.ceil((v-o)/g-1e-6)),last=(v,o,N)=>Math.min(N,Math.floor((v-o)/g+1e-6));
      const prong=[[-NECK+sx,TIP-sx,sz,Z.tip-sz],[-NECK+sx,NECK-sx,sz,Z.under]];
      for (const s of PunchcardExact.solids(p,i,without)) for (const r of prong) {
        const X0=first(s[0]-r[1],x0),X1=last(s[1]-r[0],x0,NX),H0=first(s[4]-r[3]-Z.high,h0),H1=last(s[5]-r[2]-Z.high,h0,NH),y=q.prong-q.at,T0=first(y-TAB+sy-s[3],lo),T1=last(y+TAB-sy-s[2],lo,NT);
        if (T1>T0) for (let x=X0;x<X1;x++) for (let h=H0;h<H1;h++) ban.fill(1,(x*NH+h)*NT+T0,(x*NH+h)*NT+T1);
      }
      // Any pose in the cell and any play of the slider: a few cells each way in x, and the slider up to c higher.
      const wx=Math.ceil((a+c)/g),up=Math.ceil(b/g),dn=Math.ceil((b+c)/g); let free=new Uint8Array(NX*NH*NT),next;
      for (let k=0;k<free.length;k++) free[k]=ban[k]^1;
      next=new Uint8Array(free.length);
      for (let x=0;x<NX;x++) for (let h=0;h<NH;h++) for (let d=-dn;d<=up;d++) { const u=h+d; if (u<0||u>=NH) continue; const from=(x*NH+u)*NT,to=(x*NH+h)*NT; for (let t=0;t<NT;t++) next[to+t]|=free[from+t]; }
      free=next; next=new Uint8Array(free.length);
      for (let x=0;x<NX;x++) for (let d=-wx;d<=wx;d++) { const u=x+d; if (u<0||u>=NX) continue; const from=u*NH*NT,to=x*NH*NT; for (let t=0;t<NH*NT;t++) next[to+t]|=free[from+t]; }
      const memo=new Array(NX*NH);
      return (x,h)=>{ const k=Math.min(NX-1,Math.max(0,Math.round((x-x0)/g-.5)))*NH+Math.min(NH-1,Math.max(0,Math.round((h-h0)/g-.5))); if (memo[k]) return memo[k];
        const runs=[]; let s=-1; for (let t=0;t<=NT;t++) { const f=t<NT&&next[k*NT+t]; if (f&&s<0) s=t; if (!f&&s>=0) { runs.push([lo+s*g,lo+t*g]); s=-1; } } return memo[k]=runs; };
    });
    // Poses of the bar: x in the middle, a height at each end, and the twist.
    const left=p.X[0]-.6-thin-a,XS=Math.ceil((p.x1+NECK+twist-left)/a),HS=Math.ceil((high-low)/b),W=Math.ceil(twist/a),ff=part(p.foot),f=p.comps.map(q=>part(q.prong));
    const at=[],up=[],find=u=>{ while (up[u]!==u) u=up[u]=up[up[u]]; return u; },link=(u,v)=>{ up[find(u)]=find(v); };
    const key=(x,l,r,w)=>((x*HS+l)*HS+r)*(2*W+1)+w,grid=new Map();
    const rest=-.3-thin/2-b,slot=NARROW-NECK+thin+lean*2+a;
    for (let x=0;x<XS;x++) for (let w=0;w<=2*W;w++) {
      const X=left+(x+.5)*a,turn=(w-W)*a,hole=p.X.findIndex(v=>Math.abs(X+turn*(2*ff-1)-v)<=slot),xi=f.map(k=>X+turn*(2*k-1)),out=Math.max(...xi)>p.x1+NECK-sx-a-c-g;
      for (let l=0;l<HS;l++) for (let r=level?l:0;r<(level?l+1:HS);r++) {
        const L=high-(l+.5)*b,R=high-(r+.5)*b,hf=L+(R-L)*ff,above=hf>=rest; if (!above && hole<0) continue;
        let list=[[]]; for (let i=0;i<n&&list.length;i++) { const runs=table[i](xi[i],L+(R-L)*f[i]); list=list.flatMap(k=>runs.map(s=>[...k,s])); }
        if (!list.length) continue;
        grid.set(key(x,l,r,w),list.map(k=>{ at.push({e:above?-1:hole,out,k}); up.push(at.length-1); return at.length-1; }));
      }
    }
    const meet=(u,v)=>at[u].k.every((s,i)=>{ const t=at[v].k[i]; return s[0]<t[1]-1e-9&&t[0]<s[1]-1e-9; }),links=[];
    for (const [k,nodes] of grid) {
      const w=k%(2*W+1),r=Math.floor(k/(2*W+1))%HS,l=Math.floor(k/(2*W+1)/HS)%HS,x=Math.floor(k/(2*W+1)/HS/HS);
      for (const q of [x+1<XS&&key(x+1,l,r,w),l+1<HS&&key(x,l+1,r,w),r+1<HS&&key(x,l,r+1,w),l+1<HS&&r+1<HS&&key(x,l+1,r+1,w),w<2*W&&key(x,l,r,w+1)]) if (q!==false) for (const v of grid.get(q)||[]) for (const u of nodes) if (meet(u,v)) links.push([u,v]);
    }
    for (const [u,v] of links) if (at[u].e===at[v].e && !at[u].out && !at[v].out) link(u,v);
    const rooms=new Map(),off=new Set(),joins=new Map();
    at.forEach((q,u)=>{ if (q.e>=0||q.out) return; let t=[""]; q.k.forEach((s,i)=>{ const all=[]; for (let j=0;j<p.comps[i].m;j++) if (s[0]<=j*p.step&&s[1]>=j*p.step) all.push(j); t=t.flatMap(y=>all.map(j=>y+j)); }); if (!t.length) return; const r=find(u); if (!rooms.has(r)) rooms.set(r,new Set()); t.forEach(y=>rooms.get(r).add(y)); });
    for (const [u,v] of links) for (const [s,t] of [[u,v],[v,u]]) {
      if (at[s].e<0&&!at[s].out&&at[t].out) off.add(find(s));
      if (at[s].e<0&&at[t].e>=0&&!at[s].out&&!at[t].out) { const r=find(t); if (!joins.has(r)) joins.set(r,{e:at[t].e,all:new Set()}); joins.get(r).all.add(find(s)); }
    }
    const docks=p.X.map((_,e)=>[...joins.values()].filter(j=>j.e===e).map(j=>[...j.all].filter(r=>rooms.has(r))).filter(s=>s.length>1));
    return {rooms,docks,off:[...off],poses:grid.size,cells:at.length,lean,yaw,twist};
  }
  globalThis.PunchcardTilt=tilt;
  if (typeof module==="object") module.exports=tilt;
})();
