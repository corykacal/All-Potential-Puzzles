// Crossed bars. Solid parts in millimetres, from the same rule tables the solver uses.
(() => {
  "use strict";
  const G=globalThis.PuzzleGeometry||(require("./repo/docs/geometry.js"),globalThis.PuzzleGeometry);
  const near=(a,b)=>Math.abs(a-b)<1e-6;
  // Closed surface of a union of grid cells. "bend" may nudge vertices to bevel an edge.
  function solid(add,cut,bend) {
    const ax=[0,1,2].map(k=>[...new Set([...add,...cut].flatMap(b=>[b[k][0],b[k][1]]).map(v=>Math.round(v*1e4)/1e4))].sort((a,b)=>a-b));
    const n=ax.map(a=>a.length-1),at=(i,j,k)=>i*n[1]*n[2]+j*n[2]+k,full=new Uint8Array(n[0]*n[1]*n[2]);
    const paint=(b,v)=>{const r=b.map(([lo,hi],k)=>[ax[k].findIndex(x=>x>lo-1e-3),ax[k].findIndex(x=>x>hi-1e-3)]);
      for(let i=r[0][0];i<r[0][1];i++)for(let j=r[1][0];j<r[1][1];j++)for(let k=r[2][0];k<r[2][1];k++)full[at(i,j,k)]=v};
    add.forEach(b=>paint(b,1));cut.forEach(b=>paint(b,0));
    const m=new G.Mesh(),has=p=>p.every((v,k)=>v>=0&&v<n[k])&&full[at(...p)];
    const P=p=>{const q=p.map((j,i)=>ax[i][j]);return bend?bend(q):q};
    for(let i=0;i<n[0];i++)for(let j=0;j<n[1];j++)for(let k=0;k<n[2];k++){if(!full[at(i,j,k)])continue;
      for(let d=0;d<3;d++)for(const s of[0,1]){const q=[i,j,k];q[d]+=s?1:-1;if(has(q))continue;
        const V=(a,b)=>{const t=[i,j,k];if(s)t[d]++;t[(d+1)%3]+=a;t[(d+2)%3]+=b;return P(t)};
        const f=[V(0,0),V(1,0),V(1,1),V(0,1)];m.quad(...(s?f:f.reverse()))}}
    return m;
  }
  const D0={pitch:8,pin:4.6,lane:6,rim:4,rib:2.4,clear:.35,lift:.3,floor:2.4,low:7,high:5,cover:2.4,margin:9,lip:1.6,peg:5,pegGap:.12};
  // p: {nx,ny,m,rule,home,sx,sy,front,gem}. X bars slide along x above, Y bars along y below.
  function frame(p,print={}) {
    const d={...D0,...print},W=(p.m-1)*d.pitch+d.lane,B=W+2*d.rim,S=B+d.rib+2*d.clear,mid=(p.m-1)/2,sx=p.sx||1,sy=p.sy||1;
    const Lx=p.ny*S/2,Ly=p.nx*S/2,cx=j=>(j-(p.ny-1)/2)*S,cy=i=>((p.nx-1)/2-i)*S;
    // Window centres shift when a bar's home is off the middle. Keep four millimetres of bar beyond every window.
    let x0=-(Lx+d.margin),x1=Lx+d.margin;
    for(let i=0;i<p.nx;i++){const u=-sx*(mid-p.home[i])*d.pitch;x0=Math.min(x0,cx(0)+u-W/2-d.rim-(p.closed?3+d.clear:0));x1=Math.max(x1,cx(p.ny-1)+u+W/2+d.rim)}
    const y0=-(Ly+d.margin+(p.front||0)),y1=Ly+d.margin,zA=d.floor+d.lift+d.low,zB=zA+d.high+d.lift;
    return {...d,W,B,S,mid,sx,sy,Lx,Ly,cx,cy,x0,x1,y0,y1,zA,zB,top:zB+d.cover};
  }
  function parts(p,print={}) {
    const q=frame(p,print),{x0,x1,y0,y1,zA,zB,top,cx,cy,B,pitch:P,lane}=q,out=[],Z=[0,q.high];
    const put=(name,mesh,color,z,invert)=>{const b=G.bounds(mesh.v),c=b.lo.map((v,k)=>(v+b.hi[k])/2);if(invert){c[2]=z-c[2]}else c[2]+=z;out.push(G.part(name,mesh,color,invert?[c[0],-c[1],c[2]]:c,0,!!invert))};
    const pegs=[[x0+q.margin/2,y0+q.margin/2],[x1-q.margin/2,y0+q.margin/2],[x0+q.margin/2,y1-q.margin/2],[x1-q.margin/2,y1-q.margin/2]];
    const sq=([x,y],w,z)=>[[x-w/2,x+w/2],[y-w/2,y+w/2],z];
    // Tray: floor, side walls, and dividers that keep the lower bars straight for their whole travel.
    const wx=q.Lx-q.rib/2,wy=q.Ly-q.rib/2,a=[[[x0,x1],[y0,y1],[0,q.floor]],[[x0,-wx],[y0,y1],[0,zA]],[[wx,x1],[y0,y1],[0,zA]]];
    for(let j=1;j<p.ny;j++){const c=cx(j)-q.S/2;a.push([[c-q.rib/2,c+q.rib/2],[y0,y1],[0,zA]])}
    if(p.sy===-1)a.push([[x0,x1],[y1-3,y1],[0,zA]]);
    put("Tray",solid(a,pegs.map(c=>sq(c,q.peg,[1.2,zA]))),"#2b3a4a",0);
    const end=[y0,p.sy===-1?y1-3-q.clear:y1],left=p.sx===1&&p.closed?x0+3+q.clear:x0;
    // Lower bars. Each pin stands at the cell it occupies when the bar is home.
    for(let j=0;j<p.ny;j++){const c=cx(j),h=q.low,add=[[[c-B/2,c+B/2],end,[0,h]]],cut=[],tips=[];
      for(let i=0;i<p.nx;i++)if(p.rule[i*p.ny+j]){const y=cy(i)+q.sy*(p.home[p.nx+j]-q.mid)*P,r=q.pin/2,k=r*.38;
        tips.push([c,y]);for(const u of[[-r,-k],[-k,k],[k,r]])for(const v of[[-r,-k],[-k,k],[k,r]])add.push([[c+u[0],c+u[1]],[y+v[0],y+v[1]],[h,h+q.lift+q.high-.8]],[[c+u[0],c+u[1]],[y+v[0],y+v[1]],[h+q.lift+q.high-.8,h+q.lift+q.high]])}
      if(p.closed){add.push([[c-3,c+3],[y0-4,y0],[0,h]],[[c-9,c+9],[y0-8,y0-4],[0,h]])}
      if(p.gem===j){const w=q.gem||15;cut.push([[c-w/2,c+w/2],[y0+6,y0+6+w],[1.5,h]])}
      const r=q.pin/2;
      put("Lower bar "+"ABCDEF"[j],solid(add,cut,v=>{const t=tips.find(t=>Math.abs(v[0]-t[0])<=r+1e-3&&Math.abs(v[1]-t[1])<=r+1e-3);
        if(!t||v[2]<h-1e-3)return v;let dx=v[0]-t[0],dy=v[1]-t[1];if(near(Math.abs(dx),r)&&near(Math.abs(dy),r)){dx*=.72;dy*=.72}
        if(near(v[2],h+q.lift+q.high)){dx*=.78;dy*=.78}return[t[0]+dx,t[1]+dy,v[2]]}),p.gem===j?"#d94f2b":"#eeaa3d",q.floor+q.lift/2)}
    // Upper bars. A lane is cut for every legal step, so a pin can go exactly where the rule allows.
    for(let i=0;i<p.nx;i++){const c=cy(i),add=[[[left,x1],[c-B/2,c+B/2],Z]],cut=[];
      for(let j=0;j<p.ny;j++){const r=p.rule[i*p.ny+j];if(!r)continue;const X=u=>cx(j)-q.sx*(u-p.home[i])*P,Y=v=>c+q.sy*(v-q.mid)*P,l=lane/2;
        const box=(a,b)=>{const xs=[X(a[0]),X(b[0])].sort((s,t)=>s-t),ys=[Y(a[1]),Y(b[1])].sort((s,t)=>s-t);cut.push([[xs[0]-l,xs[1]+l],[ys[0]-l,ys[1]+l],Z])};
        for(let u=0;u<p.m;u++)for(let v=0;v<p.m;v++){if(!r[u*p.m+v])continue;box([u,v],[u,v]);const e=u+1<p.m&&r[(u+1)*p.m+v],n=v+1<p.m&&r[u*p.m+v+1];
          if(e)box([u,v],[u+1,v]);if(n)box([u,v],[u,v+1]);if(e&&n&&r[(u+1)*p.m+v+1])box([u,v],[u+1,v+1])}}
      if(p.closed)add.push([[x1,x1+4],[c-3,c+3],Z],[[x1+4,x1+8],[c-9,c+9],Z]);
      put("Upper bar "+(i+1),solid(add,cut),"#2f6fc4",zA+.05)}
    // Cover, printed face down: rim, guide ribs between upper bars, and posts.
    const t=q.cover,H=top-zA,F=y=>-y,lid=[[[x0,x1],[F(y1),F(wy-q.lip)],[0,t]],[[x0,x1],[F(-wy+q.lip),F(y0)],[0,t]],[[x0,x0+q.margin],[F(y1),F(y0)],[0,t]],[[x1-q.margin,x1],[F(y1),F(y0)],[0,t]],
      [[x0,x1],[F(y1),F(wy)],[0,H]],[[x0,x1],[F(-wy),F(y0)],[0,H]]],gone=[];
    if(p.closed)lid.push([[x0,x0+3],[F(y1),F(y0)],[0,H]]);
    for(let i=1;i<p.nx;i++){const c=F(cy(i)+q.S/2);lid.push([[x0,x1],[c-q.rib/2,c+q.rib/2],[0,H]],[[x0,x1],[c-q.rib/2-q.lip,c+q.rib/2+q.lip],[0,t]])}
    if(p.gem!=null){const c=cx(p.gem),w=(q.gem||15);for(const k of[-1,0,1])gone.push([[c+k*5.8-2.1,c+k*5.8+2.1],[F(y0+6+w-.5),F(y0+6.5)],[0,H]])}
    put("Cover",solid(lid,[...gone,...pegs.map(([x,y])=>sq([x,F(y)],q.peg,[0,H]))]),"#c9ced6",top,true);
    const w=q.peg-2*q.pegGap,len=top-1.2-.4;
    for(let k=0;k<4;k++){const m=solid([[[-len/2,len/2-1],[-w/2,w/2],[0,w]],[[len/2-1,len/2],[-w/2,w/2],[0,w]]],[],v=>near(v[0],len/2)?[v[0],v[1]*.8,w/2+(v[2]-w/2)*.8]:v);
      const pt=G.part("Peg "+(k+1),m,"#2b3a4a",[pegs[k][0],pegs[k][1],1.2+.2+len/2]);pt.stand=true;out.push(pt)}
    if(p.gem!=null){const r=(q.gem||15)/2-1,g=G.loft([G.circle(r*.55,8),0],[G.circle(r,8),q.low*.5],[G.circle(r,8),q.low*.58],[G.circle(r*.62,8),q.low-1.7]);
      put("Gem",g,"#e01f4f",q.floor+q.lift/2+1.5);const P=out.at(-1);P.center[0]+=cx(p.gem);P.center[1]+=y0+6+(q.gem||15)/2}
    return{parts:out,q};
  }
  const api={parts,frame,solid};globalThis.CrossedMesh=api;if(typeof module!=="undefined")module.exports=api;
})();
