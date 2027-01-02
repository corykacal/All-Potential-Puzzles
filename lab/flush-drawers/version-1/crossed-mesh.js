// Crossed bars. Solid parts in millimetres, from the same rule tables the solver uses.
(() => {
  "use strict";
  const G=globalThis.PuzzleGeometry||(require("../../../docs/geometry.js"),globalThis.PuzzleGeometry);
  const near=(a,b)=>Math.abs(a-b)<1e-6;
  // Closed surface of a union of grid cells. "bend" may nudge vertices to bevel an edge.
  // ease.foot bevels every edge on the print bed against first-layer squish. ease.fill blunts inside corners of cut-outs.
  function solid(add,cut,bend,ease={}) {
    const foot=ease.foot||0,fill=ease.fill||0;
    const ax=[0,1,2].map(k=>[...new Set([...add,...cut].flatMap(b=>[b[k][0],b[k][1]]).map(v=>Math.round(v*1e4)/1e4))].sort((a,b)=>a-b));
    const n=ax.map(a=>a.length-1),at=(i,j,k)=>i*n[1]*n[2]+j*n[2]+k,full=new Uint8Array(n[0]*n[1]*n[2]);
    const paint=(b,v)=>{const r=b.map(([lo,hi],k)=>[ax[k].findIndex(x=>x>lo-1e-3),ax[k].findIndex(x=>x>hi-1e-3)]);
      for(let i=r[0][0];i<r[0][1];i++)for(let j=r[1][0];j<r[1][1];j++)for(let k=r[2][0];k<r[2][1];k++)full[at(i,j,k)]=v};
    add.forEach(b=>paint(b,1));cut.forEach(b=>paint(b,0));
    const m=new G.Mesh(),has=p=>p.every((v,k)=>v>=0&&v<n[k])&&full[at(...p)];
    const P=p=>{const q=p.map((j,i)=>ax[i][j]);
      if(fill||foot&&p[2]===0){const z=Math.min(p[2],n[2]-1),c=[[-1,-1],[0,-1],[-1,0],[0,0]].map(([a,b])=>has([p[0]+a,p[1]+b,z])?1:0),t=c[0]+c[1]+c[2]+c[3];
        if(t&&t<4){const sg=[c[1]+c[3]-c[0]-c[2],c[2]+c[3]-c[0]-c[1]].map(Math.sign);
          if(fill&&t===3){q[0]-=sg[0]*fill/2;q[1]-=sg[1]*fill/2}
          if(foot&&p[2]===0){q[0]+=sg[0]*foot;q[1]+=sg[1]*foot}}}
      return bend?bend(q):q};
    for(let i=0;i<n[0];i++)for(let j=0;j<n[1];j++)for(let k=0;k<n[2];k++){if(!full[at(i,j,k)])continue;
      for(let d=0;d<3;d++)for(const s of[0,1]){const q=[i,j,k];q[d]+=s?1:-1;if(has(q))continue;
        const V=(a,b)=>{const t=[i,j,k];if(s)t[d]++;t[(d+1)%3]+=a;t[(d+2)%3]+=b;return P(t)};
        const f=[V(0,0),V(1,0),V(1,1),V(0,1)];m.quad(...(s?f:f.reverse()))}}
    return m;
  }
  const D0={pitch:9,pin:5.4,lane:7,rim:4,rib:2.4,clear:.35,lift:.4,floor:2.4,low:7,high:5,cover:2.4,margin:9,lip:1.6,peg:5,pegGap:.12,foot:.35,fill:1.5,grip:0,hatch:4};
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
    const q=frame(p,print);
    // The gem clears the frame only at full travel. One step short it is still mostly covered.
    q.gemAt=q.y0+Math.max(4,(p.m-1)*q.pitch-(q.gem||15)-1.2);
    const{x0,x1,y0,y1,zA,zB,top,cx,cy,B,pitch:P,lane}=q,out=[],Z=[0,q.high];
    const put=(name,mesh,color,z,invert)=>{const b=G.bounds(mesh.v),c=b.lo.map((v,k)=>(v+b.hi[k])/2);if(invert){c[2]=z-c[2]}else c[2]+=z;out.push(G.part(name,mesh,color,invert?[c[0],-c[1],c[2]]:c,0,!!invert))};
    const pegs=[[x0+q.margin/2,y0+q.margin/2],[x1-q.margin/2,y0+q.margin/2],[x0+q.margin/2,y1-q.margin/2],[x1-q.margin/2,y1-q.margin/2]];
    const sq=([x,y],w,z)=>[[x-w/2,x+w/2],[y-w/2,y+w/2],z];
    // Tray: floor, side walls, and dividers that keep the lower bars straight for their whole travel.
    const wx=q.Lx-q.rib/2,wy=q.Ly-q.rib/2,a=[[[x0,x1],[y0,y1],[0,q.floor]],[[x0,-wx],[y0,y1],[0,zA]],[[wx,x1],[y0,y1],[0,zA]]];
    for(let j=1;j<p.ny;j++){const c=cx(j)-q.S/2;a.push([[c-q.rib/2,c+q.rib/2],[y0,y1],[0,zA]])}
    if(p.sy===-1)a.push([[x0,x1],[y1-3,y1],[0,zA]]);
    // A narrow hole under each peg lets a pen push it out. Open puzzles get floor hatches to drag the lower bars by.
    const holes=pegs.flatMap(c=>[sq(c,q.peg,[1.2,zA]),sq(c,3,[0,1.2])]);
    if(!p.closed&&q.hatch)for(let j=0;j<p.ny;j++){const c=cx(j),h=q.B/2-q.hatch;holes.push([[c-h,c+h],[y0+16,y1-16],[0,q.floor]])}
    put("Tray",solid(a,holes),"#2b3a4a",0);
    const end=[y0,p.sy===-1?y1-3-q.clear:y1],left=p.sx===1&&p.closed?x0+3+q.clear:x0;
    // Lower bars. Each pin stands at the cell it occupies when the bar is home.
    for(let j=0;j<p.ny;j++){const c=cx(j),h=q.low,add=[[[c-B/2,c+B/2],end,[0,q.foot]],[[c-B/2,c+B/2],end,[q.foot,h]]],cut=[],tips=[],pz=[h,h+.3,h+q.lift+q.high-1.2,h+q.lift+q.high-.4];
      for(let i=0;i<p.nx;i++)if(p.rule[i*p.ny+j]){const y=cy(i)+q.sy*(p.home[p.nx+j]-q.mid)*P,r=q.pin/2,k=r*.38;
        tips.push([c,y]);for(const u of[[-r,-k],[-k,k],[k,r]])for(const v of[[-r,-k],[-k,k],[k,r]])for(const k of[0,1,2])add.push([[c+u[0],c+u[1]],[y+v[0],y+v[1]],[pz[k],pz[k+1]]])}
      if(p.closed){add.push([[c-4,c+4],[y0-5,y0],[0,h]],[[c-9,c+9],[y0-9,y0-5],[0,h]])}
      else if(q.hatch)for(let k=-3;k<=3;k++)cut.push([[c-10,c+10],[k*7-1.5,k*7+1.5],[0,1]]);
      if(p.gem===j){const w=q.gem||15;cut.push([[c-w/2,c+w/2],[q.gemAt,q.gemAt+w],[1.5,h]])}
      const r=q.pin/2;
      put("Lower bar "+"ABCDEF"[j],solid(add,cut,v=>{const t=tips.find(t=>Math.abs(v[0]-t[0])<=r+1e-3&&Math.abs(v[1]-t[1])<=r+1e-3);
        if(!t||v[2]<h-1e-3)return v;let dx=v[0]-t[0],dy=v[1]-t[1];if(near(Math.abs(dx),r)&&near(Math.abs(dy),r)){dx*=.72;dy*=.72}
        const g=near(v[2],pz[3])?.78:near(v[2],h)?1+.3/r:1;return[t[0]+dx*g,t[1]+dy*g,v[2]]},{foot:q.foot}),p.gem===j?"#d94f2b":"#eeaa3d",q.floor+q.lift/2)}
    // Upper bars. A lane is cut for every legal step, so a pin can go exactly where the rule allows.
    for(let i=0;i<p.nx;i++){const c=cy(i),add=[[[left,x1],[c-B/2,c+B/2],[0,q.foot]],[[left,x1],[c-B/2,c+B/2],[q.foot,q.high]]],cut=[];
      for(let j=0;j<p.ny;j++){const r=p.rule[i*p.ny+j];if(!r)continue;const X=u=>cx(j)-q.sx*(u-p.home[i])*P,Y=v=>c+q.sy*(v-q.mid)*P,l=lane/2;
        const box=(a,b)=>{const xs=[X(a[0]),X(b[0])].sort((s,t)=>s-t),ys=[Y(a[1]),Y(b[1])].sort((s,t)=>s-t);cut.push([[xs[0]-l,xs[1]+l],[ys[0]-l,ys[1]+l],Z]);
          // Inner strips only add the grid lines that corner fillets need.
          if(q.fill)cut.push([[xs[0]-l+q.fill,xs[1]+l-q.fill],[ys[0]-l+q.fill,ys[1]+l-q.fill],Z])};
        for(let u=0;u<p.m;u++)for(let v=0;v<p.m;v++){if(!r[u*p.m+v])continue;box([u,v],[u,v]);const e=u+1<p.m&&r[(u+1)*p.m+v],n=v+1<p.m&&r[u*p.m+v+1];
          if(e)box([u,v],[u+1,v]);if(n)box([u,v],[u,v+1]);if(e&&n&&r[(u+1)*p.m+v+1])box([u,v],[u+1,v+1])}}
      if(p.closed)add.push([[x1,x1+5],[c-4,c+4],Z],[[x1+5,x1+9],[c-9,c+9],Z]);
      put("Upper bar "+(i+1),solid(add,cut,null,{foot:q.foot,fill:q.fill}),"#2f6fc4",zA+.05)}
    // Cover, printed face down: rim, guide ribs between upper bars, and posts.
    const t=q.cover,H=top-zA,F=y=>-y,lid=[[[x0,x1],[F(y1),F(wy-q.lip)],[0,t]],[[x0,x1],[F(-wy+q.lip),F(y0)],[0,t]],[[x0,x0+q.margin],[F(y1),F(y0)],[0,t]],[[x1-q.margin,x1],[F(y1),F(y0)],[0,t]],
      [[x0,x1],[F(y1),F(wy)],[0,H]],[[x0,x1],[F(-wy),F(y0)],[0,H]]],gone=[];
    if(p.closed)lid.push([[x0,x0+3],[F(y1),F(y0)],[0,H]]);
    for(let i=1;i<p.nx;i++){const c=F(cy(i)+q.S/2);lid.push([[x0,x1],[c-q.rib/2,c+q.rib/2],[0,H]],[[x0,x1],[c-q.rib/2-q.lip,c+q.rib/2+q.lip],[0,t]])}
    if(p.gem!=null){const c=cx(p.gem),w=(q.gem||15);for(const k of[-1,0,1])gone.push([[c+k*5.8-2.1,c+k*5.8+2.1],[F(q.gemAt+w-2),F(q.gemAt+1)],[0,H]])}
    put("Cover",solid(lid,[...gone,...pegs.map(([x,y])=>sq([x,F(y)],q.peg,[0,H]))]),"#c9ced6",top,true);
    const w=q.peg-2*q.pegGap,len=top-1.2-.4;
    // Both ends are split, so the prongs spring. Line to line with a nominal hole; raise "grip" for a tighter peg.
    const e=len/2,sl=e-Math.min(5.5,len*.36),xs=[-e,-e+1,-e+2.4,-sl,sl,e-2.4,e-1,e];
    for(let k=0;k<4;k++){const m=solid(xs.slice(1).map((x,i)=>[[xs[i],x],[-w/2,w/2],[0,w]]),[[[-e,-sl],[-.6,.6],[0,w]],[[sl,e],[-.6,.6],[0,w]]],v=>{const x=Math.abs(v[0]),side=near(Math.abs(v[1]),w/2);
        if(near(x,e))return[v[0],side?v[1]*.84:v[1],w/2+(v[2]-w/2)*.84];
        return near(x,e-2.4)&&side?[v[0],Math.sign(v[1])*(q.peg/2+q.grip),v[2]]:v});
      const pt=G.part("Peg "+(k+1),m,"#2b3a4a",[pegs[k][0],pegs[k][1],1.2+.2+len/2]);pt.stand=true;out.push(pt)}
    if(p.gem!=null){const r=(q.gem||15)/2-1,g=G.loft([G.circle(r*.55,8),0],[G.circle(r,8),q.low*.5],[G.circle(r,8),q.low*.58],[G.circle(r*.62,8),q.low-1.7]);
      put("Gem",g,"#e01f4f",q.floor+q.lift/2+1.5);const P=out.at(-1);P.center[0]+=cx(p.gem);P.center[1]+=q.gemAt+(q.gem||15)/2}
    return{parts:out,q};
  }
  const api={parts,frame,solid};globalThis.CrossedMesh=api;if(typeof module!=="undefined")module.exports=api;
})();
