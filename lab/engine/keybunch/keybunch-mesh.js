// Printed parts for Key Bunch, in mm. Keys print flat as they lie in the bunch.
// The two halves of the ring print lying down, so the ring's axis is upright.
//
// A key lies along x, its bow at x < 0, stop s from s*pitch to (s+1)*pitch.
// Teeth point to +y and -y. Keys are stacked in z and ride on each other in
// dovetails along y = 0, so they can only slide lengthwise.
(() => {
  "use strict";
  if (!globalThis.PuzzleSolid && typeof require==="function") require("../../../docs/solid.js");
  const {union,difference,intersection,disc,rect,offset,transform,distance,stack}=PuzzleSolid;
  const range=n=>Array.from({length:n},(_,i)=>i);
  // core: half height of the bare blade. step: one tooth step. thick: one key.
  const D={pitch:9,step:4,core:5,cut:1.4,bevel:.7,thick:6,air:.1,throat:7,
    rib:{half:1.6,straight:.8,top:2,edge:.3},gap:.3,
    wall:8.5,peg:{neck:1.1,half:2.4,top:4,length:5,fit:.1,in:.5}};
  // The dovetails and the sides of the ring fit closer than the teeth do. That is
  // what keeps the three keys level, see README.md.
  const joint=c=>Math.max(.1,c-.05),side=c=>Math.max(.1,c-.15);
  const open=(levels,c)=>({y:2*D.core+(levels-1)*D.step+2*c,z:3*D.thick+2*D.air+2*side(c)});
  const layer=i=>i*(D.thick+D.air);
  // Ring height h, as a shift of the ring along y.
  const shift=(levels,h)=>(h-(levels-1)/2)*D.step;

  // ---- keys --------------------------------------------------------------
  const poly=(...p)=>[p];
  // A box with cut corners.
  const box=(x0,y0,x1,y1,k)=>poly([x0+k,y0],[x1-k,y0],[x1,y0+k],[x1,y1-k],[x1-k,y1],[x0+k,y1],[x0,y1-k],[x0,y0+k]);
  const pill=(x,y,w,h,r,n=5)=>[[[1,-1],[1,1],[-1,1],[-1,-1]].flatMap(([a,b],q)=>range(n+1).map(i=>{ const t=(q-1+i/n)*Math.PI/2; return [x+a*(w/2-r)+r*Math.cos(t),y+b*(h/2-r)+r*Math.sin(t)]; }))];
  const bows=[
    {at:[-27,17],make:()=>[disc(0,0,18.5,48),disc(-1,3,7.5,32)]},
    {at:[-42,0],make:()=>[pill(0,0,34,34,8),pill(-6.5,0,9,15,3.5)]},
    {at:[-27,-17],make:()=>[union(disc(-9.5,-1,9.8,36),disc(1,-10,9.8,36),disc(9.5,1.5,9.8,36),disc(0,0,8,24)),disc(0,-2.2,5.5,28)]}
  ];
  // Teeth in one walk: out along the upper edge, back along the lower one.
  function edge(heights,p,k) {
    const out=[]; let old=null;
    heights.forEach((h,s)=>{
      const x=s*p;
      if (old===null) out.push([-3,h]);
      else if (h>old) out.push([x,old],[x,h-k],[x+k,h]);
      else if (h<old) out.push([x-k,old],[x,old-k],[x,h]);
      old=h;
    });
    const end=heights.length*p; out.push([end-k,old],[end,old-k]);
    return out;
  }
  function outline(key,i,levels) {
    const p=D.pitch,up=edge(key.lo.map(l=>D.core+l*D.step),p,D.cut),low=edge(key.hi.map(h=>D.core+(levels-1-h)*D.step),p,D.cut).map(([x,y])=>[x,-y]);
    const blade=[[...low,...up.reverse()]],[x,y]=bows[i].at,[bow,hole]=bows[i].make().map(r=>transform(r,{dx:x,dy:y}));
    // The shoulder stops the ring at home, whether it is high or low.
    const H=D.core+(levels-1)*D.step/2+2.5,shoulder=box(-6.5,-H,-.6,H,1.6);
    const neck=box(i===1?-30:-21,-D.core,2,D.core,1),arm=i===1?[]:[box(-20,Math.min(0,y),-4,Math.max(0,y),2)];
    return difference(union(blade,bow,neck,shoulder,...arm),hole);
  }
  function key(layout,i,c) {
    const o=outline(layout.keys[i],i,layout.levels),T=D.thick,r=D.rib,end=layout.stops*D.pitch,far=200,k=D.bevel;
    const strip=(a,b)=>union(rect(-far,-b,far,-a),rect(-far,a,far,b)),band=w=>rect(-far,-w,far,w);
    const d=distance(o),fall=(x,y)=>{ const e=d(x,y); return e>k-.02?0:k-e; },low=fall,top=(x,y)=>T-fall(x,y);
    const slabs=[],creases=offset(o,-k,8).map(l=>[...l,l[0]]),line=y=>creases.push([[-far,y],[far,y]],[[-far,-y],[far,-y]]);
    if (i>0) {
      const g0=r.half+joint(c),lip=r.straight-D.air,roof=r.top+D.gap,g1=g0+roof-lip,m=.3; line(g0+m);
      slabs.push({region:difference(o,band(g1)),z0:low,z1:top},{region:intersection(o,band(g1)),z0:roof,z1:top},
        {region:intersection(o,strip(g0,g1)),z0:(x,y)=>Math.max(0,m-(Math.abs(y)-g0)),z1:(x,y)=>lip+Math.abs(y)-g0});
    } else slabs.push({region:o,z0:low,z1:top});
    if (i<2) {
      const b=r.half,w=b+r.top-r.straight-r.edge;
      slabs.push({region:rect(-14,-b,end-2,b),z0:T-1,z1:T+r.top},
        {region:union(rect(-14,-w,end-2,-b),rect(-14,b,end-2,w)),z0:(x,y)=>T+r.straight+Math.abs(y)-b,z1:T+r.top});
    }
    return stack(slabs,{creases});
  }
  // ---- ring --------------------------------------------------------------
  // In print: u = -z of the bunch, v = y, height = x. The halves meet at u = 0.
  function half(layout,c,clip) {
    const {y,z}=open(layout.levels,c),R=y/2+D.wall,t=D.throat,P=D.peg,mid=y/2+D.wall/2-P.in,far=60;
    const outer=disc(0,0,R,120),hole=rect(-z/2,-y/2,z/2,y/2),rim=[...outer,...hole],frame=difference(outer,hole),k=.8;
    const d=distance(rim),fall=(u,v)=>{ const e=d(u,v); return e>k-.02?0:k-e; },low=fall,top=(u,v)=>t-fall(u,v);
    const mine=intersection(frame,clip?rect(0,-far,far,far):rect(-far,-far,0,far)),slabs=[],creases=offset(frame,-k,8).map(l=>[...l,l[0]]);
    const arm=(w,len)=>union(...[-1,1].map(s=>[[[clip?-1:-1,s*mid-w],[len-1,s*mid-w],[len,s*mid-w+1],[len,s*mid+w-1],[len-1,s*mid+w],[-1,s*mid+w]]]));
    const from=v=>Math.abs(Math.abs(v)-mid),line=w=>{ for (const s of [-1,1]) for (const q of [-1,1]) creases.push([[-far,s*mid+q*w],[far,s*mid+q*w]]); };
    if (!clip) {
      line(P.neck);
      slabs.push({region:mine,z0:low,z1:top});
      slabs.push({region:difference(arm(P.half,P.length),rect(-far,-far,0,far)),z0:(u,v)=>Math.max(0,from(v)-P.neck),z1:P.top});
    } else {
      const g=P.fit,w=P.half+g,n=P.neck+g,slot=intersection(mine,union(...[-1,1].map(s=>rect(-1,s*mid-w,P.length+.4,s*mid+w))));
      const lips=difference(slot,union(...[-1,1].map(s=>rect(-1,s*mid-n-.3,far,s*mid+n+.3))));
      slabs.push({region:difference(mine,slot),z0:low,z1:top},{region:slot,z0:P.top+g,z1:top},
        {region:lips,z0:0,z1:(u,v)=>from(v)-n});
    }
    return stack(slabs,{creases});
  }
  const names=["Round key","Square key","Clover key","Ring","Clip"];
  function parts(layout,c) {
    const C=PuzzleLab.colors,hue=[C[3],C[0],C[1]],mid=m=>{ const {lo,size}=PuzzleGeometry.bounds(m.v); return lo.map((x,i)=>x+size[i]/2); };
    const keys=range(3).map(i=>{ const m=key(layout,i,c),[x,y,z]=mid(m); return PuzzleGeometry.part(names[i],m,hue[i],[x-D.pitch/2,y,z+layer(i)]); });
    return [...keys,...[false,true].map(q=>{ const m=half(layout,c,q); return PuzzleGeometry.part(names[q?4:3],m,PuzzleLab.dark,mid(m)); })];
  }
  // The ring stands upright round the keys, its middle over x = 0.
  const ring=(layout,h)=>({rotate:Math.PI/2,axis:[0,1,0],pivot:[0,0,0],dx:-D.throat/2,dy:shift(layout.levels,h),dz:(3*D.thick+2*D.air)/2});
  globalThis.KeyBunchMesh={D,open,joint,side,layer,shift,outline,key,half,parts,ring,names,bows};
})();
