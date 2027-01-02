// Printed parts for Key Bunch, in mm. Keys print flat as they lie in the bunch.
// The two halves of the ring print lying down, so the ring's axis is upright.
//
// A key lies along x, its bow at x < 0, stop s from s*pitch to (s+1)*pitch.
// Teeth point to +y and -y. Keys are stacked in z and ride on each other in
// dovetails along y = 0, so they can only slide lengthwise. The gold key lies on
// top. The other two keys end in one tooth too tall for the ring, so they stay.
(() => {
  "use strict";
  if (!globalThis.PuzzleSolid && typeof require==="function") require("../../../docs/solid.js");
  const {union,difference,intersection,disc,rect,offset,transform,distance,stack}=PuzzleSolid;
  const range=n=>Array.from({length:n},(_,i)=>i);
  // core: half height of the bare blade. step: one tooth step. thick: one key.
  const D={pitch:9,step:4,core:5,ramp:{run:2.5,rise:1.3},bevel:.7,end:{length:7,extra:1.5},thick:6,air:.1,throat:7,
    rib:{half:1.6,straight:.8,top:2,edge:.3,from:[41,43],lead:1.2},gap:.3,relief:{depth:.4,runner:4},
    wall:8.5,ear:{out:5,half:8,round:5},foot:.4,peg:{neck:1.1,half:2.4,top:4,length:5,fit:.15,roof:.2,in:.4,rib:.25,lead:.5}};
  // ramp: the flank of a tooth is upright and never lifts the ring. Only its corner
  // slopes, at 27 degrees from the sliding way, for a ring held a little low. from: the rails reach back under the bows, which
  // keeps the guide long against a finger off its line. relief: the faces between
  // the keys touch on two narrow runners beside the rail, not all over.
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
  // Five points with round tips. One points at the ring, so the groove leaves
  // through the dent on the far side and not through a thin tip.
  function star(R,r,k,n=5) {
    const tip=range(5).map(i=>Math.PI*(.4*i+1.2)),out=[];
    for (const t of tip) {
      const P=[R*Math.cos(t),R*Math.sin(t)],A=t-Math.PI/5,B=t+Math.PI/5,a=[r*Math.cos(A),r*Math.sin(A)],b=[r*Math.cos(B),r*Math.sin(B)];
      const u=Math.atan2(P[1]-a[1],P[0]-a[0])-Math.PI/2,w=Math.atan2(b[1]-P[1],b[0]-P[0])-Math.PI/2; let d=w-u; while (d<0) d+=2*Math.PI;
      // The tip is an arc of radius k that touches both sides of the point.
      const half=Math.atan2(r*Math.sin(Math.PI/5),R-r*Math.cos(Math.PI/5)),q=R-k/Math.sin(half),c=[q*Math.cos(t),q*Math.sin(t)];
      out.push(a,...range(n+1).map(i=>[c[0]+k*Math.cos(u+d*i/n),c[1]+k*Math.sin(u+d*i/n)]));
    }
    return [out];
  }
  // A clover, a square and a star, so that the keys differ in one colour too. The
  // clover stands high enough to show behind the star.
  // No hole may cross the groove, or strands of its roof would end in mid air.
  const clover=[90,210,330].map(d=>[11*Math.cos(d*Math.PI/180),11*Math.sin(d*Math.PI/180)]);
  const bows=[
    {at:[-24,26],neck:-43,make:()=>[union(disc(0,0,8,24),...clover.map(([x,y])=>disc(x,y,10.5,40))),clover.flatMap(([x,y])=>disc(x,y,5.2,28))]},
    {at:[-26,-12],neck:-30,make:()=>[pill(0,0,38,38,3),pill(-1,-5,17,17,1.5)]},
    {at:[-47,0],neck:-62,make:()=>[star(27,13,2.4),[]]}
  ];
  // Teeth in one walk: out along the upper edge, back along the lower one. Tooth
  // s runs from x[s] to x[s+1].
  function edge(heights,x,{run,rise}) {
    const out=[[-3,heights[0]]]; let old=heights[0];
    heights.forEach((h,s)=>{
      if (h>old) out.push([x[s],old],[x[s],h-rise],[x[s]+run,h]);
      else if (h<old) out.push([x[s]-run,old],[x[s],old-rise],[x[s],h]);
      old=h;
    });
    const end=x[heights.length]; out.push([end-run,old],[end,old-rise]);
    return out;
  }
  function outline(key,i,levels) {
    // The last tooth of the other two keys, up on one and down on the other. The ring
    // would have to go one step further than any key allows.
    const n=key.lo.length,x0=range(n+1).map(s=>s*D.pitch),tall=D.core+levels*D.step+D.end.extra,last=up=>i===2?[]:[(i===0)===up?tall:D.core],xs=i===2?x0:[...x0,n*D.pitch+D.end.length];
    const up=edge([...key.lo.map(l=>D.core+l*D.step),...last(true)],xs,D.ramp),low=edge([...key.hi.map(h=>D.core+(levels-1-h)*D.step),...last(false)],xs,D.ramp).map(([x,y])=>[x,-y]);
    const blade=[[...low,...up.reverse()]],[x,y]=bows[i].at,[bow,hole]=bows[i].make().map(r=>transform(r,{dx:x,dy:y}));
    // The shoulder stops the ring at home, whether it is high or low.
    const H=D.core+(levels-1)*D.step/2+2.5,shoulder=box(-6.5,-H,-.6,H,1.6);
    const neck=box(bows[i].neck,-D.core,2,D.core,1),arm=y?[box(-20,Math.min(0,y),-4,Math.max(0,y),2)]:[];
    return difference(union(blade,bow,neck,shoulder,...arm),hole);
  }
  function key(layout,i,c) {
    const o=outline(layout.keys[i],i,layout.levels),T=D.thick,r=D.rib,end=layout.stops*D.pitch,far=200,k=D.bevel;
    const strip=(a,b)=>union(rect(-far,-b,far,-a),rect(-far,a,far,b)),band=w=>rect(-far,-w,far,w);
    const d=distance(o),fall=(x,y)=>{ const e=d(x,y); return e>k-.02?0:k-e; },low=fall,top=(x,y)=>T-fall(x,y);
    const slabs=[],creases=offset(o,-k,8).map(l=>[...l,l[0]]),line=y=>creases.push([[-far,y],[far,y]],[[-far,-y],[far,-y]]);
    // Under another key only the runners stay at full height.
    const E=D.relief,wide=i<2?E.runner:far,flat=(x,y)=>top(x,y)-E.depth; if (i<2) slabs.push({region:difference(o,band(wide)),z0:low,z1:flat});
    if (i>0) {
      const g0=r.half+joint(c),lip=r.straight-D.air,roof=r.top+D.gap,g1=g0+roof-lip,m=D.foot; line(g0+m);
      slabs.push({region:intersection(o,strip(g1,wide)),z0:low,z1:top},{region:intersection(o,band(g1)),z0:roof,z1:top},
        {region:intersection(o,strip(g0,g1)),z0:(x,y)=>Math.max(0,m-(Math.abs(y)-g0)),z1:(x,y)=>lip+Math.abs(y)-g0});
    } else slabs.push({region:intersection(o,band(wide)),z0:low,z1:top});
    if (i<2) {
      // The rail narrows at both ends, which leads the next key on.
      const b=r.half,w=b+r.top-r.straight-r.edge,A=-r.from[i],B=end-2,e=r.lead,n=b-.8;
      slabs.push({region:poly([A,-n],[A+e,-b],[B-e,-b],[B,-n],[B,n],[B-e,b],[A+e,b],[A,n]),z0:T-1,z1:T+r.top},
        {region:union(...[1,-1].map(q=>poly([A+e,q*b],[A+2*e,q*w],[B-2*e,q*w],[B-e,q*b]))),z0:(x,y)=>T+r.straight+Math.abs(y)-b,z1:T+r.top});
    }
    return stack(slabs,{creases});
  }
  // ---- ring --------------------------------------------------------------
  // In print: u = -z of the bunch, v = y, height = x. The halves meet at u = 0.
  // Two flared pegs hold them. Each has loose walls and three thin ribs, which
  // are wider than the slot and crush a little as the halves go together.
  function half(layout,c,clip) {
    const {y,z}=open(layout.levels,c),R=y/2+D.wall,t=D.throat,P=D.peg,mid=y/2+D.wall/2-P.in,far=60,both=[-1,1];
    // Two ears, opposite each other at mid height. Fingers on both push and lift
    // through the middle of the ring, so it does not tip and bite.
    const outer=union(disc(0,0,R,120),pill(0,0,2*(R+D.ear.out),2*D.ear.half,D.ear.round,8)),hole=rect(-z/2,-y/2,z/2,y/2),rim=[...outer,...hole],frame=difference(outer,hole),k=.8;
    const d=distance(rim),fall=(u,v)=>{ const e=d(u,v); return e>k-.02?0:k-e; },top=(u,v)=>t-fall(u,v);
    // A swollen first layer must not hold the two faces apart.
    const low=(u,v)=>Math.max(fall(u,v),D.foot-Math.abs(u));
    const mine=intersection(frame,clip?rect(0,-far,far,far):rect(-far,-far,0,far)),slabs=[],creases=offset(frame,-k,8).map(l=>[...l,l[0]]);
    const from=v=>Math.abs(Math.abs(v)-mid),along=w=>{ for (const s of both) for (const q of both) creases.push([[-far,s*mid+q*w],[far,s*mid+q*w]]); },across=u=>creases.push([[u,-far],[u,far]]);
    across(clip?D.foot:-D.foot);
    if (!clip) {
      const L=P.length,w=P.half,r=P.rib,arm=both.map(s=>[[0,s*mid-w],[L-1,s*mid-w],[L,s*mid-w+1],[L,s*mid+w-1],[L-1,s*mid+w],[0,s*mid+w]]);
      along(P.neck); along(P.neck+D.foot); across(L-P.lead);
      slabs.push({region:mine,z0:low,z1:top},{region:union(...arm.map(a=>[a])),z0:(u,v)=>Math.max(0,from(v)-P.neck),z1:u=>P.top-Math.max(0,u-L+P.lead)});
      // Two ribs on the side of the keys and one on the far side.
      for (const [q,h] of [[-1,1.95],[-1,3.35],[1,2.65]]) slabs.push({
        region:union(...both.map(s=>[[[0,s*(mid+q*w)],[L-1,s*(mid+q*w)],[L-1-P.lead,s*(mid+q*(w+r))],[0,s*(mid+q*(w+r))]]])),
        z0:(u,v)=>h-.4+from(v)-w,z1:(u,v)=>h+.4-from(v)+w});
    } else {
      const g=P.fit,w=P.half+g,n=P.neck+g*Math.SQRT2,slot=intersection(mine,union(...both.map(s=>rect(-1,s*mid-w,P.length+.4,s*mid+w))));
      const lips=difference(intersection(slot,rect(P.lead,-far,far,far)),union(...both.map(s=>rect(-1,s*mid-n-.4,far,s*mid+n+.4))));
      slabs.push({region:difference(mine,slot),z0:low,z1:top},{region:slot,z0:P.top+P.roof,z1:top},
        {region:lips,z0:0,z1:(u,v)=>from(v)-n});
    }
    return stack(slabs,{creases});
  }
  const names=["Clover key","Square key","Gold key","Ring","Clip"];
  function parts(layout,c) {
    // Matte red and blue stay quieter than the gold, and the ring is plain.
    const hue=["#b3543f","#4a7ea6",PuzzleLab.colors[0]],pale="#c3cad0",mid=m=>{ const {lo,size}=PuzzleGeometry.bounds(m.v); return lo.map((x,i)=>x+size[i]/2); };
    const keys=range(3).map(i=>{ const m=key(layout,i,c),[x,y,z]=mid(m); return PuzzleGeometry.part(names[i],m,hue[i],[x-D.pitch/2,y,z+layer(i)]); });
    return [...keys,...[false,true].map(q=>{ const m=half(layout,c,q); return PuzzleGeometry.part(names[q?4:3],m,pale,mid(m)); })];
  }
  // The ring stands upright round the keys, its middle over x = 0.
  const ring=(layout,h)=>({rotate:Math.PI/2,axis:[0,1,0],pivot:[0,0,0],dx:-D.throat/2,dy:shift(layout.levels,h),dz:(3*D.thick+2*D.air)/2});
  globalThis.KeyBunchMesh={D,open,joint,side,layer,shift,outline,key,half,parts,ring,names,bows};
})();
