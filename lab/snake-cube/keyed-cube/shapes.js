// Keyed Cube outline library. Millimetres, for a 34 mm cube. Loops are CCW.
// An outline is the FOOT of the raised peg. Hole and peg top are offsets of it,
// so one list describes both halves of a pair and they cannot drift apart.
// Every pair (i,j) is an antichain: no outline fits in another, see fit_check.py.
(() => {
  "use strict";
  const NOMINAL=34, tau=2*Math.PI;
  const turn=(p,a)=>{const c=Math.cos(a),s=Math.sin(a); return p.map(([x,y])=>[c*x-s*y,s*x+c*y]);};
  const arc=(x,y,r,n)=>Array.from({length:n},(_,i)=>[x+r*Math.cos(tau*i/n),y+r*Math.sin(tau*i/n)]);
  const poly=(n,r,a0=0)=>turn(Array.from({length:n},(_,i)=>{
    const q=r(i); return [q*Math.cos(tau*i/n),q*Math.sin(tau*i/n)];
  }),a0);
  const cross=(r,w)=>[[r,-w],[r,w],[w,w],[w,r],[-w,r],[-w,w],[-r,w],[-r,-w],[-w,-w],[-w,-r],[w,-r],[w,-w]];

  // Round each corner with an arc of radius r (outer corners) or q (inner ones).
  function soften(loop,r,q=r) {
    const out=[];
    loop.forEach((b,i)=>{
      const a=loop[(i+loop.length-1)%loop.length], c=loop[(i+1)%loop.length];
      const u=[a[0]-b[0],a[1]-b[1]], v=[c[0]-b[0],c[1]-b[1]], U=Math.hypot(...u), V=Math.hypot(...v);
      const bend=(v[0]*u[1]-v[1]*u[0])/(U*V), cos=(u[0]*v[0]+u[1]*v[1])/(U*V);
      const half=Math.acos(Math.max(-1,Math.min(1,cos)))/2, rad=bend>0?r:q;
      if (Math.PI/2-half<.15) { out.push(b); return; } // already a smooth curve
      const t=rad/Math.tan(half);
      if (t>Math.min(U,V)) throw Error("Corner radius too large for the outline.");
      const p=[b[0]+u[0]/U*t,b[1]+u[1]/U*t], e=[b[0]+v[0]/V*t,b[1]+v[1]/V*t];
      const d=rad/Math.sin(half), m=[u[0]/U+v[0]/V,u[1]/U+v[1]/V], M=Math.hypot(...m);
      const o=[b[0]+m[0]/M*d,b[1]+m[1]/M*d];
      const a0=Math.atan2(p[1]-o[1],p[0]-o[0]);
      let sweep=Math.atan2(e[1]-o[1],e[0]-o[0])-a0;
      sweep=((sweep+Math.PI)%tau+tau)%tau-Math.PI;
      const n=Math.max(2,Math.ceil(Math.abs(sweep)/.35));
      for (let k=0;k<=n;k++) out.push([o[0]+rad*Math.cos(a0+sweep*k/n),o[1]+rad*Math.sin(a0+sweep*k/n)]);
    });
    return out;
  }
  // Each side moves out by d (in if negative). Same point count, so rings loft.
  function offset(loop,d) {
    return loop.map((b,i)=>{
      const a=loop[(i+loop.length-1)%loop.length], c=loop[(i+1)%loop.length];
      const n=([x,y],[z,w])=>{const l=Math.hypot(z-x,w-y); return [(w-y)/l,(x-z)/l];};
      const p=n(a,b), q=n(b,c), k=d/(1+p[0]*q[0]+p[1]*q[1]);
      return [b[0]+k*(p[0]+q[0]),b[1]+k*(p[1]+q[1])];
    });
  }
  function moon(r,flat) {
    const a=Math.asin(flat/r), n=36, p=[];
    for (let i=0;i<=n;i++) { const t=a+(Math.PI-2*a)*i/n; p.push([r*Math.cos(t),r*Math.sin(t)-(r+flat)/2]); }
    return p;
  }
  // Sizes below were chosen by the margin search in fit_check.py --matrix.
  // turns: how many of the four quarter turns the pair accepts.
  // r, q: radii of outer and inner corners, scaled down to 0.5 and 0.9 at least
  // because the nozzle does not shrink with the cube.
  // draft: extra taper where small posts stand close to the tipping edge.
  const LIBRARY={
    S:{name:"star",           turns:4, sharp:[poly(16,i=>i%2?6.5:13.4)],               r:.8,q:1.2},
    O:{name:"circle",         turns:4, sharp:[arc(0,0,10.05,72)],                    r:0, q:0},
    Q:{name:"square",         turns:4, sharp:[poly(4,()=>8.45*Math.SQRT2,Math.PI/4)],r:.5,q:0},
    P:{name:"plus",           turns:4, sharp:[cross(11.6,3)],                       r:.8,q:1.2},
    X:{name:"diagonal cross", turns:4, sharp:[turn(cross(13,2.7),Math.PI/4)],       r:.8,q:1.2},
    D:{name:"diamond",        turns:4, sharp:[poly(4,()=>11.9)],                    r:.5,q:0},
    F:{name:"four dots",      turns:4, sharp:[0,1,2,3].map(i=>arc(...turn([[8.6,8.6]],i*Math.PI/2)[0],2.9,32)), r:0,q:0, draft:.35},
    T:{name:"triangle",       turns:1, sharp:[poly(3,()=>13.4,Math.PI/2).map(([x,y])=>[x,y-3.2])], r:.8,q:0},
    M:{name:"half moon",      turns:1, sharp:[moon(11.7,-2.6)],                     r:.8,q:0}
  };
  // The default set: a star and five that differ most, by margin and by thumb.
  const SIX=["S","O","Q","P","F","M"], FOURFOLD=["S","O","Q","P","F","X"];
  const ID=Object.fromEntries(Object.entries(LIBRARY).flatMap(([k,v])=>[[k,k],[v.name,k]]));
  const id=key=>{ if (!ID[key]) throw Error("Unknown shape "+key+"."); return ID[key]; };
  // Loops of the peg foot for a cube of the given side, moved out by grow.
  function outline(key,{side=NOMINAL,grow=0,quarter=0}={}) {
    const s=LIBRARY[id(key)], k=side/NOMINAL, c=Math.max(k,.76);
    return s.sharp.map(l=>{
      const p=soften(turn(l,quarter*Math.PI/2).map(([x,y])=>[x*k,y*k]),s.r && Math.max(.5,s.r*c),s.q*c);
      return grow?offset(p,grow):p;
    });
  }
  globalThis.KeyedShapes={NOMINAL,LIBRARY,SIX,FOURFOLD,id,outline,offset};
})();
