// Bridges: a one-piece track, 22 captive pucks, 6 pegs and 4 plug-in bridges.
(() => {
  "use strict";
  const G=PuzzleGeometry, P=()=>globalThis.PuzzleSolid, N=12, K=3, S=22, BRIDGES=4;
  const deg=Math.PI/180, color=i=>PuzzleLab.colors[i];

  // The crossings are k slots apart on both rings when cos(theta)=D/2R and
  // 2*theta=k*360/N. Here k=3 and N=12, so theta=45 and the tracks cross at 90.
  // A square-symmetric puck then keeps its flats along either track.
  function dims({pitch,gap}) {
    const R=pitch/2/Math.sin(Math.PI/N), D=2*R*Math.cos(K*Math.PI/N);
    const half=.465*pitch, flat=.165*pitch;       // octagon: half width, half of each flat
    // Rim height, 45 degree lip, straight top. At a crossing only the four cut
    // corners of a puck lie under the lip, so the lip has to reach deep.
    const floor=2.4, rim=2.5, lip=.21*pitch, land=.8, hole=.15*pitch;
    const top=floor+rim+.2+lip+land, leg=half+4.4, edge=leg+5.2;
    return {pitch,gap,R,D,half,flat,floor,rim,lip,land,top,leg,edge,
      neck:half-lip, rise:1.8, almond:3, hole, deep:7.2, stem:hole-.15, stemLength:6.8, peg:.25*pitch, pegHeight:11,
      // A bridge fills the space between two resting pegs but for 1/20 pitch a side.
      thick:.4*pitch, span:3.6, beam:5, pin:2.5, pinLength:6.5, socket:6.8, fit:.15,
      size:[D+2*(R+edge),2*(R+edge)]};
  }
  // Place i of a ring, fractional during a turn.
  function pose(ring,i,{R,D}) {
    const a=(-45+30*i)*deg, x=-D/2+R*Math.cos(a), y=R*Math.sin(a);
    return ring?[-x,-y,a+Math.PI]:[x,y,a];
  }
  function slotPose(s,d) {
    if (s<N) return pose(0,s,d);
    return pose(1,s<N+2?s-N+1:s-N+2,d);
  }

  // Octagon offset inward by d. Forty-eight points, corners included.
  function octagon(half,flat,d=0) {
    const w=half-d, c=flat-d*Math.tan(Math.PI/8);
    const corners=[[w,-c],[w,c],[c,w],[-c,w],[-w,c],[-w,-c],[-c,-w],[c,-w]];
    return corners.flatMap((a,i)=>{
      const b=corners[(i+1)%8];
      return G.range(6).map(j=>a.map((x,k)=>x+(b[k]-x)*j/6));
    });
  }
  function puck(d) {
    const o=x=>octagon(d.half,d.flat,x), outer=o(0), high=d.top-d.floor+d.rise;
    const hole=r=>outer.map(p=>{const n=Math.hypot(...p); return p.map(x=>x*r/n);});
    return G.loft([o(.4),0],[outer,.4],[outer,d.rim],[o(d.lip),d.rim+d.lip],[o(d.lip),high-.5],[o(d.lip+.5),high],
      [hole(d.hole+.5),high],[hole(d.hole),high-.5],[hole(d.hole),high-d.deep]);
  }
  // Printed head down. The head rests on the puck.
  const peg=d=>G.loft([G.circle(d.peg-.5),0],[G.circle(d.peg),.5],[G.circle(d.peg),d.pegHeight],
    [G.circle(d.stem),d.pegHeight],[G.circle(d.stem),d.pegHeight+d.stemLength-.5],[G.circle(d.stem-.5),d.pegHeight+d.stemLength]);
  // Printed upside down, so the legs rise from the beam.
  function bridge(d) {
    const {rect,union,layers}=P(), y=d.thick/2, pair=(a,b,h)=>union(rect(a,-h,b,h),rect(-b,-h,-a,h));
    const z1=d.beam,z2=z1+d.span,z3=z2+d.pinLength;
    return layers([{z0:0,z1,region:rect(-d.leg-4,-y,d.leg+4,y)},
      {z0:z1,z1:z2,region:pair(d.leg-4,d.leg+4,y)},
      {z0:z2,z1:z3-.6,region:pair(d.leg-d.pin,d.leg+d.pin,y)},
      {z0:z3-.6,z1:z3,region:pair(d.leg-d.pin+.5,d.leg+d.pin-.5,y-.5)}]);
  }

  const ringBand=(d,side,inner,outer)=>{
    const {disc,difference}=P();
    return difference(disc(side*d.D/2,0,outer,96),disc(side*d.D/2,0,inner,96));
  };
  const hull=(d,inset=0)=>{
    const r=d.R+d.edge-inset, x=d.D/2;
    return [[...G.range(73).map(i=>[x+r*Math.cos((i/72-.5)*Math.PI),r*Math.sin((i/72-.5)*Math.PI)]),
      ...G.range(73).map(i=>[-x-r*Math.cos((i/72-.5)*Math.PI),-r*Math.sin((i/72-.5)*Math.PI)])]];
  };
  // Opening of both tracks with its walls moved inward by x.
  // The curve adds a little at the outer corners of a puck.
  function track(d,x) {
    const w=d.half+d.gap-x;
    return P().union(ringBand(d,-1,d.R-w,d.R+w+.15),ringBand(d,1,d.R-w,d.R+w+.15));
  }
  // A raised almond fills the eye and stands above the low pucks. Its tips
  // point at the crossings. Only the six goal slots border it.
  const almond=(d,inset=0)=>{
    const r=d.R-d.neck-1.2-inset;
    return P().intersection(P().disc(-d.D/2,0,r,96),P().disc(d.D/2,0,r,96));
  };
  function gate({ring,gate},d,region) {
    const [x,y,a]=pose(ring,gate+.5,d);
    return P().transform(region,{rotate:a,dx:x,dy:y});
  }
  function board(d,sockets) {
    const {rect,union,difference,transform,layers}=P();
    const q=d.pin+d.fit, t=d.thick/2+d.fit, hole=union(rect(d.leg-q,-t,d.leg+q,t),rect(-d.leg-q,-t,-d.leg+q,t));
    const holes=union(...sockets.map(s=>gate(s,d,hole)));
    // One wide place, half a step off the resting places. At rest each puck
    // there is still held by the lips on its other half.
    const [x,y,a]=pose(0,7.5,d), port=transform([octagon(d.half+d.gap,d.flat+d.gap/2)],{rotate:a,dx:x,dy:y});
    const z=d.floor+d.rim+.2, slabs=[{z0:0,z1:.4,region:hull(d,.4)},{z0:.4,z1:d.floor,region:hull(d)},
      {z0:d.floor,z1:z,region:difference(hull(d),track(d,0))}];
    const n=12, bottom=d.top-d.socket;
    const cuts=[z,...G.range(n).map(i=>z+d.lip*(i+1)/n),d.top-.5,d.top].concat(bottom>z?[bottom]:[]).sort((a,b)=>a-b)
      .filter((v,i,all)=>!i || v-all[i-1]>1e-6);
    if (bottom<=z) {
      slabs.pop();
      slabs.push({z0:d.floor,z1:bottom,region:difference(hull(d),track(d,0))},
        {z0:bottom,z1:z,region:difference(hull(d),track(d,0),holes)});
    }
    for (let i=1;i<cuts.length;i++) {
      const lo=cuts[i-1], hi=cuts[i];
      // Keep each step outside the ideal 45 degree face.
      const inset=Math.min(d.lip,Math.max(0,lo-z));
      const body=hull(d,hi>d.top-1e-6?.5:0), cut=[track(d,inset),port];
      slabs.push({z0:lo,z1:hi,region:difference(body,...cut,...(hi>bottom+1e-6?[holes]:[]))});
    }
    slabs.push({z0:d.top-.5,z1:d.top+d.almond-.6,region:almond(d)},
      {z0:d.top+d.almond-.6,z1:d.top+d.almond,region:almond(d,.6)});
    return layers(slabs);
  }

  const identity=(p,center,rotate=0)=>({...p,center,rotate});
  // parts are [board, 22 pucks, 6 pegs, 4 bridges].
  function place(parts,poses,pegs) {
    return parts.map((p,i)=>{
      if (i===0 || i>S+6) return p;
      const [x,y,a]=poses[i<=S?i-1:pegs[i-S-1]];
      return identity(p,[x,y,p.center[2]],a);
    });
  }
  function parts(layout,d) {
    const all=PuzzleLab.engines.bridges.model.sockets;
    const list=[G.part("Track",board(d,all),PuzzleLab.dark,[0,0,(d.top+d.almond)/2])];
    const body=puck(d), high=d.top-d.floor+d.rise;
    for (let s=0;s<S;s++) {
      const [x,y,a]=slotPose(s,d);
      list.push(G.part("Puck "+(s+1),body,color(1),[x,y,d.floor+high/2],a));
    }
    const post=peg(d), pz=d.top+d.rise+(d.pegHeight-d.stemLength)/2;
    layout.start.forEach((s,i)=>{
      const [x,y,a]=slotPose(s,d);
      list.push(G.part("Peg "+(i+1),post,color(0),[x,y,pz],a,true));
    });
    const arch=bridge(d), az=d.top+(d.span+d.beam-d.pinLength)/2;
    for (let i=0;i<BRIDGES;i++) {
      const b=layout.bridges[i];
      const [x,y,a]=b?pose(b.ring,b.gate+.5,d):[(i-2.5)*50,-d.size[1]/2-10,0];
      list.push(G.part("Bridge "+(i+1),arch,color(3),b?[x,y,az]:[x,y,(d.beam+d.span+d.pinLength)/2],a,!!b));
    }
    return list;
  }
  const feet=(b,d)=>[-d.leg,d.leg].map(x=>gate(b,d,P().rect(x-d.pin,-d.thick/2,x+d.pin,d.thick/2))[0]);
  const footprint=(b,d)=>gate(b,d,P().rect(-d.leg-4,-d.thick/2,d.leg+4,d.thick/2))[0];
  const outline=d=>[...hull(d),...track(d,d.lip),...almond(d)];
  globalThis.BridgesMesh={dims,pose,slotPose,parts,place,footprint,feet,outline,octagon,gate,track,almond};
})();
