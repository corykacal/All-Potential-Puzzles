// Printed parts for Latchkey, in mm. Two plates, shaped like a padlock, print flat with their walls up and are
// pegged back to back. The key prints lying down. The keyhole, a raised rim round the way out in the colour of
// the key, prints face down with its pegs up. The world has the middle of the plate at z = 0, the front walls up,
// the key's round head on top and the bow of the padlock towards +y.
(() => {
  "use strict";
  if (!globalThis.PuzzleSolid && typeof require==="function") require("../../../docs/solid.js");
  const {union,difference,offset,rect,disc,stack}=PuzzleSolid;
  const U=14;                      // one square of the plate. Large, so that the foot of the key is wide and does not tip (see Friction in the README)
  const Z={plate:3,wall:5,arm:5.4};  // thickness of a plate, height of a wall, height of an arm
  const SLOT=4.8, HOLE=U/2+.05, ROUND=9.3, tip=1.5*U-.25, edge=1.4, END=2.5;
  const HEAD={r:13,high:5.6,cap:1.2}, TIP=5;  // the flat round head just above the front walls, and how far the back arm stands out past the back walls
  // Walls of 4 mm let a loose key roll 28 degrees and duck one side of an arm under a wall. 5 mm stops that.
  // c is the gap per side. Everything that moves belongs to the key.
  const sizes=c=>({shaft:SLOT-c-.25,wide:U/2-.05-c,reach:1.5*U-.65-c,heel:U/2-.35-c,gap:2*Z.plate+Z.wall+2*(c+.05),c});
  const mid=(N,i)=>(i-(N-1)/2)*U;
  const square=(N,x,y,r)=>rect(mid(N,x)-r,mid(N,y)-r,mid(N,x)+r,mid(N,y)+r);
  const DX=[0,1,0,-1],DY=[1,0,-1,0];
  const rounded=(region,r)=>offset(offset(region,-r,12),r,12);
  // A hole is 6 mm across the flats, always. A peg is 0.17 mm loose on every side and grips with three thin ribs
  // that overlap the hole by 0.1 mm. The ribs stop short of the ends, so the first 1.2 mm of a peg drops in freely.
  const PEG=.34, hexagon=(x,y,a)=>[Array.from({length:6},(_,i)=>{ const t=(i+.5)*Math.PI/3,r=a/Math.sqrt(3); return [x+r*Math.cos(t),y+r*Math.sin(t)]; })];

  const ribbed=(x,y,size=6)=>union(hexagon(x,y,size-PEG),...[0,1,2].map(k=>{ const t=k*2*Math.PI/3,c=Math.cos(t),s=Math.sin(t),r=size/2; return [[[r-.5,-.9],[r+.1,-.3],[r+.1,.3],[r-.5,.9]].map(([a,q])=>[x+a*c-q*s,y+a*s+q*c])]; }));

  // The slot, one bar per pair of joined squares, and the wide keyhole.
  function opening(b) {
    const {N}=b,bars=[];
    for (let y=0;y<N;y++) for (let x=0;x<N;x++) if (b.slot[y*N+x]) {
      if (b.slot[y*N+x+1]) bars.push(rect(mid(N,x)-SLOT,mid(N,y)-SLOT,mid(N,x+1)+SLOT,mid(N,y)+SLOT));
      if (b.slot[(y+1)*N+x]) bars.push(rect(mid(N,x)-SLOT,mid(N,y)-SLOT,mid(N,x)+SLOT,mid(N,y+1)+SLOT));
    }
    const x=mid(N,b.e%N),y=mid(N,Math.floor(b.e/N)),u=DX[b.ed],v=DY[b.ed];
    const at=(a,s)=>[x+a*u+s*v,y+a*v-s*u],[p,q]=[at(0,-HOLE),at(tip,HOLE)];
    const hole=rect(Math.min(p[0],q[0]),Math.min(p[1],q[1]),Math.max(p[0],q[0]),Math.max(p[1],q[1]));
    return union(rounded(union(...bars),1.5),hole,disc(x,y,ROUND,64));
  }
  const corners=N=>[[0,0],[N-1,0],[N-1,N-1],[0,N-1]];
  // The rim stands on every square round the way out but the one where the slot comes in. None of them can ever be slot.
  const rimSquares=b=>{ const u=[b.N,1,-b.N,-1][b.ed],v=[1,b.N,1,b.N][b.ed]; return [b.e-u,b.e-u+v,b.e-u-v,b.e+v,b.e-v,b.e+u+v,b.e+u-v,b.e+2*u+v,b.e+2*u,b.e+2*u-v].filter(p=>!b.slot[p]); };
  // The keyhole has the outline of the key seen from above, a round end and a straight bar. Measured along and across
  // from the round end. lean.cpp holds the same numbers.
  const RIM={head:1.5*U-.4,room:12.4,half:U/2+.2,end:1.5*U,neck:[0,14.6],foot:[30.2,14.6]};
  function rimShape(b) {
    const A=[b.N,1,-b.N,-1],R=RIM,[[a0,s0],[a1,s1]]=[R.neck,R.foot],gate=[0,1,2,3].filter(d=>d!==b.ed && b.slot[b.e+A[d]]).map(d=>{ const q=(d-b.ed+4)%4; return q===2?rect(-2*U,-R.half,0,R.half):q===1?rect(-R.half,-2*U,R.half,0):rect(-R.half,0,R.half,2*U); });
    return rounded(difference(union(disc(0,0,R.head,72),[[[a0,-s0],[a1,-s1],[a1,s1],[a0,s0]]]),disc(0,0,R.room,48),rect(0,-R.half,R.end,R.half),...gate),.8);
  }
  // From (along, across) measured at the round end of the keyhole to the plate.
  function local(b) { const x=mid(b.N,b.e%b.N),y=mid(b.N,Math.floor(b.e/b.N)),u=DX[b.ed],v=DY[b.ed]; return region=>region.map(l=>l.map(([a,s])=>[x+a*u-s*v,y+a*v+s*u])); }
  const pins=[[12,12.2],[12,-12.2],[26.3,0]],PIN=6;
  // The two squares beside the front arm when the key stands at u. At the start each gets an arrowhead, cut 0.6 mm
  // into the plate or the top of a wall, that points the same way as the arms. They are never slot.
  const marks=(b,u=b.start)=>{ const p=u>>3,d=u>>1&3,A=[b.N,1,-b.N,-1]; return [p+A[d]+A[d+1&3],p+A[d]-A[d+1&3]]; };
  const arrow=(b,p)=>{ const d=b.start>>1&3,u=DX[d],v=DY[d]; return [[[3.2,0],[-2.4,3.6],[-2.4,-3.6]].map(([a,s])=>[mid(b.N,p%b.N)+a*u-s*v,mid(b.N,Math.floor(p/b.N))+a*v+s*u])]; };
  // The bow of the padlock. It is part of both plates, lies outside the grid and touches nothing that moves.
  const bow=(N,from=-6)=>{ const half=N*U/2+edge,w=12+N*2.4,h=half+27; return difference(rounded(rect(-w,half+from-10,w,h),w*.72),rounded(rect(10-w,half+from-20,w-10,h-10),w*.72-10),rect(-half,-half,half,half+from)); };
  function plate(b,face) {
    const {N}=b,half=N*U/2+edge,F=b.F[face],dock=rimSquares(b);
    const list=[]; for (let p=0;p<N*N;p++) if (F[p] && !(face && dock.includes(p))) list.push(square(N,p%N,Math.floor(p/N),U/2));
    const walls=offset(offset(union(...list),-1.9,12),1.7,12);
    const outline=union(rounded(rect(-half,-half,half,half),6),bow(N)),holes=[...corners(N).map(([x,y])=>hexagon(mid(N,x),mid(N,y),6)),...pins.map(([a,q])=>local(b)(hexagon(a,q,PIN)))];
    // The back plate is printed walls up and then turned over.
    const turn=r=>face?r:r.map(l=>l.map(([x,y])=>[x,-y]).reverse());
    const base=turn(difference(outline,opening(b),...holes)),W=turn(walls),low=turn(difference(walls,...holes));
    const all=face?marks(b):[],cuts=on=>union(...all.filter(p=>!!F[p]===on).map(p=>arrow(b,p))),deep=.6,top=Z.plate+Z.wall;
    // A mark is a shallower copy of the same slab, then the full slab with the arrowhead left out.
    const slab=(region,z0,z1,c0,c1,cut)=>cut.length?[{region,z0,z1:z1-deep-.03,c0,c1:Math.max(0,c1-deep)},{region:difference(region,cut),z0,z1,c0,c1,rim:region}]:[{region,z0,z1,c0,c1}];
    return stack([...slab(base,0,Z.plate,.4,.4,cuts(false)),{region:low,z0:Z.plate,z1:5.6},...slab(W,5.6,top,0,.8,cuts(true)),{region:turn(bow(N,.4)),z0:Z.plate-.4,z1:top,c1:2}]);
  }
  // The rim, face down.
  function keyhole(b) {
    const at=local(b),turn=r=>at(r).map(l=>l.map(([x,y])=>[x,-y]).reverse()),h=Z.wall,peg=(a,q,grip)=>turn(grip?ribbed(a,q,PIN):hexagon(a,q,PIN-PEG));
    return stack([{region:turn(rimShape(b)),z0:0,z1:h,c0:.8},...pins.flatMap(([a,q])=>[{region:peg(a,q),z0:h-.4,z1:h+2*Z.plate-.4,c1:.5},{region:peg(a,q,1),z0:h-.4,z1:h+2*Z.plate-1.6,c1:.5}])]);
  }
  // Seen lying down: x runs along the arms, y along the shaft, z through the key.
  function key(c) {
    const s=sizes(c),g=s.gap/2,t=2*s.wide,top=g+Z.arm,line=s.wide-1.9-s.heel;
    // Each arm stands on a full foot round the shaft, cut back only at its corners so that it can turn between walls.
    // The free ends are round, like the bit of a key.
    const bit=y=>union(rect(-s.heel,y,s.reach-END,y+Z.arm),rect(s.reach-END-1,y+END,s.reach,y+Z.arm-END),disc(s.reach-END,y+END,END,32),disc(s.reach-END,y+Z.arm-END,END,32));
    // The back arm stands out past the back walls, so a finger and thumb can hold its flat sides there when the key is
    // pulled out. It is cut with teeth like a key. They and the two grooves in the front arm are only for looks.
    const low=difference(union(rect(-s.heel,-top-TIP,s.reach-END,-g),rect(s.reach-END-1,-top-TIP+END,s.reach,-g-END),disc(s.reach-END,-top-TIP+END,END,32),disc(s.reach-END,-g-END,END,32)),
      ...[2.5,8.5,14].map((x,i)=>[[[x-.9,-top-TIP+2.6-i%2*.8],[x-3.2,-top-TIP-.1],[x+3.2,-top-TIP-.1],[x+.9,-top-TIP+2.6-i%2*.8]].reverse()]));
    const high=bit(g),neck=union(high,rect(STUB[0],top-1,STUB[1],top+HEAD.high-HEAD.cap-.2));
    const shaft=rect(-s.shaft,-g-3,s.shaft,g+3),heel=x=>Math.max(0,line-x);
    const arm=(region,rim=region)=>({region,z0:heel,z1:(x,y)=>t-heel(x,y),c0:.5,c1:.5,rim});
    const cut=2.6,k=s.shaft-cut;   // cut so far that the corners of the shaft turn inside the slot
    return stack([arm(low),arm(neck),
      {region:difference(shaft,low,high),z0:s.wide-s.shaft,z1:s.wide+s.shaft,c0:cut,c1:cut,rim:shaft}],
      {creases:[...[-k,k].map(x=>[[x,-g-3],[x,g+3]]),[[line,-top-TIP-1],[line,top+HEAD.high]]]});
  }
  // The stub on the front arm and the hole for it in the head. The corners at the heel end are cut like those of the arm.
  const STUB=[-3.6,6];
  const stub=(s,grow)=>{ const line=s.wide-1.9-s.heel,[a,b]=[STUB[0]-grow,STUB[1]+grow],w=s.wide+grow,e=w-(line-a)+grow*.4; return [[[a,-e],[line,-w],[b,-w],[b,w],[line,w],[a,e]]]; };
  // The head, seen from above: x along the arms. Round, with an eye, 0.4 mm above the walls. It prints
  // with its top face down. A pocket in it grips the stub with six thin ribs.
  function head(c) {
    const s=sizes(c),w=s.wide+PEG/2,rib=(x,y,u,v)=>{ const at=(a,q)=>[x+a*u-q*v,y+a*v+q*u]; return [[at(-.4,-.9),at(.27,-.3),at(.27,.3),at(-.4,.9)]]; };
    const ribs=[rib(1,-w,0,1),rib(4,-w,0,1),rib(1,w,0,-1),rib(4,w,0,-1),rib(STUB[1]+PEG/2,3,-1,0),rib(STUB[1]+PEG/2,-3,-1,0)];
    const round=disc(0,0,HEAD.r,96),open=stub(s,PEG/2),eye=disc(-8.3,0,2.7,32),full=difference(round,open,eye),grip=union(full,...ribs);
    const solid=difference(round,eye),h=HEAD.high;
    return stack([{region:solid,z0:0,z1:HEAD.cap,c0:.5},{region:grip,z0:HEAD.cap-.01,z1:h-1,rim:full},{region:full,z0:h-1.01,z1:h,c1:.5}]);
  }
  const peg=()=>stack([{region:hexagon(0,0,6-PEG),z0:0,z1:10.8,c0:.5,c1:.5},{region:ribbed(0,0),z0:1.2,z1:9.6,c0:.5,c1:.5}]);
  function parts(b,p) {
    const G=PuzzleGeometry,C=PuzzleLab.colors,h=Z.plate+Z.wall,list=[];
    const put=(name,mesh,color,at,invert)=>{ const {lo,size}=G.bounds(mesh.v); list.push(G.part(name,mesh,color,at||lo.map((x,i)=>x+size[i]/2),0,invert)); };
    put("Key",key(p.clearance),C[0]);
    put("Head",head(p.clearance),C[0],[0,0,HEAD.high/2],true);
    // The bow of the padlock moves the middle of a plate off the middle of the grid. The back plate is turned over.
    for (const face of [1,0]) { const mesh=plate(b,face),{lo,size}=G.bounds(mesh.v),y=lo[1]+size[1]/2; put(face?"Front plate":"Back plate",mesh,C[face?1:3],[0,face?y:-y,face?h/2:-h/2],!face); }
    { const mesh=keyhole(b),{lo,size}=G.bounds(mesh.v); list.push(G.part("Keyhole",mesh,C[0],[lo[0]+size[0]/2,-lo[1]-size[1]/2,h-size[2]/2],0,true)); }
    const one=peg(); corners(b.N).forEach(([x,y],i)=>put("Peg "+(i+1),one,PuzzleLab.dark,[mid(b.N,x),mid(b.N,y),0]));
    return list;
  }
  globalThis.LatchkeyMesh={U,Z,HEAD,STUB,TIP,head,SLOT,HOLE,ROUND,tip,edge,sizes,mid,parts,plate,key,keyhole,rimSquares,rimShape,RIM,bow,marks,local,peg,opening,DX,DY};
})();
