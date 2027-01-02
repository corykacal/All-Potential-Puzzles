// Printed parts for Latchkey, in mm. Two plates print flat with their walls up
// and are pegged back to back. The key prints lying down. The dock, a raised
// frame round the keyhole in the key's own colour, prints face down with its
// pegs up. The world has the middle of the plate at z = 0, the front walls up
// and the key's ring on top.
(() => {
  "use strict";
  if (!globalThis.PuzzleSolid && typeof require==="function") require("../../../docs/solid.js");
  const {union,difference,offset,rect,disc,stack}=PuzzleSolid;
  const U=10;                      // one square of the plate
  const Z={plate:3,wall:5,arm:6};  // thickness of a plate, height of a wall, height of an arm
  const SLOT=3.6, HOLE=5.05, ROUND=5.6, tip=14.75, edge=1.4, END=2.5;
  // Walls of 4 mm let a loose key roll 28 degrees and duck one side of an arm under a wall. 5 mm stops that.
  // c is the gap per side. Everything that moves belongs to the key.
  const sizes=c=>({shaft:SLOT-c-.25,wide:4.95-c,reach:14.35-c,gap:2*Z.plate+Z.wall+2*(c+.05),c});
  const mid=(N,i)=>(i-(N-1)/2)*U;
  const square=(N,x,y,r)=>rect(mid(N,x)-r,mid(N,y)-r,mid(N,x)+r,mid(N,y)+r);
  const DX=[0,1,0,-1],DY=[1,0,-1,0];
  const rounded=(region,r)=>offset(offset(region,-r,12),r,12);
  // Width across the flats: 6 mm for a hole. A peg is 0.17 mm loose on every side and grips with three thin ribs
  // that overlap the hole by 0.1 mm. The ribs stop short of the ends, so the first 1.2 mm of a peg drops in freely.
  const PEG=5.66, hexagon=(x,y,a)=>[Array.from({length:6},(_,i)=>{ const t=(i+.5)*Math.PI/3,r=a/Math.sqrt(3); return [x+r*Math.cos(t),y+r*Math.sin(t)]; })];

  const ribbed=(x,y)=>union(hexagon(x,y,PEG),...[0,1,2].map(k=>{ const t=k*2*Math.PI/3,c=Math.cos(t),s=Math.sin(t); return [[[2.5,-.9],[3.1,-.3],[3.1,.3],[2.5,.9]].map(([a,q])=>[x+a*c-q*s,y+a*s+q*c])]; }));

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
  // Squares of the dock: both sides of the keyhole, and the three behind it. None of them can ever be slot.
  const dockSquares=b=>{ const u=[1*b.N,1,-b.N,-1][b.ed],v=[1,b.N,1,b.N][b.ed]; return [b.e+u+v,b.e+u-v,b.e+2*u+v,b.e+2*u,b.e+2*u-v]; };
  // From (along, across) measured at the round end of the keyhole to the plate.
  function local(b) { const x=mid(b.N,b.e%b.N),y=mid(b.N,Math.floor(b.e/b.N)),u=DX[b.ed],v=DY[b.ed]; return region=>region.map(l=>l.map(([a,s])=>[x+a*u-s*v,y+a*v+s*u])); }
  const pins=[[10,10],[10,-10],[20,0]];
  // The two squares beside the front arm when the key stands at u. At the start each gets an arrowhead, cut 0.6 mm
  // into the plate or the top of a wall, that points the same way as the arms. They are never slot.
  const marks=(b,u=b.start)=>{ const p=u>>3,d=u>>1&3,A=[b.N,1,-b.N,-1]; return [p+A[d]+A[d+1&3],p+A[d]-A[d+1&3]]; };
  const arrow=(b,p)=>{ const d=b.start>>1&3,u=DX[d],v=DY[d]; return [[[2.3,0],[-1.7,2.6],[-1.7,-2.6]].map(([a,s])=>[mid(b.N,p%b.N)+a*u-s*v,mid(b.N,Math.floor(p/b.N))+a*v+s*u])]; };
  function plate(b,face) {
    const {N}=b,half=N*U/2+edge,F=b.F[face],dock=dockSquares(b);
    const list=[]; for (let p=0;p<N*N;p++) if (F[p] && !(face && dock.includes(p))) list.push(square(N,p%N,Math.floor(p/N),U/2));
    const walls=offset(offset(union(...list),-1.9,12),1.7,12);
    const outline=rounded(rect(-half,-half,half,half),6),holes=[...corners(N).map(([x,y])=>hexagon(mid(N,x),mid(N,y),6)),...pins.map(([a,q])=>local(b)(hexagon(a,q,6)))];
    // The back plate is printed walls up and then turned over.
    const turn=r=>face?r:r.map(l=>l.map(([x,y])=>[x,-y]).reverse());
    const base=turn(difference(outline,opening(b),...holes)),W=turn(walls),low=turn(difference(walls,...holes));
    const all=face?marks(b):[],cuts=on=>union(...all.filter(p=>!!F[p]===on).map(p=>arrow(b,p))),deep=.6,top=Z.plate+Z.wall;
    // A mark is a shallower copy of the same slab, then the full slab with the arrowhead left out.
    const slab=(region,z0,z1,c0,c1,cut)=>cut.length?[{region,z0,z1:z1-deep-.03,c0,c1:Math.max(0,c1-deep)},{region:difference(region,cut),z0,z1,c0,c1,rim:region}]:[{region,z0,z1,c0,c1}];
    return stack([...slab(base,0,Z.plate,.4,.4,cuts(false)),{region:low,z0:Z.plate,z1:5.6},...slab(W,5.6,top,0,.8,cuts(true))]);
  }
  // The dock, face down. A picture of the key is cut 0.8 mm into its face.
  function dock(b) {
    const at=local(b),turn=r=>at(r).map(l=>l.map(([x,y])=>[x,-y]).reverse()),frame=rounded(difference(rect(5.2,-14.8,24.8,14.8),rect(0,-5.2,15.2,5.2)),1.6);
    const icon=union(difference(disc(20,-8.6,3.9,40),disc(20,-8.6,1.7,16)),rect(18.9,-5.2,21.1,11.4),...[5.3,10.3].flatMap(q=>[rect(17.9,q-1.1,20,q+1.1),disc(17.9,q,1.1,20)]));
    return stack([{region:turn(difference(frame,icon)),z0:0,z1:.8,c0:.79,rim:turn(frame)},{region:turn(frame),z0:.8,z1:Z.wall},
      ...pins.flatMap(([a,q])=>[{region:turn(hexagon(a,q,PEG)),z0:Z.wall-.4,z1:Z.wall+2*Z.plate-.4,c1:.5},{region:turn(ribbed(a,q)),z0:Z.wall-.4,z1:Z.wall+2*Z.plate-1.6,c1:.5}])]);
  }
  // Seen lying down: x runs along the arms, y along the shaft, z through the key.
  function key(c) {
    const s=sizes(c),g=s.gap/2,t=2*s.wide,top=g+Z.arm,y0=g+Z.wall+.3;
    // The heel is short and cut back at its corners, or it would catch the wall behind it in a turn.
    // The wide collar under the ring starts above the walls, so it never decides where the key fits. It also
    // stops a hard push through the keyhole while the front arm is still inside the plate.
    // The free ends of the arms are round, like the bit of a key.
    const bit=y=>union(rect(-s.shaft,y,s.reach-END,y+Z.arm),rect(s.reach-END-1,y+END,s.reach,y+Z.arm-END),disc(s.reach-END,y+END,END,32),disc(s.reach-END,y+Z.arm-END,END,32));
    const low=bit(-g-Z.arm),high=bit(g);
    const collar=[[[-7.2,y0],[7.2,y0],[11.6,top+4.5],[12,top+7.5],[-12,top+7.5],[-11.6,top+4.5]]];
    const bow=difference(union(high,collar,disc(0,top+16,15,48)),disc(0,top+16,7.5,40));
    const shaft=rect(-s.shaft,-g-1.5,s.shaft,g+1.5),cut=1.6,line=cut-s.shaft,heel=(x,y)=>y<y0+.01?Math.max(0,line-x):0;
    const arm=region=>({region,z0:heel,z1:(x,y)=>t-heel(x,y),c0:.8,c1:.8});
    const k=s.shaft-1.5;
    return stack([arm(low),arm(high),{region:difference(bow,high),z0:0,z1:t,c0:.8,c1:.8,rim:bow},
      {region:difference(shaft,low,high),z0:s.wide-s.shaft,z1:s.wide+s.shaft,c0:1.5,c1:1.5,rim:shaft}],
      {creases:[...[-k,k].map(x=>[[x,-g-1.5],[x,g+1.5]]),[[line,-g-Z.arm-1],[line,top+1]]]});
  }
  const peg=()=>stack([{region:hexagon(0,0,PEG),z0:0,z1:10.8,c0:.5,c1:.5},{region:ribbed(0,0),z0:1.2,z1:9.6,c0:.5,c1:.5}]);
  function parts(b,p) {
    const G=PuzzleGeometry,C=PuzzleLab.colors,h=Z.plate+Z.wall,list=[];
    const put=(name,mesh,color,at,invert)=>{ const {lo,size}=G.bounds(mesh.v); list.push(G.part(name,mesh,color,at||lo.map((x,i)=>x+size[i]/2),0,invert)); };
    put("Key",key(p.clearance),C[0]);
    put("Front plate",plate(b,1),C[1],[0,0,h/2]);
    put("Back plate",plate(b,0),C[3],[0,0,-h/2],true);
    { const mesh=dock(b),{lo,size}=G.bounds(mesh.v); list.push(G.part("Dock",mesh,C[0],[lo[0]+size[0]/2,-lo[1]-size[1]/2,h-size[2]/2],0,true)); }
    const one=peg(); corners(b.N).forEach(([x,y],i)=>put("Peg "+(i+1),one,PuzzleLab.dark,[mid(b.N,x),mid(b.N,y),0]));
    return list;
  }
  globalThis.LatchkeyMesh={U,Z,SLOT,HOLE,ROUND,tip,edge,sizes,mid,parts,plate,key,dock,dockSquares,marks,local,peg,opening,DX,DY};
})();
