// Printed parts for Latchkey, in mm. Two plates print flat with their walls up
// and are pegged back to back. The key prints lying down. The world has the
// middle of the plate at z = 0, the front walls up and the key's ring on top.
(() => {
  "use strict";
  if (!globalThis.PuzzleSolid && typeof require==="function") require("../../../docs/solid.js");
  const {union,difference,offset,rect,disc,stack}=PuzzleSolid;
  const U=10;                      // one square of the plate
  const Z={plate:3,wall:4,arm:5};  // thickness of a plate, height of a wall, height of an arm
  const SLOT=3.2, HOLE=4.8, ROUND=6.6, tip=14.75, edge=1.4;
  // c is the gap per side. Everything that moves belongs to the key.
  const sizes=c=>({shaft:SLOT-c-.25,wide:4.75-c,reach:14.35-c,gap:2*Z.plate+Z.wall+2*(c+.15),c});
  const mid=(N,i)=>(i-(N-1)/2)*U;
  const square=(N,x,y,r)=>rect(mid(N,x)-r,mid(N,y)-r,mid(N,x)+r,mid(N,y)+r);
  const DX=[0,1,0,-1],DY=[1,0,-1,0];
  const rounded=(region,r)=>offset(offset(region,-r,24),r,24);
  const hexagon=(x,y,a)=>[Array.from({length:6},(_,i)=>{ const t=(i+.5)*Math.PI/3,r=a/Math.sqrt(3); return [x+r*Math.cos(t),y+r*Math.sin(t)]; })];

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
  function plate(b,face) {
    const {N}=b,half=N*U/2+edge,F=b.F[face];
    const list=[]; for (let p=0;p<N*N;p++) if (F[p]) list.push(square(N,p%N,Math.floor(p/N),U/2));
    const walls=offset(offset(union(...list),-1.9,24),1.7,24);
    const outline=rounded(rect(-half,-half,half,half),6),holes=corners(N).map(([x,y])=>hexagon(mid(N,x),mid(N,y),6));
    // The back plate is printed walls up and then turned over.
    const turn=r=>face?r:r.map(l=>l.map(([x,y])=>[x,-y]).reverse());
    const base=turn(difference(outline,opening(b),...holes)),W=turn(walls),low=turn(difference(walls,...holes));
    return stack([{region:base,z0:0,z1:Z.plate,c0:.4,c1:.4},{region:low,z0:Z.plate,z1:5.6},{region:W,z0:5.6,z1:Z.plate+Z.wall,c1:.8}]);
  }
  // Seen lying down: x runs along the arms, y along the shaft, z through the key.
  function key(c) {
    const s=sizes(c),g=s.gap/2,t=2*s.wide,top=g+Z.arm;
    // A heel longer than this would catch the wall behind it in a turn. The wide neck starts above the walls.
    const low=rect(-s.shaft,-g-Z.arm,s.reach,-g),high=rect(-s.shaft,g,s.reach,top);
    const bow=difference(union(high,rect(-s.wide,g+4.2,s.wide,top+6),disc(0,top+16,15,48)),disc(0,top+16,7.5,40));
    const shaft=rect(-s.shaft,-g-1.5,s.shaft,g+1.5);
    return stack([{region:low,z0:0,z1:t,c0:.8,c1:.8},{region:bow,z0:0,z1:t,c0:.8,c1:.8},
      {region:difference(shaft,low,bow),z0:s.wide-s.shaft,z1:s.wide+s.shaft,c0:1.3,c1:1.3,rim:shaft}],{creases:[-1,1].map(i=>[[i*(s.shaft-1.3),-g-1.5],[i*(s.shaft-1.3),g+1.5]])});
  }
  const peg=()=>stack([{region:hexagon(0,0,6.1),z0:0,z1:10.8,c0:.5,c1:.5}]);
  function parts(b,p) {
    const G=PuzzleGeometry,C=PuzzleLab.colors,h=Z.plate+Z.wall,list=[];
    const put=(name,mesh,color,at,invert)=>{ const {lo,size}=G.bounds(mesh.v); list.push(G.part(name,mesh,color,at||lo.map((x,i)=>x+size[i]/2),0,invert)); };
    put("Key",key(p.clearance),C[0]);
    put("Front plate",plate(b,1),C[1],[0,0,h/2]);
    put("Back plate",plate(b,0),C[3],[0,0,-h/2],true);
    corners(b.N).forEach(([x,y],i)=>put("Peg "+(i+1),peg(),PuzzleLab.dark,[mid(b.N,x),mid(b.N,y),0]));
    return list;
  }
  globalThis.LatchkeyMesh={U,Z,sizes,mid,parts,plate,key,peg,opening,DX,DY};
})();
