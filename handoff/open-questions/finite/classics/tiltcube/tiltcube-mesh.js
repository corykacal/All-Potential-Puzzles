// Tilt Cube as solids, in millimetres: one plain core and, on each of three
// faces, a floor, a maze of low walls, a coloured home cell, a clear lid and a
// ball. Load after docs/geometry.js and docs/solid.js, and before tiltcube.js,
// which finds TiltcubeMesh by itself.
//
// Local frame of maze a: u runs along axis a+1 (columns), v along axis a+2
// (rows) and w outward along axis a, measured from the top of the core.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.PuzzleSolid) require("../../docs/solid.js");
  const K=globalThis.PuzzleSolid, {union,difference,intersection,disc,rect,stack,layers}=K;
  const n=4, N=n*n;
  const D={                     // every size of the design, in one place
    ball:4,                     // radius
    pitch:14, size:72,          // cell to cell, and the edge of the cube
    floor:1.6, room:8.3, lid:1.5, // floor plate, height of the gap above it, clear sheet
    wall:5,                     // walls stop here. The ball is 8 tall, so it cannot climb over
    wide:5,                     // half width of a lane
    post:2.6,                   // width of the strip under the edge of the lid
    shell:1.1,                  // wall of the coloured home cell
    dimple:1.5,                 // radius of the hole under each cell, in floor and lid
    skin:1.4,                   // rim between the last cell and the mitre
    land:.5                     // blunt tip of the mitre
  };
  D.thick=D.floor+D.room+D.lid;
  D.core=D.size-D.thick;
  D.far=D.core-D.skin-D.wide;        // centre of the last cell
  D.near=D.far-(n-1)*D.pitch;
  const spot=c=>[D.near+(c%n)*D.pitch,D.near+Math.floor(c/n)*D.pitch];
  const links=m=>m.flatMap((b,c)=>[...(b&1?[[c,c+1]]:[]),...(b&2?[[c,c+n]]:[])]);

  // The lanes, one square for each cell and one for each opening between two.
  function lanes(m) {
    const loops=[];
    for (let c=0;c<N;c++) { const [x,y]=spot(c),h=D.wide; loops.push(rect(x-h,y-h,x+h,y+h)[0]); }
    for (const [c,d] of links(m)) {
      const [x,y]=spot(c),[X,Y]=spot(d),h=D.wide;
      loops.push(rect(x-h,y-h,X+h,Y+h)[0]);
    }
    return loops.reduce((r,l)=>r?union(r,[l]):[l],null);
  }
  const tile=(c,g=0)=>{ const [x,y]=spot(c),h=D.wide+D.shell-g; return rect(x-h,y-h,x+h,y+h); };
  const hole=c=>disc(...spot(c),D.dimple,24)[0], cells=[...Array(N).keys()];
  const well=()=>{ const a=D.near-D.wide,b=D.far+D.wide; return rect(a,a,b,b); };   // everything inside the rim

  function mitre(gap) {
    const B=D.core,low=B-gap/2,all=D.size;
    return {z:(u,v)=>Math.max(0,u-low,v-low),
      creases:[[[0,0],[all,all]],[[-1,low],[all+1,low]],[[low,-1],[low,all+1]]]};
  }
  // The pale plate with the dimples. Its two mitred edges lean out at 45 degrees.
  function floor(home,gap) {
    const {z,creases}=mitre(gap),e=D.core+D.floor-gap/2-D.land;
    return stack([{region:difference(rect(0,0,e,e),[...cells.filter(c=>c!==home).map(hole),...tile(home)]),z0:z,z1:D.floor}],{creases});
  }
  // Walls and rim. The clear sheet lies on the rim.
  function maze(m,home,gap) {
    const {z,creases}=mitre(gap), W=well(), top=D.floor+D.room, e=D.core+top-gap/2-D.land, low=D.core+D.floor-gap/2, o=D.post, i=D.core+D.floor+D.wall-.3;
    return stack([
      {region:difference(difference(W,lanes(m)),tile(home)),z0:D.floor,z1:D.floor+D.wall},
      // Everything inside the lid's strip stays as low as the walls, so the rim hides nothing.
      {region:difference(rect(0,0,i,i),W),z0:(u,v)=>Math.max(D.floor,z(u,v)),z1:D.floor+D.wall},
      {region:difference(rect(0,0,e,e),rect(o,o,i,i)),z0:(u,v)=>Math.max(D.floor,z(u,v)),z1:top}
    ],{creases:[...creases,[[-1,low],[e+1,low]],[[low,-1],[low,e+1]]]});
  }
  // The home cell: floor and walls of one square, in the colour of its ball.
  const home=(m,c)=>layers([{region:difference(tile(c,.1),[hole(c)]),z0:0,z1:D.floor},
    {region:difference(tile(c,.1),lanes(m)),z0:D.floor,z1:D.floor+D.wall}]);
  // The clear sheet covers the whole face and holds the ball in. Dimples like those in
  // the floor belong under it too. They are left out here because they blur the picture.
  const lid=gap=>{
    const low=D.floor+D.room,e=D.core+low-gap/2;
    return layers([{region:rect(0,0,e,e),z0:low,z1:D.thick}]);
  };
  function sphere(r=D.ball,k=20) {
    const v=[[0,0,-r]],f=[],row=(i,j)=>1+(i-1)*2*k+(j+2*k)%(2*k);
    for (let i=1;i<k;i++) for (let j=0;j<2*k;j++) {
      const a=Math.PI*i/k,b=Math.PI*j/k; v.push([r*Math.sin(a)*Math.cos(b),r*Math.sin(a)*Math.sin(b),-r*Math.cos(a)]);
    }
    v.push([0,0,r]);
    for (let j=0;j<2*k;j++) {
      f.push([0,row(1,j+1),row(1,j)],[v.length-1,row(k-1,j),row(k-1,j+1)]);
      for (let i=1;i<k-1;i++) f.push([row(i,j),row(i,j+1),row(i+1,j+1)],[row(i,j),row(i+1,j+1),row(i+1,j)]);
    }
    return {v,f};
  }
  // Put a local solid where it belongs on the cube.
  const seat=(a,[u,v,w])=>{ const p=[0,0,0]; p[a]=D.core+w; p[(a+1)%3]=u; p[(a+2)%3]=v; return p; };
  const mount=(a,s)=>({v:s.v.map(p=>seat(a,p)),f:s.f});

  // Centre of ball a at cell c while the cube stands on side s, in the local frame.
  function rest(a,c,s) {
    const [u,v]=spot(c), slack=D.wide-D.ball, sign=s&1?1:-1, sunk=Math.sqrt(D.ball**2-D.dimple**2);
    if (s>>1===a) return [u,v,s&1?D.floor+D.room-sunk:D.floor+sunk];
    const w=D.floor+D.room/2;
    return s>>1===(a+1)%3?[u+sign*slack,v,w]:[u,v+sign*slack,w];
  }
  // Two slanted streaks of light on each lid, for pictures only.
  const glare=()=>[0,1,2].flatMap(a=>[[14,9],[28,3.5]].map(([x,t])=>({name:"Glare",color:"#ffffff",
    ...mount(a,layers([{region:[[[x+8,8],[x+8+t,8],[8+t,x+8],[8,x+8]].map(([u,v])=>[u,v])],z0:D.thick,z1:D.thick+.02}]))})));
  const tints=["#d8432f","#2f78c4","#f2b62b"];      // one colour for each ball and its home
  const look={Core:"#43576b",Floor:"#d3dae0",Maze:"#43576b",Lid:"#e8f1f6"};
  function parts({mazes,homes},{gap=.2}={}) {
    const out=[{name:"Core",color:look.Core,...layers([{region:rect(0,0,D.core,D.core),z0:0,z1:D.core}])}];
    for (let a=0;a<3;a++) {
      const k=" "+(a+1);
      out.push({name:"Floor"+k,color:look.Floor,...mount(a,floor(homes[a],gap))},
        {name:"Maze"+k,color:look.Maze,...mount(a,maze(mazes[a],homes[a],gap))},
        {name:"Home"+k,color:tints[a],...mount(a,home(mazes[a],homes[a]))},
        {name:"Lid"+k,color:look.Lid,clear:true,...mount(a,lid(gap))},
        {name:"Ball"+k,color:tints[a],loose:true,...sphere()});
    }
    return out;
  }
  // The parts with the balls where they rest in this state, in the frame of the cube.
  const place=(list,{side,balls})=>list.map(p=>{
    if (!p.loose) return p;
    const a=+p.name.slice(-1)-1, t=seat(a,rest(a,balls[a],side));
    return {...p,v:p.v.map(q=>q.map((x,i)=>x+t[i]))};
  });
  globalThis.TiltcubeMesh={D,parts,place,rest,seat,spot,lanes,links,tints,glare};
  if (typeof module==="object" && module.exports) module.exports=globalThis.TiltcubeMesh;
})();
