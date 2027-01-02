// Give Way, the plastic. All sizes in mm. Nine parts.
//
// From the table up: a base with low walls on its floor, two feet that run
// between the walls, a block with channels that the necks stand in, a rim that
// keeps the block down, and two knobs on top. The block rests in four shallow
// dimples, so it has to climb 0.5 mm to leave a stop and drops into the next.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.PuzzleSolid) require("../../../docs/solid.js");
  const S=PuzzleSolid, G=PuzzleGeometry;
  const {union,difference,offset,stroke,disc,rect}=S;

  // Heights above the table
  const H={floor:2,wall:5,rest:7.5,flange:3,plate:7,ridge:3,hop:.5,rise:.8,rim:3,drop:1.4,foot:3.1,slack:.5,peg:7,knob:13};
  function sizes(N,P,c) {
    const s={N,P,c,Q:N+1,step:P};
    s.channel=8; s.wall=3;
    s.round=.4875*P; s.square=.4125*P;          // radius of one knob, half width of the other
    s.fit=c-.05;                                 // knob in its own seat
    s.band=2.1;                                  // rim of a seat
    s.seatRound=s.round+.3+s.band; s.seatSquare=s.square+.3+s.band;
    s.half=(N-1)*P/2;
    s.ridgeIn=s.half+s.seatRound+.5; s.blk=s.ridgeIn+3;
    s.corner=s.blk-s.half;                       // round corners share a centre with the last node
    s.stop=Math.max(.15,c-.1);                   // play of the block at its stops
    s.open=s.blk+P/2+s.stop;
    s.fl=s.blk+P+2; s.cav=s.fl+P/2+.8;
    s.out=s.cav+4.2;
    s.ring=s.Q*P/2;                              // inner face of the ledge
    s.dome=s.ring+1.75;
    return s;
  }
  const at=(s,i,j)=>[(i-(s.N-1)/2)*s.P,-(j-(s.N-1)/2)*s.P];
  const cell=(s,a,b)=>[(a-(s.Q-1)/2)*s.P,-(b-(s.Q-1)/2)*s.P];
  function rounded(h,r,n=8) {
    const p=[];
    for (const [x,y,a] of [[1,1,0],[-1,1,1],[-1,-1,2],[1,-1,3]]) for (let k=0;k<=n;k++) {
      const t=(a+k/n)*Math.PI/2; p.push([x*(h-r)+r*Math.cos(t),y*(h-r)+r*Math.sin(t)]);
    }
    return [p];
  }
  const cut=(h,l)=>[[[h-l,h],[l-h,h],[-h,h-l],[-h,l-h],[l-h,-h],[h-l,-h],[h,l-h],[h,h-l]]];
  const move=(r,x,y)=>S.transform(r,{dx:x,dy:y});
  const hex=(x,y,w)=>[Array.from({length:6},(_,k)=>[x+w/Math.sqrt(3)*Math.cos(k*Math.PI/3),y+w/Math.sqrt(3)*Math.sin(k*Math.PI/3)])];
  const corners=[[1,1],[-1,1],[-1,-1],[1,-1]];
  const domes=s=>{ const a=s.dome,b=s.ring-6; return [[a,b],[-b,a],[-a,-b],[b,-a]]; };

  // Straight lanes with square ends, because the necks are square.
  function channels(s,board,width) {
    const w=width/2,list=[];
    for (const [i,j,d] of board.streets) { const [x,y]=at(s,i,j); list.push(d?rect(x-w,y-s.P,x+w,y):rect(x,y-w,x+s.P,y+w)); }
    for (let j=0;j<s.N;j++) for (let i=0;i<s.N;i++) list.push(move(rounded(w,1,3),...at(s,i,j)));
    return union(...list);
  }
  // The way out of a seat. Seats stand at channel ends, so there is just one.
  function exit(board,[i,j]) {
    for (const [x,y,d] of board.streets) {
      if (x===i && y===j) return d?[0,1]:[1,0];
      if (d && x===i && y+1===j) return [0,-1];
      if (!d && y===j && x+1===i) return [-1,0];
    }
    return [1,0];
  }
  const cone=(cx,cy,r0,r1,h)=>(x,y)=>{ const d=Math.hypot(x-cx,y-cy); return h*Math.max(0,Math.min(1,(r1-d)/(r1-r0))); };

  function base(s,board) {
    const post=s.cav-1.6, cavity=cut(s.cav,10.7);      // corners stay solid for the pegs
    const wall=difference(rounded(s.out,7),cavity,...corners.map(([x,y])=>hex(x*post,y*post,6.2)));
    const under=difference(rounded(s.out,7),cavity);
    const top=H.rest+H.flange+H.rise, ring=difference(rounded(s.ring+3.5,2),rounded(s.ring,1));
    const slabs=[{region:rounded(s.out,7),z0:0,z1:H.floor,c0:.6},{region:under,z0:H.floor,z1:top-H.peg},{region:wall,z0:top-H.peg,z1:top},
      {region:ring,z0:H.floor,z1:H.rest}];
    const creases=[];
    for (const [cx,cy] of domes(s)) {
      const f=cone(cx,cy,.8,1.7,H.hop);
      slabs.push({region:disc(cx,cy,1.7,16),z0:H.rest-1,z1:(a,b)=>H.rest+f(a,b)});
      creases.push([...disc(cx,cy,.8,16)[0],disc(cx,cy,.8,16)[0][0]]);
    }
    const walls=[];
    for (const [a,b,d] of board.walls) {
      const [x,y]=cell(s,a,b),h=s.P/2;
      walls.push(d?[[x-h,y-h],[x+h,y-h]]:[[x+h,y-h],[x+h,y+h]]);
    }
    if (walls.length) slabs.push({region:stroke(walls,s.wall,16),z0:H.floor,z1:H.floor+H.wall,c1:.5});
    return S.stack(slabs,{creases});
  }
  function block(s,board) {
    const ch=channels(s,board,s.channel), T=H.plate;
    const pockets=[disc(...at(s,...board.round),s.seatRound+.15,48),move(rounded(s.seatSquare+.15,2.15),...at(s,...board.square))];
    const plan=offset(offset(cut(s.fl,10),-4),4,32), flange=difference(plan,ch), inner=rounded(s.ridgeIn,s.corner-3), outer=rounded(s.blk,s.corner);
    const slabs=[],creases=[],pits=[];
    for (const [x,y] of domes(s)) for (const u of [-1,1]) for (const v of [-1,1]) pits.push([x+u*s.P/2,y+v*s.P/2]);
    const discs=pits.map(([x,y])=>disc(x,y,2.1,12)), solid=difference(flange,...discs);
    // The first two layers stand back, so a fat first layer cannot rub.
    slabs.push({region:difference(offset(plan,-.4),offset(ch,.3,8),...discs),z0:0,z1:.4},{region:solid,z0:.4,z1:H.flange});
    pits.forEach(([x,y],i)=>{
      const f=cone(x,y,1.1,2.1,.6); slabs.push({region:discs[i],z0:f,z1:H.flange});
      const r=disc(x,y,1.1,12)[0]; creases.push([...r,r[0]]);
    });
    slabs.push({region:difference(outer,ch),z0:1,z1:T-3});
    const deck=difference(inner,ch,...pockets);
    slabs.push({region:difference(inner,ch),z0:1,z1:T-3},{region:deck,z0:T-3.5,z1:T,c1:.6,rim:[...union(ch,...pockets)]});
    slabs.push({region:difference(outer,inner),z0:1,z1:T+H.ridge,c1:.9});
    return S.stack(slabs,{creases});
  }
  function rim(s) {   // printed top face down, pegs up
    const post=s.cav-1.6, ring=difference(rounded(s.out,7),rounded(s.open,s.corner));
    const slabs=[{region:ring,z0:0,z1:H.rim,c0:.8}];
    for (const [x,y] of corners) {
      const p=[x*post,y*post];
      slabs.push({region:union(hex(...p,6),...[0,2,4].map(k=>disc(p[0]+3*Math.cos((k+.5)*Math.PI/3),p[1]+3*Math.sin((k+.5)*Math.PI/3),.2,8))),z0:H.rim-.5,z1:H.rim+H.peg-.5,c1:.5});
    }
    return S.stack(slabs);
  }
  function seat(s,board,round) {
    const n=round?board.round:board.square,[dx,dy]=exit(board,n);
    const plan=round?disc(0,0,s.seatRound,48):rounded(s.seatSquare,2);
    const w=s.channel/2+.3, way=union(rounded(w,1,3),dx?rect(Math.min(0,40*dx),-w,Math.max(0,40*dx),w):rect(-w,Math.min(0,-40*dy),w,Math.max(0,-40*dy))), hole=round?disc(0,0,s.round+s.fit,48):rounded(s.square+s.fit,.4,4);
    const ribs=[]; for (let k=0;k<8;k++) {
      const a=(k+.5)*Math.PI/4,c=Math.cos(a),q=Math.sin(a);
      if (c*dx-q*dy>.8) continue;
      const r=round?s.seatRound:s.seatSquare/Math.max(Math.abs(c),Math.abs(q));
      ribs.push(disc(r*c,r*q,.25,8));
    }
    const all=difference(union(plan,...ribs),way);
    return S.stack([{region:all,z0:0,z1:3-H.drop,c0:.3},{region:difference(plan,way,hole),z0:1,z1:3,c1:.45}]);
  }
  function foot(s) {
    const h=(s.P-s.wall)/2-s.c, n=s.channel/2-s.c, neck=H.slack+H.plate+.05;
    return S.stack([{region:rounded(h,1.5,6),z0:0,z1:H.foot,c0:.4,c1:.4},{region:rounded(n,.8,3),z0:1,z1:H.foot+neck},
      {region:union(rounded(2.9,.5,3),...[[1,0],[-1,0],[0,1],[0,-1]].map(([x,y])=>disc(2.9*x,2.9*y,.2,8))),z0:H.foot+neck-1,z1:H.foot+neck+H.peg,c1:.6}]);
  }
  function knob(s,round) {
    const skirt=round?disc(0,0,s.round,48):rounded(s.square,.4,4), grip=round?disc(0,0,s.round-.9,48):rounded(s.square-.7,1.6,8);
    const hole=rounded(3,.5,3);
    return S.stack([{region:difference(skirt,hole),z0:0,z1:2.6,c0:.5,c1:.6},{region:difference(grip,hole),z0:1,z1:H.peg+.6},
      {region:grip,z0:H.peg+.6,z1:H.knob,c1:1.4}]);
  }
  // Every part where it stands when the block is in the middle and the knob on
  // node (0,0) offset. The engine adds the place.
  function parts(s,board,start) {
    const {colors,dark}=PuzzleLab, list=[];
    const put=(name,mesh,color,[x,y,z],invert=false)=>{
      const b=G.bounds(mesh.v),c=b.lo.map((q,i)=>q+b.size[i]/2);
      list.push(G.part(name,mesh,color,[x+c[0],y+(invert?-c[1]:c[1]),z+(invert?-c[2]:c[2])],0,invert));
    };
    const [bx,by]=[(start.u-.5)*s.P,-(start.v-.5)*s.P], deck=H.rest+H.plate;
    put("Base",base(s,board),dark,[0,0,0]);
    put("Block",block(s,board),colors[1],[bx,by,H.rest]);
    put("Rim",rim(s),dark,[0,0,H.rest+H.flange+H.rise+H.rim],true);
    for (const [name,round,color] of [["Round",true,colors[0]],["Square",false,colors[3]]]) {
      const n=round?board.round:board.square,[x,y]=at(s,...n),k=round?start.r:start.s,[kx,ky]=at(s,...k);
      put(name+" seat",seat(s,board,round),color,[bx+x,by+y,deck-3]);
      put(name+" foot",foot(s),color,[bx+kx,by+ky,deck+.05-(H.foot+H.slack+H.plate+.05)]);
      put(name+" knob",knob(s,round),color,[bx+kx,by+ky,deck+.05]);
    }
    return list;
  }
  globalThis.GiveWayMesh={H,sizes,at,cell,parts,base,block,rim,seat,foot,knob};
  if (typeof module==="object" && module.exports) module.exports=globalThis.GiveWayMesh;
})();
