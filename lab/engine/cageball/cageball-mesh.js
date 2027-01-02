// Plastic for CAGEBALL, in mm. Three shapes: a cage with a porch, a lid that
// slides in a dovetail, and one chunk that is printed eight times.
//
// Cells are S + 2g wide. Cell (x,y,z) of the box has x,y,z in {0,1}. The porch
// is cell (2,0,0), on the floor at the front right, so the cage prints upright.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.PuzzleSolid) require("../../../docs/solid.js");
  const {stack,union,difference,intersection,disc,rect,transform}=PuzzleSolid;
  const S=26,     // chunk, edge to edge
    BALL=25,      // radius of the ball
    CUT=3.6,      // 45 degree cut on every edge of a chunk. Ribs live in the groove it leaves
    BAR=4.8,      // walls and bars of a chunk
    T=3.2,        // cage wall
    W=20.6,       // window in the porch
    EYE=24.2,     // radius of the round window in every face of the box
    BEAM=2.9,     // half the width of the cross in a round window
    RIB=2,        // how far a rib stands into the cage
    LIP=1.6;      // how far the lid reaches under its rail
  const pitch=g=>S+2*g;

  // One eighth of a ball in a cube. The middle of the ball is the corner 0,0,0.
  function chunk() {
    const e=(x,y)=>Math.min(x,S-x,y,S-y),fall=(x,y)=>Math.max(0,CUT-e(x,y));
    const c=CUT,outline=[[[c,0],[S-c,0],[S,c],[S,S-c],[S-c,S],[c,S],[0,S-c],[0,c]]];
    const hole=rect(BAR,BAR,S-BAR,S-BAR),post=intersection(outline,rect(S-BAR,S-BAR,S,S));
    const walls=difference(outline,rect(BAR,BAR,S,S));
    const inset=[[c,c],[S-c,c],[S-c,S-c],[c,S-c],[c,c]],corner=[[0,0,1,1],[S,0,-1,1],[S,S,-1,-1],[0,S,1,-1]].map(([x,y,a,b])=>[[x,y],[x+a*c,y+b*c]]);
    const round=intersection(disc(0,0,Math.sqrt(BALL*BALL-BAR*BAR),144),hole);
    // Rings round the middle of the ball mark the three cut faces, so a flat wall reads as the inside of the ball.
    const deep=.6,half=.8,rings=[6.5,11.5,16.5,21.2],low=x=>c-x,high=x=>S-c+x,clamp=(z,x)=>Math.max(low(x),Math.min(high(x),z)),arc=(r,y)=>r>y?Math.sqrt(r*r-y*y):0;
    const face=rect(c,c,S-c,S-c),band=union(...rings.map(r=>intersection(difference(disc(0,0,r+half,120),disc(0,0,r-half,120)),face)));
    const skins=[rect(0,c,deep,S-c),rect(c,0,S-c,deep)],bands=skins.flatMap((region,a)=>[-1,...rings.keys()].map(k=>{
      const u=(x,y)=>a?y:x,v=(x,y)=>a?x:y;
      return {region,step:.9,z0:(x,y)=>k<0?low(u(x,y)):clamp(arc(rings[k]+half,v(x,y))+deep-u(x,y),u(x,y)),z1:(x,y)=>k===rings.length-1?high(u(x,y)):clamp(arc(rings[k+1]-half,v(x,y)),u(x,y))};
    }));
    return stack([
      {region:difference(outline,...skins,band),z0:fall,z1:BAR},{region:band,z0:deep,z1:BAR},
      {region:difference(union(walls,post),...skins),z0:BAR,z1:S-BAR},
      {region:difference(outline,hole,...skins),z0:S-BAR,z1:(x,y)=>S-fall(x,y)},...bands,
      {region:round,z0:BAR-1,z1:(x,y)=>Math.max(BAR,Math.sqrt(Math.max(0,BALL*BALL-x*x-y*y))),step:1.3}
    ],{creases:[inset,...corner]});
  }

  // Square window with its corners cut, as a hole in a floor or a lid.
  const pane=(a,b,c,d,k=3)=>[[[a+k,b],[c-k,b],[c,b+k],[c,d-k],[c-k,d],[a+k,d],[a,d-k],[a,b+k]]],eye=(x,y)=>pane(x-W/2,y-W/2,x+W/2,y+W/2);
  const quarters=p=>[[-1,-1],[1,-1],[-1,1],[1,1]].map(([i,j])=>intersection(disc(p,p,EYE,120),rect(...[[p-i*-BEAM,p-j*-BEAM],[p+i*EYE,p+j*EYE]].reduce((a,b)=>[Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])]))));
  const round=(x0,y0,x1,y1,r)=>transform([PuzzleGeometry.rectangle(x1-x0,y1-y0,r)],{dx:(x0+x1)/2,dy:(y0+y1)/2});

  // Doorways that a rib can shut. axis 0 joins (0,s,z) and (1,s,z), axis 1 joins (s,0,z) and (s,1,z).
  // All of them are upright, so a rib never hangs over a cell that must be filled from above.
  const doors=[[0,0,0],[0,1,0],[1,0,0],[0,0,1],[0,1,1],[1,0,1],[1,1,1]].map(([axis,side,level])=>({axis,side,level,id:"xy"[axis]+side+level}));

  function cage(g,shut) {
    const p=pitch(g),L=2*p,X=3*p,k=3,h=W/2,slabs=[],creases=[];
    const main=round(-T,-T,L+T,L+T,4),porch=round(L-6,-T,X+T,p+T,4),plan=union(main,porch);
    const inside=rect(0,0,L,L),nook=rect(L,0,X,p);
    // Floor
    const low=(r,c)=>{ const e=PuzzleSolid.distance(r),loop=PuzzleSolid.offset(r,-c); loop.forEach(l=>creases.push([...l,l[0]])); return (x,y)=>{ const d=e(x,y); return d>c-.02?0:c-d; }; };
    const foot=low(plan,.8);
    slabs.push({region:difference(plan,...quarters(p),eye(2.5*p,.5*p)),z0:(x,y)=>-T+foot(x,y),z1:0});
    // Walls with windows. A strip is the part of a wall that has windows one above the other.
    const strips=[],strip=(x0,y0,x1,y1,along,c,zs,from,to,h2=h)=>{
      const near=(x,y)=>Math.max(0,k-(h2-Math.abs((along?y:x)-c)));
      for (const s of [-1,1]) creases.push(along?[[x0,c+s*(h2-k)],[x1,c+s*(h2-k)]]:[[c+s*(h2-k),y0],[c+s*(h2-k),y1]]);
      const region=rect(x0,y0,x1,y1); strips.push({region});
      let last=from; for (const z of zs) { const a=last; slabs.push({region,z0:a,z1:(x,y)=>z-h+near(x,y)}); last=(x,y)=>z+h-near(x,y); }
      slabs.push({region,z0:last,z1:to});
    };
    const z1=p/2,top=L,roof=p+(p-W)/2+1.3,Q=W;
    const leg=CUT+2*g-.5,arch=(x,y)=>p-Math.max(0,leg-Math.min(y,p-y));
    creases.push([[L,leg],[L+T,leg]],[[L,p-leg],[L+T,p-leg]]);
    // Round windows in the four walls. Above the middle the arc stops at 45 degrees and ends in a short flat, so it prints.
    const um=Math.sqrt(EYE*EYE-BEAM*BEAM),arc=u=>Math.sqrt(Math.max(0,EYE*EYE-u*u)),turn=EYE*Math.SQRT1_2,flat=EYE*(Math.SQRT2-1);
    const sill=u=>p-Math.max(BEAM,arc(u)),head=u=>{ const z=p+Math.max(BEAM,u>=turn?arc(u):Math.min(EYE,EYE*Math.SQRT2-u)); return Math.abs(z-roof)<.01?roof:z; };
    const us=[BEAM,BEAM+2.4,flat,turn,arc(roof-p)]; for (let t=1;t<12;t++) us.push(EYE*Math.cos(Math.atan2(BEAM,um)+(Math.PI/2-2*Math.atan2(BEAM,um))*t/12));
    for (const [along,a,b] of [[0,-T,0],[0,L,L+T],[1,-T,0],[1,L,L+T]]) for (const s of [-1,1]) {
      const u0=Math.min(p+s*BEAM,p+s*um),u1=Math.max(p+s*BEAM,p+s*um),region=along?rect(a,u0,b,u1):rect(u0,a,u1,b),u=(x,y)=>Math.abs((along?y:x)-p);
      strips.push({region}); for (const q of us) creases.push(along?[[a,p+s*q],[b,p+s*q]]:[[p+s*q,a],[p+s*q,b]]);
      const porchSide=along && b>L && s<0;
      if (porchSide) slabs.push({region,z0:arch,z1:p+BEAM});
      else slabs.push({region,z0:0,z1:(x,y)=>sill(u(x,y))},{region,z0:(x,y)=>p-BEAM-Math.max(0,2.4-u(x,y)+BEAM),z1:p+BEAM});
      slabs.push({region,z0:(x,y)=>head(u(x,y)),z1:top});
    }
    { const c=2.5*p+.9,w=9; strip(c-w,-T,c+w,0,0,c,[z1],0,roof,w); strip(c-w,p,c+w,p+T,0,c,[z1],0,roof,w); }
    strip(X,.5*p-h,X+T,.5*p+h,1,.5*p,[z1],0,roof);
    const way=rect(L,0,L+T,p),cut=strips.map(s=>s.region);
    slabs.push({region:difference(main,inside,way,...cut),z0:0,z1:top});
    // The wall over the way to the porch. Its corners follow the cut edges of a chunk, so it bridges under 20 mm.
    slabs.push({region:difference(way,...cut),z0:arch,z1:top});
    slabs.push({region:difference(porch,main,nook,...cut),z0:0,z1:roof});
    // Porch roof: a 45 degree rim that holds a chunk down and needs no support.
    const a=L+T,q=(p-Q)/2,rim=(x,y)=>p+Math.min(q,x-a+.5,X-x,y,p-y);
    creases.push([[a+q-.5,q],[X-q,q],[X-q,p-q],[a+q-.5,p-q],[a+q-.5,q]]);
    for (const [x,y,i,j] of [[a-.5,0,1,1],[X,0,-1,1],[X,p,-1,-1],[a-.5,p,1,-1]]) creases.push([[x,y],[x+6*i,y+6*j]]);
    slabs.push({region:difference(rect(a,0,X,p),pane(a+2,q,X-q,p-q)),z0:rim,z1:roof});
    // Dovetail rails for the lid on three sides. Nothing reaches over the cells.
    const gl=.6*g,r=LIP+gl,H=L+3.5,far=L+T+9;
    slabs.push({region:difference(main,rect(-r,-r,far,L+r)),z0:top,z1:H});
    slabs.push({region:difference(intersection(main,rect(-r,-r,far,L+r)),rect(0,0,far,L)),z0:(x,y)=>L+.9+Math.min(x,y,L-y)+r,z1:H});
    creases.push([[-r,-r],[0,0]],[[-r,L+r],[0,L]]);
    // A low ridge behind the lid. The lid clicks over it.
    const b0=L+1.25,b1=L+T-.2;
    creases.push([[b0+.6,p-6],[b0+.6,p+6]],[[b1-.6,p-6],[b1-.6,p+6]]);
    slabs.push({region:rect(b0,p-6,b1,p+6),z0:top-.5,z1:(x,y)=>top+Math.max(0,Math.min(.6,x-b0,b1-x))});
    // Ribs, and the thick bar outside that shows where each one stands.
    for (const d of shut) {
      const wide=CUT+2*g-.5,out=1.6,hw=2.5,flip=d.side?-1:1,base=d.side?L:0,skin=d.side?L+T:-T;
      const to=(u,v)=>d.axis?[v,u]:[u,v],loop=q=>{ const s=q.reduce((n,[x,y],i)=>{ const [X1,Y1]=q[(i+1)%q.length]; return n+x*Y1-y*X1; },0); return [s<0?[...q].reverse():q]; };
      const inward=(x,y)=>Math.max(0,((d.axis?x:y)-base)*flip),outward=(x,y)=>Math.max(0,(skin-(d.axis?x:y))*flip);
      const rib=loop([to(p-wide,base-.5*flip),to(p+wide,base-.5*flip),to(p+wide,base),to(p+wide-RIB,base+RIB*flip),to(p-wide+RIB,base+RIB*flip),to(p-wide,base)]);
      creases.push([to(p-wide,base),to(p+wide,base)]);
      slabs.push(d.level?{region:rib,z0:(x,y)=>p+.5+inward(x,y),z1:top}:{region:rib,z0:0,z1:p-.5});
      const c=(d.level+.5)*p,mark=loop([to(p-hw,skin+.5*flip),to(p+hw,skin+.5*flip),to(p+hw,skin-out*flip),to(p-hw,skin-out*flip)]);
      creases.push([to(p-hw,skin),to(p+hw,skin)]);
      // Above the porch the bar stands on the porch roof.
      slabs.push({region:mark,z0:d.id==="y11"?p+3.2:(x,y)=>c-h+outward(x,y),z1:(x,y)=>c+h-outward(x,y)});
    }
    return stack(slabs,{creases});
  }

  function lid(g) {
    const p=pitch(g),L=2*p,z=L+.1,end=L+1;
    const e=(x,y)=>Math.min(x,y,L-y),inner=rect(.2,.2,end,L-.2);
    return stack([
      {region:difference(inner,...quarters(p)),z0:z,z1:z+3.4},
      {region:difference(rect(-LIP,-LIP,end,L+LIP),inner),z0:z,z1:(x,y)=>z+.6+e(x,y)+LIP}
    ],{creases:[[[-LIP,-LIP],[.2,.2]],[[-LIP,L+LIP],[.2,L-.2]]]});
  }

  // Which way up and which way round a chunk stands so that its round corner
  // points from cell (x,y,z) to the middle of the box.
  const stand=([x,y,z])=>z?{invert:false,rotate:[[2,1],[3,0]][x][y]*Math.PI/2}:{invert:true,rotate:[[3,2],[0,1]][x][y]*Math.PI/2};

  globalThis.CageballMesh={S,BALL,CUT,BAR,T,W,EYE,BEAM,RIB,LIP,pitch,chunk,cage,lid,stand,doors};
  if (typeof module==="object" && module.exports) module.exports=globalThis.CageballMesh;
})();
