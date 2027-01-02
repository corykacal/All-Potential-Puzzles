// Plastic for CAGEBALL, in mm: a cage with a porch, a plain clear plate that slides in
// under rails as the lid, and eight chunks of a ball. The four upper chunks carry a face.
//
// Cells are S + 1.5g wide. Cell (x,y,z) of the box has x,y,z in {0,1}. The porch
// is cell (2,0,0), on the floor at the front right, so the cage prints upright.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.PuzzleSolid) require("../../../docs/solid.js");
  const {stack,union,difference,intersection,disc,rect,transform}=PuzzleSolid;
  const S=26,     // chunk, edge to edge
    BALL=26,      // radius of the ball, so that it touches all six faces of the box
    CUT=1.4,      // 45 degree cut on every edge of a chunk. It leads chunks past each other
    EAR=4.2,      // arms from the ball to the edge bars, measured along a side
    BAR=3.2,      // edge bars of a chunk
    DEEP=1.2,     // rings on the cut faces
    T=3.2,        // cage wall
    W=20.6,       // window in the porch
    EDGE=3.2,     // how far the edges of the cage reach over a chunk
    BEAM=2.6,     // half the width of the cross in every face
    LIP=1.6,      // how far the lid reaches under its rail
    PANE=2,       // thickness of the lid, a plain clear plate
    INK=1.3;      // depth of the eyes and the mouth
  // Two chunks in a row have three gaps of g between them and the walls.
  const pitch=g=>S+1.5*g;

  // One eighth of a ball, and the three edges of its cube that lie furthest from the middle of the ball.
  // Three arms hold those edges. Nothing else stands out past the ball, so eight chunks at home look like one ball.
  function chunk(mark=[]) {
    const c=CUT,R=BALL,e=(x,y)=>Math.min(x,S-x,y,S-y),fall=(x,y)=>Math.max(0,c-e(x,y)),top=(x,y)=>S-fall(x,y);
    const outline=[[[c,0],[S-c,0],[S,c],[S,S-c],[S-c,S],[c,S],[0,S-c],[0,c]]];
    const inset=[[c,c],[S-c,c],[S-c,S-c],[c,S-c],[c,c]],corner=[[0,0,1,1],[S,0,-1,1],[S,S,-1,-1],[0,S,1,-1]].map(([x,y,a,b])=>[[x,y],[x+a*c,y+b*c]]);
    const dome=(x,y)=>Math.max(fall(x,y),Math.min(top(x,y),Math.sqrt(Math.max(0,R*R-x*x-y*y))));
    // Outline of the ball part: as far out as the dome still stands clear of the cut edges.
    const rim=[[0,0]]; for (let i=0;i<=40;i++) { const t=Math.PI/2*i/40; let lo=5,hi=R; for (let k=0;k<40;k++) { const r=(lo+hi)/2,x=r*Math.cos(t),y=r*Math.sin(t); if (Math.sqrt(Math.max(0,R*R-r*r))>fall(x,y)+.35 && x<=S && y<=S) lo=r; else hi=r; } rim.push([lo*Math.cos(t),lo*Math.sin(t)]); }
    const lines=[]; for (let a=3;a<88;a+=a<30?4:5) { const r=R*Math.cos(a*Math.PI/180),line=[]; for (let i=0;i<=20;i++) line.push([r*Math.cos(Math.PI/40*i),r*Math.sin(Math.PI/40*i)]); lines.push(line); }
    const ball=intersection([rim],outline),half=.9,rings=[7,12,17,22];
    const face=intersection(rect(c,c,S,S),disc(0,0,R-1.2,120)),band=union(...rings.map(r=>intersection(difference(disc(0,0,r+half,120),disc(0,0,r-half,120)),face)));
    const arc=(r,y)=>r>y?Math.sqrt(r*r-y*y):0,skins=[intersection(rect(0,c,DEEP,S),ball),intersection(rect(c,0,S,DEEP),ball)];
    const bands=skins.flatMap((region,a)=>[-1,...rings.keys()].map(k=>{
      const u=(x,y)=>a?y:x,v=(x,y)=>a?x:y,low=(x,y)=>fall(x,y),clamp=(z,x,y)=>Math.max(low(x,y),Math.min(dome(x,y),z));
      return {region,step:.9,z0:(x,y)=>k<0?low(x,y):clamp(arc(rings[k]+half,v(x,y))+DEEP-u(x,y),x,y),z1:(x,y)=>k===rings.length-1?dome(x,y):clamp(arc(rings[k+1]-half,v(x,y)),x,y)};
    }));
    const inBall=(x,y)=>PuzzleSolid.within(ball,x,y)||PuzzleSolid.distance(ball)(x,y)<.002;
    const floorArm=intersection(outline,[[[10,10+EAR],[10,10-EAR],[10+EAR,10],[S,S-EAR],[S,S],[S-EAR,S],[10+0,10+EAR]]]);
    const post=intersection(outline,rect(S-BAR,S-BAR,S,S)),arm=EAR;
    // An arm leaves the ball along this line. Above it the arm leans at 45 degrees, so it prints in the air.
    const part=Array.from({length:9},(_,i)=>{ const x=BAR*i/8; return [x,(arm+Math.sqrt(2*(R*R-x*x)-arm*arm))/2]; }),under=(x,y,u)=>{ const d=inBall(x,y)?dome(x,y):0,z=u-arm; return z>d+.004?z:d; };
    const wallArm=(region,u)=>({region,step:1.2,z0:(x,y)=>under(x,y,u(x,y)),z1:(x,y)=>Math.max(under(x,y,u(x,y)),Math.min(top(x,y),u(x,y)+arm))});
    return stack([
      {region:difference(ball,...skins,band,mark),z0:fall,z1:dome},{region:difference(band,...skins,mark),z0:DEEP,z1:(x,y)=>Math.max(DEEP+.4,dome(x,y))},...bands,
      ...(mark.length?[{region:difference(mark,band),z0:fall,z1:(x,y)=>dome(x,y)-INK},{region:intersection(mark,band),z0:DEEP,z1:(x,y)=>dome(x,y)-INK}]:[]),
      {region:difference(floorArm,ball),z0:fall,z1:BAR},
      {region:difference(intersection(floorArm,ball),mark),z0:dome,z1:(x,y)=>Math.max(BAR,dome(x,y))},
      {region:post,z0:fall,z1:top},
      {region:intersection(outline,rect(S-BAR,0,S,S)),z0:S-BAR,z1:top},{region:intersection(outline,rect(0,S-BAR,S,S)),z0:S-BAR,z1:top},
      wallArm(intersection(outline,rect(13,0,S,BAR)),x=>x),wallArm(intersection(outline,rect(0,13,BAR,S)),(x,y)=>y)
    ],{creases:[inset,...corner,...lines,part,part.map(([x,y])=>[y,x])]});
  }

  // One piece of the face for the upper chunk in cell (x,y,1): an eye behind, half a mouth in front.
  function mark(x,y) {
    const s=x?1:-1,rad=Math.PI/180,list=[],at=(a,b)=>[BALL*Math.cos(b*rad)*Math.sin(a*rad)*s,BALL*Math.sin(b*rad)];
    if (y) for (let i=0;i<40;i++) { const t=Math.PI/20*i; list.push(at(21+8.2*Math.cos(t),22+13.5*Math.sin(t))); }
    else { const c=[0,6],r=37,w=4.2,end=62; for (let i=0;i<=24;i++) { const t=end*i/24*rad; list.push(at(c[0]+(r+w)*Math.sin(t),c[1]-(r+w)*Math.cos(t))); }
      for (let i=1;i<10;i++) { const t=end*rad,q=Math.PI*i/10,k=r+w*Math.cos(q),u=w*Math.sin(q); list.push(at(c[0]+k*Math.sin(t)+u*Math.cos(t),c[1]-k*Math.cos(t)+u*Math.sin(t))); }
      for (let i=24;i>=0;i--) { const t=end*i/24*rad; list.push(at(c[0]+(r-w)*Math.sin(t),c[1]-(r-w)*Math.cos(t))); } }
    const turn=-stand([x,y,1]).rotate,local=list.map(([u,v])=>[u*Math.cos(turn)-v*Math.sin(turn),u*Math.sin(turn)+v*Math.cos(turn)]);
    const area=local.reduce((n,[u,v],i)=>{ const [a,b]=local[(i+1)%local.length]; return n+u*b-a*v; },0); if (area<0) local.reverse();
    return intersection([local],rect(DEEP+.4,DEEP+.4,S,S));
  }

  // Square window with its corners cut, as a hole in a floor or a lid.
  const pane=(a,b,c,d,k=3)=>[[[a+k,b],[c-k,b],[c,b+k],[c,d-k],[c-k,d],[a+k,d],[a,d-k],[a,b+k]]],eye=(x,y)=>pane(x-W/2,y-W/2,x+W/2,y+W/2);
  // The four openings of one face, as spans along one axis: first cell, second cell.
  const spans=p=>[[EDGE,p-BEAM],[p+BEAM,2*p-EDGE]],panes=p=>spans(p).flatMap(u=>spans(p).map(v=>pane(u[0],v[0],u[1],v[1],2.6)));
  const round=(x0,y0,x1,y1,r)=>transform([PuzzleGeometry.rectangle(x1-x0,y1-y0,r)],{dx:(x0+x1)/2,dy:(y0+y1)/2});

  function cage(g) {
    const p=pitch(g),L=2*p,X=3*p,k=3,h=W/2,slabs=[],creases=[];
    const main=round(-T,-T,L+T,L+T,4),porch=round(L-6,-T,X+T,p+T,4),plan=union(main,porch);
    const inside=rect(0,0,L,L),nook=rect(L,0,X,p);
    // Floor
    const low=(r,c)=>{ const e=PuzzleSolid.distance(r),loop=PuzzleSolid.offset(r,-c); loop.forEach(l=>creases.push([...l,l[0]])); return (x,y)=>{ const d=e(x,y); return d>c-.02?0:c-d; }; };
    const foot=low(plan,.8);
    slabs.push({region:difference(plan,...panes(p),eye(2.5*p,.5*p)),z0:(x,y)=>-T+foot(x,y),z1:0});
    // Walls with windows. A strip is the part of a wall that has windows one above the other.
    const strips=[],strip=(x0,y0,x1,y1,along,c,zs,from,to,h2=h,h1=h)=>{
      const near=(x,y)=>Math.max(0,k-(h2-Math.abs((along?y:x)-c)));
      for (const s of [-1,1]) creases.push(along?[[x0,c+s*(h2-k)],[x1,c+s*(h2-k)]]:[[c+s*(h2-k),y0],[c+s*(h2-k),y1]]);
      const region=rect(x0,y0,x1,y1); strips.push({region});
      let last=from; for (const z of zs) { const a=last; slabs.push({region,z0:a,z1:(x,y)=>z-h1+near(x,y)}); last=(x,y)=>z+h1-near(x,y); }
      slabs.push({region,z0:last,z1:to});
    };
    const z1=p/2,top=L,roof=p+(p-W)/2+1.3,Q=W;
    const leg=CUT+1.5*g-.5,rise=2.9,arch=(x,y)=>p+Math.min(rise,Math.min(y,p-y)-leg);
    creases.push([[L,leg+rise],[L+T,leg+rise]],[[L,p-leg-rise],[L+T,p-leg-rise]]);
    // Four openings in every wall. Their top corners are cut at 45 degrees, so each bar bridges less than 20 mm.
    const half=(p-BEAM-EDGE)/2,mid=spans(p).map(([a,b])=>(a+b)/2);
    for (const [along,a,b] of [[0,-T,0],[0,L,L+T],[1,-T,0],[1,L,L+T]]) for (const c of mid) {
      const r=along?[a,c-half,b,c+half]:[c-half,a,c+half,b];
      if (along && b>L && c<p) { const z0=roof,z1=L-EDGE; strip(...r,along,c,[(z0+z1)/2],arch,top,half,(z1-z0)/2); }
      else strip(...r,along,c,mid,0,top,half,half);
    }
    { const d=p+BEAM+k-(roof-p-BEAM); creases.push([[L,d],[L+T+1,d]]); } // the porch roof meets a cut corner here
    { const c=2.5*p+.9,w=9; strip(c-w,-T,c+w,0,0,c,[z1],0,roof,w); strip(c-w,p,c+w,p+T,0,c,[z1],0,roof,w); }
    strip(X,.5*p-h,X+T,.5*p+h,1,.5*p,[z1],0,roof);
    const way=rect(L,0,L+T,p),cut=strips.map(s=>s.region);
    slabs.push({region:difference(main,inside,way,...cut),z0:0,z1:top});
    // The wall over the way to the porch. Its corners follow the cut edges of a chunk, so it bridges under 20 mm.
    slabs.push({region:difference(way,...cut),z0:arch,z1:top});
    slabs.push({region:difference(porch,main,nook,...cut),z0:0,z1:roof});
    // Porch roof: a 45 degree rim that holds a chunk down and needs no support.
    const a=L+T,q=(p-Q)/2,rim=(x,y)=>p+Math.min(q,X-x,Math.min(y,p-y)-leg);
    creases.push([[a,q+leg],[X,q+leg]],[[a,p-q-leg],[X,p-q-leg]],[[X-q,0],[X-q,p]],[[X,leg],[X-q-leg,2*leg+q]],[[X,p-leg],[X-q-leg,p-2*leg-q]]);
    slabs.push({region:difference(rect(a,0,X,p),pane(a+2,q,X-q,p-q,1.5)),z0:rim,z1:roof});
    // Rails for the lid on three sides, with a 45 degree underside. Nothing reaches over the cells.
    const gl=.6*g,r=LIP+gl,H=L+PANE+2.7,far=L+T+9;
    slabs.push({region:difference(main,rect(-r,-r,far,L+r)),z0:top,z1:H});
    slabs.push({region:difference(intersection(main,rect(-r,-r,far,L+r)),rect(0,0,far,L)),z0:(x,y)=>L+PANE+.25+Math.min(x,y,L-y)+r,z1:H});
    creases.push([[-r,-r],[0,0]],[[-r,L+r],[0,L]]);
    // A low ridge behind the lid. The lid clicks over it.
    const b0=L+1.25,b1=L+T-.2;
    creases.push([[b0+.6,p-6],[b0+.6,p+6]],[[b1-.6,p-6],[b1-.6,p+6]]);
    slabs.push({region:rect(b0,p-6,b1,p+6),z0:top-.5,z1:(x,y)=>top+Math.max(0,Math.min(.6,x-b0,b1-x))});
    return stack(slabs,{creases});
  }

  // The lid is a plain rectangle, so it can be cut from a clear sheet.
  const lid=g=>{ const L=2*pitch(g); return stack([{region:rect(-LIP,-LIP,L+1,L+LIP),z0:L+.1,z1:L+.1+PANE}]); };

  // Which way up and which way round a chunk stands so that its round corner
  // points from cell (x,y,z) to the middle of the box.
  const stand=([x,y,z])=>z?{invert:false,rotate:[[2,1],[3,0]][x][y]*Math.PI/2}:{invert:true,rotate:[[3,2],[0,1]][x][y]*Math.PI/2};

  globalThis.CageballMesh={S,BALL,CUT,BAR,EAR,DEEP,T,W,EDGE,BEAM,LIP,PANE,INK,pitch,chunk,mark,cage,lid,stand};
  if (typeof module==="object" && module.exports) module.exports=globalThis.CageballMesh;
})();
