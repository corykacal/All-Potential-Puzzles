// Printed parts for Punchcard, in mm. x is the way the bar travels, y runs
// across the sliders and z is up, with z = 0 on top of the floor. The sliders
// print as they lie, the tray upside down, the bar on its side.
(() => {
  "use strict";
  if (!globalThis.PuzzleSolid && typeof require==="function") require("../../../docs/solid.js");
  const {union,difference,rect,stack}=PuzzleSolid;
  // Along x, measured from the middle of a prong.
  const PITCH=5.4,NECK=1.6,TIP=3.8,NARROW=1.9,WIDE=4.15,REACH=2.2;
  // Across y.
  const TAB=1.8,LANE=2.2,MARGIN=2.25,FOOT=2.5,WALL=2,LIP=2.6,SIDE=7,CARD=9;
  // Up z. low and high are the bottom of a prong when the bar is down and up.
  const Z={floor:1.2,low:1.5,lane:6,high:6.2,top:10.8,rim:12.9,ridge:13.2,base:-2.4,tip:2.4,tab:4.6,hook:4,foot:4.6,under:12.2,bar:18.2,lift:.25};
  const DROP=Z.high-Z.low,SHOE=24;
  const sum=a=>a.reduce((x,y)=>x+y,0);

  // Where everything sits. places[i] is how many places slider i has, docks the
  // list of rules in the order of the card, step how far a slider moves.
  function plan(spec,c=.3) {
    const {places,docks,step=7}=spec,X=[]; let x=0;
    docks.forEach((d,e)=>{ if (e) x+=PITCH*(d.free===docks[e-1].free?2:1); X.push(x); });
    const x0=X[0]-NARROW-2.55,x1=x+WIDE+2.55,n=places.length,half=Math.ceil(n/2);
    let y=LIP+WALL; const comps=[]; let trough;
    places.forEach((m,i)=>{
      if (i===half) { trough=[y,y+CARD+2*c]; y=trough[1]+WALL; }
      const depth=(m-1)*step+2*LANE+2*MARGIN,y0=y+c;
      comps.push({y0:y,y1:y+depth+(m-1)*step+2*c,at:y0,depth,prong:y0+MARGIN+LANE+(m-1)*step,m});
      y=comps[i].y1+WALL;
    });
    return {spec,c,step,X,x0,x1,comps,trough,foot:(trough[0]+trough[1])/2,width:y-WALL+WALL+LIP,left:x0-c-SIDE,right:x1+c+SIDE,
      lane:(i,k)=>MARGIN+LANE+(places[i]-1-k)*step};
  }
  // The open parts of slider i in its own frame: low under the lane floor, high
  // above it, and the ledges that hang over a crossing.
  function voids(p,i) {
    const {docks}=p.spec,m=p.comps[i].m,low=[],high=[],ledges=[],last=p.X.length-1;
    for (let k=0;k<m;k++) high.push([k===0?p.x0-1:p.X[0]-NARROW,p.lane(i,k)-LANE,k===m-1?p.x1+1:p.X[last]+WIDE,p.lane(i,k)+LANE]);
    docks.forEach((d,e)=>{ const x=p.X[e];
      if (d.free===i) {
        const a=p.lane(i,Math.min(d.from,d.to)),b=p.lane(i,Math.max(d.from,d.to));
        low.push([x-NARROW,b-LANE,x+WIDE,a+LANE]); high.push([x-NARROW,b,x+NARROW,a]);
        ledges.push([x+NARROW,b+LANE,x+WIDE,a-LANE]);
      } else for (const k of d.need[i]) low.push([x-NARROW,p.lane(i,k)-LANE,x+WIDE,p.lane(i,k)+LANE]);
    });
    return {low,high,ledges};
  }
  const R=r=>rect(...r),far=400;
  function slider(p,i) {
    const {depth}=p.comps[i],{low,high,ledges}=voids(p,i),full=rect(p.x0,0,p.x1,depth);
    const slabs=[{region:full,z0:0,z1:Z.floor,c0:.4},{region:difference(full,...low.map(R)),z0:Z.floor,z1:Z.lane},
      {region:difference(full,...high.map(R),...ledges.map(R)),z0:Z.lane,z1:Z.top}];
    for (const y of [0,depth-1.9]) slabs.push({region:rect(p.x0+2.4,y,p.x1-2.4,y+1.9),z0:Z.top,z1:Z.ridge,c1:.4});
    for (const l of ledges) slabs.push({region:R(l),z0:Z.lane+.05-REACH,z1:Z.top,c0:REACH,rim:rect(l[0],-far,l[0]+far,far)});
    return stack(slabs);
  }
  // Openings through both ends of the tray for the prongs and the foot.
  const gates=p=>[...p.comps.map(q=>[q.prong-LANE,q.prong+LANE]),[p.foot-FOOT-.5,p.foot+FOOT+.5]].sort((a,b)=>a[0]-b[0]);
  function pegs(p) {
    const g=gates(p),edges=[[LIP,LIP],...g,[p.width-LIP,p.width-LIP]],out=[];
    for (let i=1;i<edges.length;i++) if (edges[i][0]-edges[i-1][1]>7) for (const x of [(p.left+p.x0-p.c)/2,(p.right+p.x1+p.c)/2]) out.push([x,(edges[i-1][1]+edges[i][0])/2]);
    return out;
  }
  const hexagon=([x,y],a)=>[Array.from({length:6},(_,i)=>{ const t=(i+.5)*Math.PI/3,r=a/Math.sqrt(3); return [x+r*Math.cos(t),y+r*Math.sin(t)]; })];
  // Printed upside down, so that every lip lies on the bed.
  function tray(p) {
    const {c}=p,turn=r=>r.map(l=>l.map(([x,y])=>[x,-y]).reverse()),inner=[p.x0-c,p.x1+c];
    const body=rect(p.left,LIP,p.right,p.width-LIP),top=rect(p.left,0,p.right,p.width);
    const room=p.comps.map(q=>rect(inner[0],q.y0,inner[1],q.y1)),under=p.comps.map(q=>rect(inner[0]+1.9,q.y0,inner[1]-1.9,q.y1));
    const card=rect(inner[0],p.trough[0],inner[1],p.trough[1]),slot=rect(inner[0],p.foot-FOOT-.8,inner[1],p.foot+FOOT+.8);
    const gate=gates(p).map(([a,b])=>rect(p.left-1,a,p.right+1,b));
    const holes=pegs(p).map(q=>hexagon(q,4.2)),deep=7,H=Z.rim,at=(z0,z1)=>({z0:H-z1,z1:H-z0}),gateFloor=Z.high-.3;
    const lip=H-(Z.high+Z.hook+Z.lift);
    return stack([{region:turn(difference(top,...under,slot,...gate)),z0:0,z1:H-Z.top-c,c0:.4},
      {region:turn(difference(top,...room,card,...gate)),z0:H-Z.top-c,z1:lip},
      {region:turn(difference(body,...room,card,...gate)),...at(deep,H-lip)},
      {region:turn(difference(body,...room,card,...gate,...holes)),...at(gateFloor,deep)},
      {region:turn(difference(body,...room,card,...holes)),...at(0,gateFloor)}].filter(s=>s.z1-s.z0>1e-6));
  }
  const base=p=>{ const full=rect(p.left,0,p.right,p.width),hole=rect(p.x0-p.c,p.trough[0],p.x1+p.c,p.trough[1]);
    return stack([{region:difference(full,hole),z0:Z.base,z1:0,c0:.4},...pegs(p).map(q=>({region:hexagon(q,4.1),z0:0,z1:6.4,c1:.5}))]); };
  // The card. open[e] says whether rule e is punched.
  function card(p,open) {
    const y0=p.trough[0]+p.c,y1=p.trough[1]-p.c,full=rect(p.x0,y0,p.x1,y1),holes=p.X.filter((_,e)=>open[e]).map(x=>rect(x-NARROW,p.foot-FOOT-.4,x+NARROW,p.foot+FOOT+.4));
    const post=rect(p.x0,p.foot-FOOT-.2,p.X[0]-NECK-.6,p.foot+FOOT+.2),bumps=[p.x0+8,(p.x0+p.x1)/2,p.x1-8].flatMap(x=>[rect(x-1,y0-.5,x+1,y0),rect(x-1,y1,x+1,y1+.5)]);
    return stack([{region:union(full,...bumps),z0:Z.base,z1:0,c0:.3},{region:full,z0:0,z1:Z.top-DROP-.3},{region:difference(full,...holes),z0:Z.top-DROP-.3,z1:Z.top},{region:post,z0:Z.top,z1:Z.rim+2.5,c1:.5}]);
  }
  // The bar on its side: first number across the sliders, second up, third along the travel.
  function bar(p) {
    const {c}=p,W=p.width,cut=.8,slabs=[];
    const prong=(y,w,z0,k)=>[[[y-w+k,z0],[y+w-k,z0],[y+w,z0+k],[y+w,Z.under],[y-w,Z.under],[y-w,z0+k]]];
    const beam=rect(-3.2,Z.under,W+3.2,Z.bar);
    const legs=[[-3.2,-c,LIP-c],[W+c,W+3.2,W-LIP+c]].map(([a,b,t])=>union(rect(a,0,b,Z.under),rect(Math.min(a,t),0,Math.max(b,t),Z.hook)));
    slabs.push({region:beam,z0:0,z1:2*NECK+4.8,c0:.5,c1:.8},...legs.map(r=>({region:r,z0:0,z1:2*NECK+4.8,c0:.5})));
    const shoes=[[-3.2,LIP-c],[W-LIP+c,W+3.2]].map(([a,b])=>rect(a,0,b,Z.hook));
    shoes.forEach(r=>slabs.push({region:r,z0:2*NECK+4.8,z1:SHOE,c1:.8}));
    for (const q of p.comps) {
      const low=rect(q.prong-TAB,cut,q.prong+TAB,Z.tab),all=prong(q.prong,TAB,0,cut);
      const toe=PuzzleSolid.intersection(all,rect(q.prong-TAB,0,q.prong+TAB,cut)),shaft=PuzzleSolid.intersection(all,rect(q.prong-TAB,Z.tab,q.prong+TAB,Z.under));
      slabs.push({region:toe,z0:0,z1:NECK+TIP,c0:cut,c1:cut,rim:rect(-far,0,far,far)},{region:low,z0:0,z1:NECK+TIP,c1:REACH,rim:rect(-far,-far,far,Z.tip+REACH)},{region:shaft,z0:0,z1:2*NECK});
    }
    const foot=prong(p.foot,FOOT,Z.foot,cut),toe=rect(p.foot-FOOT,Z.foot,p.foot+FOOT,Z.foot+cut);
    slabs.push({region:PuzzleSolid.intersection(foot,toe),z0:0,z1:2*NECK,c0:cut,c1:cut,rim:rect(-far,Z.foot,far,far)},{region:difference(foot,toe),z0:0,z1:2*NECK});
    return stack(slabs);
  }
  // Everything standing at the start: the bar at the first hole and up, every slider near.
  function parts(p,open) {
    const G=PuzzleGeometry,C=PuzzleLab.colors,list=[],mx=(p.left+p.right)/2,my=p.width/2;
    const put=(name,mesh,color,at,invert)=>{ const {lo,size}=G.bounds(mesh.v); list.push(G.part(name,mesh,color,at(lo,size),0,invert)); };
    const plain=(dy=0)=>(lo,s)=>[lo[0]+s[0]/2-mx,lo[1]+s[1]/2-my+dy,lo[2]+s[2]/2];
    put("Bar",bar(p),C[0],(lo,s)=>lo.map((x,i)=>x+s[i]/2));
    p.comps.forEach((q,i)=>put("Slider "+(i+1),slider(p,i),C[1],plain(q.at)));
    put("Card",card(p,open),C[3],plain());
    put("Tray",tray(p),PuzzleLab.dark,(lo,s)=>[lo[0]+s[0]/2-mx,0,Z.rim/2],true);
    put("Floor",base(p),PuzzleLab.dark,plain());
    return list;
  }
  // Puts the bar upright with its first hole position at x and its prongs d below the top.
  const stand=(p,x,d=0)=>({rotate:2*Math.PI/3,axis:[1,1,1],pivot:[0,0,0],dx:x-NECK-(p.left+p.right)/2,dy:-p.width/2,dz:Z.high-d});
  globalThis.PunchcardMesh={plan,voids,gates,parts,stand,slider,tray,base,card,bar,PITCH,NECK,TIP,NARROW,WIDE,TAB,LANE,FOOT,LIP,Z,DROP,SHOE};
})();
