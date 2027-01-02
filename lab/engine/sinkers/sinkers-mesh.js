// Printed parts for Sinkers, in mm. The slab lies on its back, the road is at
// y = 0 and the slots run down toward -y.
//
// Body: one piece, printed face down. Coins go in from behind. The back plate
// slides up under a 45 degree lip. Under every stop it has a spring tongue
// with a pip that clicks into a dimple in the coin's foot.
(() => {
  "use strict";
  const {disc,rect,union,difference,intersection,offset,transform,stack,distance}=PuzzleSolid;
  const range=n=>Array.from({length:n},(_,i)=>i);
  const channel=28.7, space=32, pitch=29, rim=5.5, gap=.15;
  // Heights. The ring stands 1 mm behind the plate, so tongues can bend on a table.
  const z={ring:-1,tongue:1.2,inside:2.5,plate:2.6,trench:3.8,roof:6.5,face:10.7,coin:2.55,foot:3.5,top:16.4};
  const spring={long:22,half:3,slit:.9,pip:2.6,rise:.9};
  const land=.6;                     // upright part of the lip on the plate
  // Width of each step, smallest coin first. The coin is that less two gaps.
  const widths=n=>n===3?[12.3,18.3,24.3]:n===4?[10.8,15.3,19.8,24.3]:[10.7,14.1,17.5,20.9,24.3];
  const pill=(x,y0,y1,r)=>union(disc(x,y0,r,64),disc(x,y1,r,64),rect(x-r,Math.min(y0,y1),x+r,Math.max(y0,y1)));
  const lane=(x0,x1,r)=>union(disc(x0,0,r,64),disc(x1,0,r,64),rect(x0,-r,x1,r));
  // Round the top of a wall between two slots, so it guides a coin in.
  const ease=(a,b,y)=>{
    const r=Math.min(3.6,(b-a)/2-.05);
    return union(difference(rect(a-.01,y-r,a+r,y+.01),disc(a+r,y-r,r,48)),difference(rect(b-r,y-r,b+.01,y+.01),disc(b-r,y-r,r,48)));
  };
  function size(layout) {
    const W=layout.slots.length;
    return {x:c=>(c-(W-1)/2)*space,y:l=>-l*pitch,pitch,space,W,deep:Math.max(...layout.slots.map(s=>s.length))};
  }
  function shapes(layout) {
    const s=size(layout),n=layout.slots[layout.funnel].length,w=widths(n),x0=s.x(0),x1=s.x(s.W-1),A=w[n-1]/2;
    const slot=c=>union(...layout.slots[c].map((k,i)=>pill(s.x(c),0,s.y(i+1),w[k-1]/2)));
    const top1=c=>w[layout.slots[c][0]-1]/2,teeth=range(s.W-1);
    const open=union(lane(x0,x1,A),...range(s.W).map(slot),...teeth.map(c=>ease(s.x(c)+top1(c),s.x(c+1)-top1(c+1),-A)));
    const feet=union(lane(x0,x1,channel/2),...range(s.W).map(c=>pill(s.x(c),0,s.y(layout.slots[c].length),channel/2)),
      ...teeth.map(c=>ease(s.x(c)+channel/2,s.x(c+1)-channel/2,-channel/2)));
    const R=channel/2+rim,left=x0-R,right=x1+R,top=R,low=s.y(s.deep)-R,foot=9;
    const edge=union(rect(left,low+foot,right,top-R),rect(left+R,top-R-1,right-R,top),rect(left+foot,low,right-foot,low+foot+1),
      disc(left+R,top-R,R,96),disc(right-R,top-R,R,96),disc(left+foot,low+foot,foot,64),disc(right-foot,low+foot,foot,64));
    const heel=low+4,half=x1+channel/2+2.2,r=channel/2+2.2;
    const slide=d=>union(rect(-half+d,low-60,half-d,0),rect(-half+r,-1,half-r,r-d),disc(-half+r,0,r-d,96),disc(half-r,0,r-d,96));
    return {...s,n,w,slot,open,feet,edge,heel,slide,left,right,top,low,R};
  }
  // Where each tongue sits and which way it runs to its root.
  function tongues(q) {
    const out=[],last=q.W-1;
    for (const c of range(q.W)) for (const l of range(q.n+1)) {
      const side=c===0?1:c===last?-1:0;
      out.push({x:q.x(c),y:q.y(l),turn:side?(l?90:side>0?0:180):l<q.n?-90:0});
    }
    return out;
  }
  const locks=q=>[-1,1].map(s=>({x:s*16,y:q.low+6,turn:s>0?0:180,lock:true}));
  const lay=(t,r)=>transform(r,{rotate:t.turn*Math.PI/180,dx:t.x,dy:t.y});

  function body(layout) {
    const q=shapes(layout),drop=z.plate-land,wide=q.slide(0),narrow=q.slide(drop),below=rect(q.left-5,q.low-5,q.right+5,q.heel);
    const near=distance(narrow),ring=difference(q.edge,wide,below),lip=difference(intersection(q.edge,wide),narrow,below);
    const mark=difference(offset(q.slot(layout.funnel),4.4),offset(q.slot(layout.funnel),3.1),rect(q.left,-q.w[q.n-1]/2-5.5,q.right,q.top));
    const face=difference(q.edge,q.open),solid=difference(q.edge,q.feet);
    // Pips of stops that this body does not have run in a shallow trench.
    const trench=union(...range(q.W).map(c=>rect(q.x(c)-4.2,q.low-1,q.x(c)+4.2,q.y(layout.slots[c].length))));
    const holes=locks(q).map(t=>disc(t.x,t.y,2.8,48));
    return stack([
      {region:ring,z0:z.ring,z1:z.plate,c0:.8,rim:q.edge},
      {region:lip,z0:z.ring,z1:(x,y)=>Math.min(z.plate,land+near(x,y))},
      {region:difference(solid,trench,...holes),z0:z.plate,z1:z.trench},
      {region:solid,z0:z.trench,z1:z.roof},
      {region:face,z0:z.roof,z1:z.face-.8},
      {region:difference(face,mark),z0:z.face-.8,z1:z.face,c1:.8,rim:[...q.edge,...q.open]}]);
  }
  function back(layout,{pips=true}={}) {
    const q=shapes(layout),drop=z.plate-land,wide=offset(q.slide(0),-gap),narrow=offset(q.slide(drop),-gap);
    const above=rect(q.left-5,q.heel-1,q.right+5,q.top+5),near=distance(wide),keep=r=>intersection(r,above);
    const tab=intersection(q.edge,rect(q.left-5,q.low-5,q.right+5,q.heel-gap)),plate=union(tab,keep(narrow));
    const all=[...tongues(q),...locks(q)],g=spring,e=g.half+g.slit;
    const pocket=all.map(t=>lay(t,rect(-e,-e,g.long,e))),arm=all.map(t=>lay(t,rect(-g.half,-g.half,g.long,g.half)));
    const slits=difference(union(...pocket),union(...arm));
    return stack([{region:difference(plate,slits),z0:0,z1:z.tongue},
      {region:difference(plate,...pocket),z0:z.tongue,z1:z.inside},
      {region:difference(keep(difference(wide,narrow)),tab),z0:(x,y)=>Math.max(0,Math.min(z.inside,z.plate-near(x,y))),z1:z.inside},
      ...(pips?all.map(t=>({region:disc(t.x,t.y,t.lock?2.5:g.pip,48),z0:z.tongue,z1:z.inside+g.rise,c1:t.lock?.4:g.rise})):[]),
      ...range(q.W).map(c=>({region:rect(q.x(c)-4,q.low+.1,q.x(c)+4,q.low+1.7),z0:z.inside,z1:z.trench-.15}))]);
  }
  function coin(layout,s,p) {
    const q=shapes(layout),r=q.w[s-1]/2-p.clearance,foot=channel/2-p.clearance,h=z.foot,top=z.top-z.coin;
    const dip=r-1.7,deep=Math.min(1.8,dip*.24),b=spring.pip+.5,cut=1.2;
    const hole=disc(0,0,b,48),tip=disc(0,0,b-cut,48);
    return stack([
      {region:difference(disc(0,0,foot,96),hole),z0:0,z1:h,c0:1,c1:.5,rim:disc(0,0,foot,96)},
      {region:difference(hole,tip),z0:(x,y)=>Math.max(0,Math.min(cut,b-Math.hypot(x,y))),z1:h},
      {region:tip,z0:cut,z1:h},
      {region:difference(disc(0,0,r,96),disc(0,0,dip,64)),z0:h,z1:top,c1:.8,rim:disc(0,0,r,96)},
      {region:disc(0,0,dip,64),z0:h,z1:(x,y)=>top-deep*Math.max(0,1-(x*x+y*y)/(dip*dip)),step:1.6}]);
  }
  const flip=m=>({v:m.v.map(([x,y,h])=>[x,-y,-h]),f:m.f});
  const middle=m=>{ const b=PuzzleGeometry.bounds(m.v); return b.size.map((w,i)=>b.lo[i]+w/2); };
  function parts(layout,p,home) {
    const q=shapes(layout),B=body(layout),P=back(layout),C=PuzzleLab.colors,ink=[null,C[3],C[0],C[5],C[4],C[7]];
    const out=[PuzzleGeometry.part("Body",flip(B),C[1],middle(B),0,true),PuzzleGeometry.part("Back",P,PuzzleLab.dark,middle(P))];
    for (const s of range(q.n).map(i=>i+1)) {
      const m=coin(layout,s,p),[c,l]=home[s],[, ,mz]=middle(m);
      out.push(PuzzleGeometry.part("Coin "+s,m,ink[s],[q.x(c),q.y(l),z.coin+mz]));
    }
    return out;
  }
  globalThis.SinkersMesh={size,shapes,widths,tongues,body,back,coin,parts,flip,middle,z,spring,channel,space,pitch,gap};
})();
