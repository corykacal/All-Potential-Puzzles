// Plastic for Moonlock, in mm. z = 0 is the table under the finished box.
//
// Six moons lie flat on the top plate. Each has a shaft through the plate, a six-sided
// neck and a foot. Under the plate a ring of six spring forks holds all six necks. The
// fork catches the foot, and its two fingers click on the flats of the neck.
// A red edge lines every bite of a moon, so that one can see where its rim is missing.
// All edges of a moon are one part. Its flat base lies between the moon and the plate.
// A gem sits in a nest on the floor of the box, under the lid. The lid is mostly window.
//
// Shapes are written as they stand in the finished box. Moons and top plate are then
// turned over, because they print face down. Everything prints without supports.
(() => {
  "use strict";
  if (!globalThis.PuzzleSolid && typeof require==="function") require("../../../docs/solid.js");
  const {disc,rect,union,difference,intersection,transform,offset,stack}=PuzzleSolid;
  const six=[0,1,2,3,4,5], rad=a=>a*Math.PI/180;
  const R=20, D=36.25;             // moon radius, moon centre from the middle
  const clock=i=>60-60*i;          // moon i stands at 2i+1 o'clock
  const centre=i=>[D*Math.cos(rad(clock(i))),D*Math.sin(rad(clock(i)))];
  const z={floor:2.4,ring0:11,ring1:17.9,under:18,face:22,moon:22.4,top:29.4};
  const shaft=6.4, flat=4.1, foot=4.75;     // radii: shaft, flats of the neck, flat part of the foot
  const box=53, wall=2.6, skirt=17.5;    // outer radius, wall, lid skirt radius
  const slide=8.2, spring=1.6;           // how far a neck slides into its fork, finger thickness
  const phi=slide/D;                     // the same slide as a turn of the whole ring
  const collar={r:46.4,a:36.8,w:3.8};    // pegs of the top plate, angle counted from a moon
  const pip=.8;                          // depth of engraved marks

  const polar=(r,a)=>[r*Math.cos(rad(a)),r*Math.sin(rad(a))];
  const at=(r,a,w,n=48)=>disc(...polar(r,a),w,n);
  // A bar along the radius at angle a, from r0 to r1, w wide.
  const bar=(a,r0,r1,w)=>transform(rect(r0,-w/2,r1,w/2),{rotate:rad(a)});
  const hexagon=(r,turn=0)=>[six.map(k=>[r/Math.cos(Math.PI/6)*Math.cos(rad(30+60*k+turn)),r/Math.cos(Math.PI/6)*Math.sin(rad(30+60*k+turn))])];
  // The neck is six-sided with a shallow hollow in every side. The fingers of the fork have
  // low bumps that sit in them. Bumps on hollows pull a moon home from much further away
  // than flat fingers on flat sides would, even when the plastic is rough.
  const bump={r:3,high:.3};
  const neck=()=>difference(hexagon(flat),...six.map(k=>disc(...polar(flat+bump.r-bump.high,60*k),bump.r,40)));
  const far=Math.hypot;

  // ---- From the finished pose to the way a part prints ----
  const mirror=region=>region.map(l=>l.map(([x,y])=>[x,-y]).reverse());
  const turned=h=>typeof h==="function"?(x,y)=>-h(x,-y):-h;
  const over=s=>({region:mirror(s.region),z0:turned(s.z1),z1:turned(s.z0)});
  // 45 degree bevels. The kernel can cut them too, but this is ten times faster: the
  // slope starts at a copy of the outline moved inward. Material lies left of every loop.
  const inset=(l,d)=>l.map((b,i)=>{
    const a=l[(i+l.length-1)%l.length],c=l[(i+1)%l.length],p=far(b[0]-a[0],b[1]-a[1]),q=far(c[0]-b[0],c[1]-b[1]);
    const n=[-(b[1]-a[1])/p,(b[0]-a[0])/p],m=[-(c[1]-b[1])/q,(c[0]-b[0])/q],k=d/Math.max(.5,1+n[0]*m[0]+n[1]*m[1]);
    return [b[0]+(n[0]+m[0])*k,b[1]+(n[1]+m[1])*k];
  });
  function bevel({region,z0,z1,c0=0,c1=0,rim=region},lines) {
    const d=c0||c1?PuzzleSolid.distance(rim):null, height=(z,c,sign)=>{
      if (!c) return z;
      for (const l of rim) { const k=inset(l,c); lines.push([...k,k[0]]); }
      return (x,y)=>{ const e=d(x,y); return (typeof z==="function"?z(x,y):z)+(e>c-.04?0:sign*(c-e)); };
    };
    return {region,z0:height(z0,c0,1),z1:height(z1,c1,-1)};
  }
  function make(name,slabs,color,{flip=false,creases=[]}={}) {
    const lines=[...creases], list=slabs.map(s=>bevel(s,lines));
    const mesh=stack(flip?list.map(over):list,{creases:flip?lines.map(l=>mirror([l])[0]):lines});
    const {lo,hi}=PuzzleGeometry.bounds(mesh.v),c=lo.map((x,i)=>(x+hi[i])/2);
    return PuzzleGeometry.part(name,mesh,color,flip?[c[0],-c[1],-c[2]]:c,0,flip);
  }

  // ---- A moon ----
  // A bite is the neighbour's own circle, a little larger, and evenly so. Then a neighbour
  // that is dragged along touches with the very tip of its horn first, where the push turns
  // it back and does not wedge. Horn tips are rounded.
  const biteGap=c=>c+.25;
  // Round every sharp tip: cut it 0.8 mm along both sides and bulge the cut a little.
  function blunt(region) {
    return region.map(l=>{
      const n=l.length, drop=l.map(()=>false), bend=i=>{
        const a=l[(i+n-1)%n],b=l[i],c=l[(i+1)%n]; let t=Math.atan2(c[1]-b[1],c[0]-b[0])-Math.atan2(b[1]-a[1],b[0]-a[0]);
        while (t>Math.PI) t-=2*Math.PI; while (t<-Math.PI) t+=2*Math.PI; return t;
      };
      const tip=l.map((_,i)=>bend(i)>.6);
      const walk=(i,d)=>{                // corner points passed on the way fall away
        let way=0; for (let j=i,k;way<2;j=k) { k=(j+d+n)%n; way+=far(l[k][0]-l[j][0],l[k][1]-l[j][1]); if (tip[k]) break; }
        for (let left=Math.min(.8,.45*way),j=i;;) {
          const k=(j+d+n)%n,q=l[j],e=l[k],m=far(e[0]-q[0],e[1]-q[1]);
          if (m>left) return [q[0]+(e[0]-q[0])*left/m,q[1]+(e[1]-q[1])*left/m];
          left-=m; drop[k]=true; j=k;
        }
      };
      const nose=l.map((b,i)=>{ if (!tip[i]) return null; const A=walk(i,-1),B=walk(i,1); return [A,[(A[0]+B[0]+1.2*b[0])/3.2,(A[1]+B[1]+1.2*b[1])/3.2],B]; });
      return l.flatMap((b,i)=>nose[i]||(drop[i]?[]:[b]));
    });
  }
  function face(bites,c) {
    const cut=six.filter(k=>bites[k]).map(k=>disc(...polar(D,60*k),R+biteGap(c),72));
    const raw=difference(disc(0,0,R,72),...cut);
    return blunt(raw);
  }
  // Dots that number a moon go where its rim is whole.
  function plainSide(bites) {
    const score=k=>bites[k]?-9:0-(bites[(k+1)%6]+bites[(k+5)%6]);
    return six.reduce((b,k)=>score(k)>score(b)?k:b,0);
  }
  // Thickness of the red edge, radius and height of its base, air between it and the moon.
  const edge={w:2.4,r:16.4,high:1.8,gap:.18,hub:9.4};
  const area=l=>l.reduce((t,[x,y],i)=>{ const [X,Y]=l[(i+1)%l.length]; return t+(x*Y-X*y)/2; },0);
  function moon(i,bites,turn,p,yellow,red) {
    const c=p.clearance, k=plainSide(bites), spin=clock(i)-60*turn, [x,y]=centre(i), e=edge, hour=2*i+1;
    const put=region=>transform(region,{rotate:rad(spin),dx:x,dy:y});
    const near=w=>six.filter(k=>bites[k]).map(k=>disc(...polar(D,60*k),R+biteGap(c)+w,72));
    const body=face(bites,c), plain=difference(body,...near(e.w+e.gap)), lined=intersection(body,union(...near(e.w)));
    const low=z.moon, step=low+e.high, base=difference(union(intersection(body,disc(0,0,e.r,72)),lined),disc(0,0,e.hub+e.gap,36));
    // Round the base the moon reaches down to the plate. Crumbs between two bites fall away.
    const round=difference(plain,disc(0,0,e.r+e.gap,72)).filter(l=>area(l)>12);
    const hub=union(disc(0,0,e.hub,36),...[30,150,270].map(a=>at(e.hub-.32,a,.6,10)));
    const dots=six.slice(0,i+1).map(n=>{ const u=11.7+2.7*(n%2),v=(Math.floor(n/2)-1)*2.9,q=rad(60*k); return disc(u*Math.cos(q)-v*Math.sin(q),u*Math.sin(q)+v*Math.cos(q),.9,10); });
    const set=s=>s.map(s=>({...s,region:put(s.region),...(s.rim&&{rim:put(s.rim)})}));
    return [make("Moon "+hour,set([
      {region:plain,z0:step+.15,z1:z.top,c1:.7,rim:body},
      {region:round,z0:low,z1:step+.15,c0:.4,rim:body},
      {region:hub,z0:low,z1:step+.15},
      {region:disc(0,0,e.hub,36),z0:z.face,z1:low},                         // thin foot ring, so the moon glides
      {region:disc(0,0,shaft,36),z0:z.under+.2,z1:z.face},
      {region:neck(),z0:z.ring0-.3,z1:z.under+.2},
      {region:disc(0,0,shaft,36),z0:z.ring0-3.3,z1:z.ring0-.3,c0:.7,c1:shaft-foot}
    ]),yellow,{flip:true}),make("Edge "+hour,set([
      {region:difference(base,...dots),z0:low,z1:low+.6,c0:.4,rim:base},
      {region:base,z0:low+.6,z1:step},
      {region:lined,z0:step,z1:z.top,c1:.7,rim:body}
    ]),red)];
  }

  // ---- The top plate with the well for the lid ----
  const star=(x,y,r,turn=90)=>[Array.from({length:10},(_,i)=>{ const q=i%2?r*.45:r,a=rad(turn+36*i); return [x+q*Math.cos(a),y+q*Math.sin(a)]; })];
  const marks=()=>[star(0,47.2,3.9)];            // 12 o'clock
  function plate(p,color) {
    const c=p.clearance, hole=Math.max(.15,c-.1), well=skirt+c, seat=20+c, zp=17.5+c-.1;
    const outline=disc(0,0,box,96), cone=(x,y)=>zp+Math.min(2.5,Math.max(0,far(x,y)-well));
    const holes=six.map(i=>disc(...centre(i),shaft+hole,36)), mouth=disc(0,0,seat,72), tube=disc(0,0,well+2,72);
    const flatPart=difference(outline,mouth,...holes), s=[
      {region:flatPart,z0:z.under,z1:z.face-pip},
      {region:difference(flatPart,...marks()),z0:z.face-pip,z1:z.face,c1:pip,rim:flatPart},   // the bed side: no bulge may reach a shaft or the lid
      {region:difference(mouth,tube),z0:z.under,z1:cone},
      {region:difference(tube,disc(0,0,well,72)),z0:z.floor+.2,z1:cone}];
    for (const i of six) {
      const a=clock(i)+collar.a,q=polar(collar.r,a),peg=union(hexagon(3,a),...[0,120,240].map(t=>at(2.68,a+t,.6,10)));
      s.push({region:disc(...q,collar.w,24),z0:z.ring0,z1:z.under});
      s.push({region:transform(peg,{dx:q[0],dy:q[1]}),z0:4.6,z1:z.ring0,c0:.6});
    }
    return make("Top plate",s,color,{flip:true});
  }

  // ---- The ring of spring forks ----
  function forks(p,color) {
    const c=p.clearance, gap=flat-p.grip, entry=shaft+c+.05, parts=[], holes=[];
    for (const i of six) {
      const a=clock(i), turnTo={rotate:rad(a)};
      const way=union(rect(D-gap,-9,D+gap,3),disc(...polar(D,phi*180/Math.PI),entry,40));
      const nub=t=>disc(D+t*(gap+bump.r-bump.high),0,bump.r,40), hollow=difference(way,nub(1),nub(-1)), mouth=rect(D-20,-20,D+20,-3.3);
      parts.push(transform(difference(offset(way,spring,20),hollow,mouth),turnTo));
      holes.push(transform(difference(hollow,rect(D-20,-20,D+20,-8)),turnTo));
      parts.push(bar(a+28.5,22,46.2,5),bar(a+48.8,22,28.6,3.5));
    }
    const hub=difference(disc(0,0,24.6,72),disc(0,0,skirt+c+2.5,72));
    const shape=difference(union(hub,...parts),...holes);
    // The first two layers are 0.3 mm smaller all round, so a bulge cannot pinch a neck.
    return make("Latch ring",[{region:offset(shape,-.3,4),z0:z.ring0,z1:z.ring0+.4},{region:shape,z0:z.ring0+.4,z1:z.ring1}],color);
  }

  // ---- The box ----
  function tray(p,color) {
    const c=p.clearance, outline=disc(0,0,box,96), inside=disc(0,0,box-wall,96), rest=difference(disc(0,0,23.2,72),disc(0,0,skirt+c+2.6,72));
    const s=[{region:outline,z0:0,z1:z.floor,c0:1},{region:difference(outline,inside),z0:z.floor,z1:z.under-.05}], low=[rest], sockets=[];
    for (const i of six) {
      const a=clock(i), q=polar(collar.r,a+collar.a);
      low.push(bar(a+40,22,29.5,3.8),intersection(disc(...q,6,28),inside));
      sockets.push(transform(hexagon(3.18,a+collar.a),{dx:q[0],dy:q[1]}));
      s.push({region:bar(a+40,25,29.5,3.8),z0:z.ring0-.1,z1:z.under-.3,c1:.6});
    }
    const posts=union(...low), bored=difference(posts,...sockets);
    s.push({region:posts,z0:z.floor,z1:4.2},{region:bored,z0:4.2,z1:z.ring0-.1,c1:.5,rim:bored.filter(l=>l.length===6)});
    // The nest. Its hollow follows the lower half of the gem, 0.5 mm wider. The walls lean
    // out by 47 degrees, so the gem cannot stick.
    const g=gem, hollow=(x,y)=>g.z0-.05+Math.max(0,eight(x,y)-g.base-.5)*(g.z1-g.z0)/(g.girdle-g.base), lip=g.base+.5+(nest.top-g.z0+.05)*(g.girdle-g.base)/(g.z1-g.z0);
    s.push({region:difference(disc(0,0,nest.r,60),octagon(lip)),z0:z.floor,z1:nest.top,c1:.6,rim:disc(0,0,nest.r,60)},{region:octagon(lip),z0:z.floor,z1:hollow});
    return make("Box",s,color,{creases:facets(gem.base+.5,lip)});
  }

  // ---- The gem ----
  // Eight sided. base, girdle and table are distances from the middle to a flat. It prints
  // table down. Its upper half leans out by 45 degrees, its lower half leans in.
  const gem={base:4.2,girdle:12.2,table:8.2,z0:5.9,z1:13.5,z2:14.3,z3:18.3}, nest={r:12,top:10.3};
  const octagon=r=>[Array.from({length:8},(_,k)=>polar(r/Math.cos(Math.PI/8),45*k))];
  const eight=(x,y)=>Math.max(...[0,1,2,3,4,5,6,7].map(k=>x*Math.cos(rad(45*k+22.5))+y*Math.sin(rad(45*k+22.5))));
  // Edges between facets, from one eight sided outline to the next, and the outlines.
  const facets=(...r)=>[...r.slice(1).flatMap((q,i)=>octagon(q)[0].map((p,k)=>[octagon(r[i])[0][k],p])),...r.map(q=>[...octagon(q)[0],octagon(q)[0][0]])];
  function jewel(color) {
    const g=gem, low=(x,y)=>g.z0+Math.max(0,eight(x,y)-g.base)*(g.z1-g.z0)/(g.girdle-g.base), high=(x,y)=>g.z3-Math.max(0,eight(x,y)-g.table)*(g.z3-g.z2)/(g.girdle-g.table);
    return make("Gem",[{region:octagon(g.girdle),z0:low,z1:high}],color,{flip:true,creases:facets(g.base,g.table,g.girdle)});
  }

  // ---- The lid ----
  // The lid is mostly window. Four claws reach in over the gem like the setting of a ring,
  // and the gem cannot pass between them. Two wide claws carry the handle, which arches over
  // the window and says lift me. It stays clear of the moons that lean in. The window has a
  // rim 0.8 mm deep for a clear pane, which slides in under the arch. The pane is optional.
  const lidTop=z.face-1.2, view={r:14.2,claw:8.2,arm:10,seat:15,deep:.8};   // it can rise 1.6 mm before it meets a moon
  function lid(color) {
    // The skirt is long, so that the lid also slides when it is pulled at one end.
    const zs=3, inner=skirt-2, v=view, low=lidTop-v.deep;
    const roof=(x,y)=>18.4-Math.max(0,far(x,y)-9.6), under=(x,y)=>17.5+Math.max(0,far(x,y)-skirt);
    const a=disc(0,0,skirt,72), b=disc(0,0,inner,72), hole=disc(0,0,v.r,72), seat=disc(0,0,v.seat,72);
    // Claws are flat underneath, at 45 degrees, so that they print without support.
    const wide=intersection(union(rect(-20,-3,-v.claw,3),rect(v.claw,-3,20,3)),seat), slim=intersection(union(rect(-1.6,-20,1.6,-v.claw),rect(-1.6,v.claw,1.6,20)),seat);
    const slope=i=>(x,y)=>Math.min(19.15,28-Math.abs(i?y:x)), bend=28-19.15;
    const ring=difference(b,seat), ledge=difference(seat,hole,wide,slim);
    const grip=[PuzzleGeometry.rectangle(26.4,6,2)], gate=rect(-v.arm,-9,v.arm,9), top=x=>42-Math.max(0,Math.abs(x)-8.4), arch=x=>37.5-Math.max(0,Math.abs(x)-5);
    return make("Lid",[
      {region:difference(a,b),z0:zs,z1:lidTop,c0:.6,rim:a},
      {region:difference(disc(0,0,20,72),a),z0:under,z1:lidTop,c1:.5,rim:disc(0,0,20,72)},
      {region:ring,z0:roof,z1:lidTop},{region:ledge,z0:roof,z1:low},
      {region:wide,z0:slope(0),z1:lidTop},{region:slim,z0:slope(1),z1:low},
      {region:difference(grip,gate),z0:lidTop-1,z1:top,c1:1.2,rim:grip},
      {region:intersection(grip,gate),z0:arch,z1:top,c1:1.2,rim:grip}],color,{creases:[...[-bend,-5,5,bend].map(x=>[[x,-9],[x,9]]),[[-1.6,bend],[1.6,bend]],[[-1.6,-bend],[1.6,-bend]]]});
  }
  // The clear pane: a disc with two flat sides, so that it passes between the legs.
  const paneShape=()=>intersection(disc(0,0,view.seat-.3,96),rect(.4-view.arm,-20,view.arm-.4,20));

  // Only the moons change with the seed. Keep the last set of the other parts.
  let kept={key:null,list:[]};
  function parts(layout,p) {
    const [yellow,blue,teal,red,,green]=PuzzleLab.colors, key=p.clearance+" "+p.grip;
    if (kept.key!==key) kept={key,list:[lid(red),jewel(green),plate(p,blue),forks(p,teal),tray(p,PuzzleLab.dark)]};
    return [...layout.moons.flatMap((m,i)=>moon(i,m.bites,m.start,p,yellow,red)),...kept.list.map(q=>({...q}))];
  }
  globalThis.MoonlockMesh={parts,view,paneShape,gem,face,neck,bump,centre,clock,R,D,z,phi,box,biteGap,skirt,lidTop,flat};
  if (typeof module==="object" && module.exports) module.exports=globalThis.MoonlockMesh;
})();
