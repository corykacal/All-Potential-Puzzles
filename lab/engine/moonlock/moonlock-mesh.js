// Plastic for Moonlock, in mm. z = 0 is the table under the finished box.
//
// Six moons lie flat on the top plate. Each has a shaft through the plate, a six-sided
// neck and a foot. Under the plate a ring of six spring forks holds all six necks. The
// fork catches the foot, and its two fingers click on the flats of the neck.
// A gem sits in a nest on the floor of the box, under the lid. Four windows show it.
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
  const slide=8.2, spring=2.1;           // how far a neck slides into its fork, finger thickness
  const phi=slide/D;                     // the same slide as a turn of the whole ring
  const collar={r:46.4,a:36.8,w:3.8};    // pegs of the top plate, angle counted from a moon
  const pip=.8;                          // depth of engraved marks

  const polar=(r,a)=>[r*Math.cos(rad(a)),r*Math.sin(rad(a))];
  const at=(r,a,w,n=48)=>disc(...polar(r,a),w,n);
  // A bar along the radius at angle a, from r0 to r1, w wide.
  const bar=(a,r0,r1,w)=>transform(rect(r0,-w/2,r1,w/2),{rotate:rad(a)});
  const hexagon=(r,turn=0)=>[six.map(k=>[r/Math.cos(Math.PI/6)*Math.cos(rad(30+60*k+turn)),r/Math.cos(Math.PI/6)*Math.sin(rad(30+60*k+turn))])];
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
  // A bite is the neighbour's own circle, a little larger. Horn tips are rounded.
  const biteGap=c=>c+.15;
  // Round every sharp tip: cut it 0.8 mm along both sides and bulge the cut a little.
  function blunt(region) {
    return region.map(l=>{
      const n=l.length, drop=l.map(()=>false), bend=i=>{
        const a=l[(i+n-1)%n],b=l[i],c=l[(i+1)%n]; let t=Math.atan2(c[1]-b[1],c[0]-b[0])-Math.atan2(b[1]-a[1],b[0]-a[0]);
        while (t>Math.PI) t-=2*Math.PI; while (t<-Math.PI) t+=2*Math.PI; return t;
      };
      const tip=l.map((_,i)=>bend(i)>.6);
      const walk=(i,d)=>{                // corner points passed on the way fall away
        for (let left=.8,j=i;;) {
          const k=(j+d+n)%n,q=l[j],e=l[k],m=far(e[0]-q[0],e[1]-q[1]); if (tip[k]) left=Math.min(left,.45*m);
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
  // The finger crater sits under a whole stretch of rim, where there is most room.
  function craterAt(bites) {
    const score=k=>bites[k]?-9:0-(bites[(k+1)%6]+bites[(k+5)%6]);
    return six.reduce((b,k)=>score(k)>score(b)?k:b,0);
  }
  const crater={c:11,r:6.6,deep:3.2};
  function moon(name,i,bites,turn,p,color) {
    const c=p.clearance, k=craterAt(bites), spin=clock(i)-60*turn, [x,y]=centre(i);
    const put=region=>transform(region,{rotate:rad(spin),dx:x,dy:y});
    const on=(r,a,w,n=20)=>disc(r*Math.cos(rad(60*k+a)),r*Math.sin(rad(60*k+a)),w,n);
    const body=face(bites,c), pit=on(crater.c,0,crater.r,36);
    const small=[on(7.2,135,2.5),on(8.4,212,1.7)];
    const dots=six.slice(0,i+1).map(n=>{ const u=12.1+2.7*(n%2),v=(Math.floor(n/2)-1)*2.9; return disc(u*Math.cos(rad(60*k))-v*Math.sin(rad(60*k)),u*Math.sin(rad(60*k))+v*Math.cos(rad(60*k)),.9,10); });
    const open=difference(body,pit), low=z.moon, cut=z.top-crater.deep;
    const s=[
      {region:difference(body,...dots),z0:low,z1:low+.6,c0:.4,rim:body},
      {region:body,z0:low+.6,z1:cut},
      {region:open,z0:cut,z1:z.top-.7},
      {region:difference(open,...small),z0:z.top-.7,z1:z.top,c1:.7,rim:open},
      {region:disc(0,0,9.4,36),z0:z.face,z1:low},                            // thin foot ring, so the moon glides
      {region:disc(0,0,shaft,36),z0:z.under+.2,z1:low},
      {region:hexagon(flat),z0:z.ring0-.3,z1:z.under+.2},
      {region:disc(0,0,shaft,36),z0:z.ring0-3.3,z1:z.ring0-.3,c0:.7,c1:shaft-foot}
    ].map(s=>({...s,region:put(s.region),...(s.rim&&{rim:put(s.rim)})}));
    return make(name,s,color,{flip:true});
  }

  // ---- The top plate with the well for the lid ----
  const star=(x,y,r,turn=90)=>[Array.from({length:10},(_,i)=>{ const q=i%2?r*.45:r,a=rad(turn+36*i); return [x+q*Math.cos(a),y+q*Math.sin(a)]; })];
  function marks() {
    const list=[star(0,47.2,3.9)];               // 12 o'clock
    for (const h of [2,4,6,8,10]) { const a=90-30*h; list.push(at(47,a,1.1,12),at(43,a+2,.7,10),at(49.3,a-5,.7,10)); }
    return list;
  }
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
      const hollow=way, mouth=rect(D-20,-20,D+20,-3.3);
      parts.push(transform(difference(offset(hollow,spring,20),hollow,mouth),turnTo));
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
    // The nest. Its hollow follows the lower half of the gem, 0.3 mm wider.
    const g=gem, hollow=(x,y)=>g.z0-.05+Math.max(0,eight(x,y)-g.base-.3)*(g.z1-g.z0)/(g.girdle-g.base), lip=g.base+.3+(nest.top-g.z0+.05)*(g.girdle-g.base)/(g.z1-g.z0);
    s.push({region:difference(disc(0,0,nest.r,60),octagon(lip)),z0:z.floor,z1:nest.top,c1:.6,rim:disc(0,0,nest.r,60)},{region:octagon(lip),z0:z.floor,z1:hollow});
    return make("Box",s,color,{creases:facets(gem.base+.3,lip)});
  }

  // ---- The gem ----
  // Eight sided. base, girdle and table are distances from the middle to a flat. It prints
  // table down. Its upper half leans out by 45 degrees, its lower half leans in.
  const gem={base:4.2,girdle:11.4,table:7.4,z0:5,z1:12.6,z2:13.4,z3:17.4}, nest={r:11.3,top:9.4};
  const octagon=r=>[Array.from({length:8},(_,k)=>polar(r/Math.cos(Math.PI/8),45*k))];
  const eight=(x,y)=>Math.max(...[0,1,2,3,4,5,6,7].map(k=>x*Math.cos(rad(45*k+22.5))+y*Math.sin(rad(45*k+22.5))));
  // Edges between facets, from one eight sided outline to the next, and the outlines.
  const facets=(...r)=>[...r.slice(1).flatMap((q,i)=>octagon(q)[0].map((p,k)=>[octagon(r[i])[0][k],p])),...r.map(q=>[...octagon(q)[0],octagon(q)[0][0]])];
  function jewel(color) {
    const g=gem, low=(x,y)=>g.z0+Math.max(0,eight(x,y)-g.base)*(g.z1-g.z0)/(g.girdle-g.base), high=(x,y)=>g.z3-Math.max(0,eight(x,y)-g.table)*(g.z3-g.z2)/(g.girdle-g.table);
    return make("Gem",[{region:octagon(g.girdle),z0:low,z1:high}],color,{flip:true,creases:facets(g.base,g.table,g.girdle)});
  }

  // ---- The lid ----
  // Windows between the handle and the rim show the gem. The handle says lift me.
  const lidTop=z.face-1.2;         // it can rise 1.6 mm before it meets a moon
  function lid(color) {
    const zs=7.5, neck=17.5, inner=skirt-2, ceiling=18.4, flatR=9.6;
    const roof=(x,y)=>ceiling-Math.max(0,far(x,y)-flatR), under=(x,y)=>neck+Math.max(0,far(x,y)-skirt);
    const a=disc(0,0,skirt,72), b=disc(0,0,inner,72), ring=disc(0,0,flatR,72);
    const windows=difference(disc(0,0,14.2,72),rect(-20,-6,20,6),rect(-1.8,-20,1.8,20));
    const grip=[PuzzleGeometry.rectangle(27,9,3)], gate=rect(-8,-9,8,9), top=x=>42-Math.max(0,Math.abs(x)-8), arch=x=>36-Math.max(0,Math.abs(x)-4);
    return make("Lid",[
      {region:difference(a,b),z0:zs,z1:lidTop,c0:.6,rim:a},
      {region:difference(disc(0,0,20,72),a),z0:under,z1:lidTop,c1:.5,rim:disc(0,0,20,72)},
      {region:difference(b,ring,windows),z0:roof,z1:lidTop},{region:difference(ring,windows),z0:ceiling,z1:lidTop},
      {region:difference(grip,gate),z0:lidTop-1,z1:top,c1:1.2,rim:grip},
      {region:intersection(grip,gate),z0:arch,z1:top,c1:1.2,rim:grip}],color,{creases:[-8,-4,4,8].map(x=>[[x,-9],[x,9]])});
  }

  // Only the moons change with the seed. Keep the last set of the other parts.
  let kept={key:null,list:[]};
  function parts(layout,p) {
    const [yellow,blue,teal,red,,green]=PuzzleLab.colors, key=p.clearance+" "+p.grip;
    if (kept.key!==key) kept={key,list:[lid(red),jewel(green),plate(p,blue),forks(p,teal),tray(p,PuzzleLab.dark)]};
    return [...layout.moons.map((m,i)=>moon("Moon "+(2*i+1),i,m.bites,m.start,p,yellow)),...kept.list.map(q=>({...q}))];
  }
  globalThis.MoonlockMesh={parts,face,craterAt,centre,clock,R,D,z,phi,box,biteGap,skirt,lidTop,flat};
  if (typeof module==="object" && module.exports) module.exports=globalThis.MoonlockMesh;
})();
