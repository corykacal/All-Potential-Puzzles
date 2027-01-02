// Printed parts for Caged Bird, in mm.
//
// Three posts stand round a duck. A cage rides on them. Each collar of the cage
// has one finger that reaches into the maze on its post. Heading a of post k is
// under the finger when the post is turned by -a steps.
//
// The cage prints standing up, so the underside of every finger slopes at 45
// degrees. The posts print head down, so the tops of their walls slope the same
// way. Pulled up, a finger meets a flat wall. Let down, it rests slope on slope.
(() => {
  "use strict";
  if (!globalThis.PuzzleSolid && typeof require==="function") require("../../../docs/solid.js");
  const {union,difference,intersection,disc,rect,offset,transform,distance,stack}=PuzzleSolid;
  const range=n=>Array.from({length:n},(_,i)=>i),rad=d=>d*Math.PI/180;
  const at=[90,210,330];            // directions of the three posts from the middle
  const D={far:48,R:17,core:13.8,pitch:12.5,pin:5.5,first:9.2,head:6.5,lead:.8,slope:65,
    base:{thick:13,cup:5.5,edge:23},stem:{r:9,peg:5,rib:.15},cap:{r:12.5,thick:4.5,play:.5},
    collar:{wall:3.7,high:6,guide:32,span:52},ring:{in:23.6,out:26.8},bars:{n:9,wide:3.4,up:33,round:40,steep:41},
    loop:{out:12.5,hole:8,thick:6.5},nest:{r:21.5,peg:7},beak:{thick:3.2,half:2.6,peg:5,z:27.7,x:15.8}};
  const post=k=>[D.far*Math.cos(rad(at[k])),D.far*Math.sin(rad(at[k]))];
  const height=(levels)=>D.first+(levels-1)*D.pitch+D.pin/2+D.head;
  const top=D.base.thick;           // the upper face of the base
  const P=(r,d)=>[r*Math.cos(rad(d)),r*Math.sin(rad(d))];
  const arc=(r,a,b,step=4)=>{ const n=Math.max(1,Math.ceil(Math.abs(b-a)/step-1e-6)); return range(n+1).map(i=>P(r,a+(b-a)*i/n)); };
  const sector=(r0,r1,a,b,step)=>[[...arc(r1,a,b,step),...arc(r0,b,a,step)]];

  // ---- posts -------------------------------------------------------------
  // Local z is 0 at the upper face of the base. Columns alternate: the lane of
  // a heading, then the wall between two headings. Returns the solid stretches.
  function walls(maze,c) {
    const {headings:A,levels:Z,h,v}=maze,g=c,half=D.pin/2,H=height(Z),out=[];
    const z=k=>D.first+k*D.pitch;
    // At the core a lane at level k runs from lowK to highK. Rows from the bottom.
    const rows=[{kind:"up",k:-1,from:0,to:z(0)-half-g*Math.SQRT2}];
    for (let k=0;k<Z;k++) rows.push({kind:"level",k,from:rows.at(-1).to,to:z(k)+half+g},{kind:"up",k,from:z(k)+half+g,to:k<Z-1?z(k+1)-half-g*Math.SQRT2:H});
    // A pocket that no groove reaches is filled.
    const used=(k,a)=>h[k*A+a]||h[k*A+(a+A-1)%A]||v[k*A+a]||(k?v[(k-1)*A+a]:a===0);
    const open=(row,lane,a)=>row.kind==="level"?(lane?used(row.k,a):h[row.k*A+a]):lane&&(row.k<0?a===0:v[row.k*A+a]);
    for (let a=0;a<A;a++) for (const lane of [true,false]) {
      let run=null;
      rows.forEach((row,i)=>{
        if (open(row,lane,a)) { run=null; return; }
        if (!run) out.push(run={a,lane,from:row.from,to:row.to,first:i,last:i}); else { run.to=row.to; run.last=i; }
      });
    }
    // A corner is cut only where the lane beside it is open.
    for (const w of out) if (!w.lane) {
      const side=(i,e)=>{ const r=rows[i]; return r.kind==="up" && !!open(r,true,(w.a+e)%A); };
      w.low=w.from>0?[side(w.first,0),side(w.first,1)]:[false,false]; w.high=w.to<H?[side(w.last,0),side(w.last,1)]:[side(w.last,0),side(w.last,1)];
    }
    return {out,H};
  }
  function carved(maze,c,turn) {
    const {headings:A}=maze,{out,H}=walls(maze,c),step=360/A,half=D.pin/2+c,lane=Math.asin(half/D.core)*180/Math.PI;
    const flip=d=>-(turn+d),R=D.R,r0=D.core,slabs=[],creases=[],stem=D.base.thick-D.base.cup,bury=.6,e=.8;
    // Corners of the walls lead a finger in. They stand 25 degrees from upright, because a 45 degree
    // corner would lock at a friction of about 0.4. Two of them must fit on the thinnest wall.
    const steep=Math.tan(rad(D.slope)),thin=D.pitch-D.pin-c*(1+Math.SQRT2)-(R-r0),lead=Math.min(D.lead,(thin/2-.06)/steep);
    // The lane keeps one width from the core to the rim, so its sides are straight lines.
    const edge=(a,s,out)=>{ const d=turn+a*step,u=P(1,d),n=[-u[1],u[0]],t=s*half,q=Math.sqrt(out*out-t*t); return [u[0]*q+n[0]*t,-(u[1]*q+n[1]*t)]; };
    const angle=(s,r)=>s*Math.asin(half/r)*180/Math.PI;
    const ground=(x,y)=>Math.max(0,Math.hypot(x,y)-r0);
    const ring=r=>creases.push([...arc(r,0,360,4)]);
    const plan=w=>w.lane?[[...arc(R,turn+w.a*step+angle(-1,R),turn+w.a*step+angle(1,R)),...arc(r0-bury,turn+w.a*step+angle(1,r0-bury),turn+w.a*step+angle(-1,r0-bury))].map(([x,y])=>[x,-y])]
      :[[...arc(R,turn+w.a*step+angle(1,R),turn+(w.a+1)*step-angle(1,R)),...arc(r0-bury,turn+(w.a+1)*step-angle(1,r0-bury),turn+w.a*step+angle(1,r0-bury))].map(([x,y])=>[x,-y])];
    // Distance from the side of a lane, along the rim.
    const from=(a,s)=>{ const d=turn+a*step,u=P(1,d); return (x,y)=>s*(-u[1]*x+u[0]*-y)-half; };
    for (let a=0;a<A;a++) for (const s of [-1,1]) {
      const d=turn+a*step,u=P(1,d),n=[-u[1],u[0]],t=s*(half+lead);
      creases.push([r0-bury,R+1].map(q=>[u[0]*q+n[0]*t,-(u[1]*q+n[1]*t)]));
    }
    const rim=(x,y)=>Math.max(0,Math.hypot(x,y)-(R-e));
    creases.push(arc(R-e,0,360,4));
    for (const w of out) {
      const A0=w.lane?null:from(w.a,1),A1=w.lane?null:from((w.a+1)%A,-1);
      const cut=(pair)=>!w.lane&&pair?(x,y)=>steep*Math.max(0,pair[0]?lead-Math.max(0,A0(x,y)):0,pair[1]?lead-Math.max(0,A1(x,y)):0):()=>0;
      const a=cut(w.high),b=cut(w.low),last=w.to>=H-1e-9,foot=w.from<=1e-9;
      // In print the head is at 0: print height = H - height in use.
      slabs.push({region:plan(w),z0:last?(x,y)=>Math.max(rim(x,y),a(x,y)):(x,y)=>H-w.to+ground(x,y)+a(x,y),z1:foot?(x,y)=>H-rim(x,y):(x,y)=>H-w.from-b(x,y)});
    }
    const core=[arc(r0,0,360,4).slice(0,-1)];
    // A slot across the head, like a big screw, says that the post turns.
    const slot=intersection(core,transform(rect(-20,-3,20,3),{rotate:rad(-turn)}));
    slabs.push({region:difference(core,slot),z0:0,z1:H},{region:slot,z0:3,z1:H});
    // The stem turns in the base, and a ribbed end takes the cap.
    const s=D.stem,long=H+stem+D.cap.play;
    slabs.push({region:disc(0,0,s.r,60),z0:H-1,z1:long});
    slabs.push({region:hex(s.peg),z0:H,z1:(x,y)=>long+D.cap.thick-.3});
    creases.push([...arc(r0-bury,0,360,4)]);
    return stack(slabs,{creases});
  }
  const hex=r=>[range(6).map(i=>P(r/Math.cos(Math.PI/6),60*i))];
  function cap() {
    const s=D.stem,c=D.cap,hole=offset(hex(s.peg),-.1);
    return stack([{region:difference(disc(0,0,c.r,72),hole),z0:0,z1:c.thick,c0:.6,c1:.6,rim:disc(0,0,c.r,72)}]);
  }

  // ---- base and nest -------------------------------------------------------
  // The base prints with its upper face down.
  function base(c) {
    const b=D.base,plan=offset([range(3).map(k=>{ const [x,y]=post(k); return [x,-y]; })],b.edge,24),spots=range(3).map(k=>{ const [x,y]=post(k); return [x,-y]; });
    const holes=union(...spots.map(([x,y])=>disc(x,y,D.stem.r+c,60))),cups=union(...spots.map(([x,y])=>disc(x,y,D.cap.r+.8,72))),mid=disc(0,0,D.nest.peg+.12,60);
    return stack([{region:difference(plan,holes,mid),z0:0,z1:b.thick-b.cup,c0:1.2,rim:plan},{region:difference(plan,cups,mid),z0:0,z1:b.thick,c0:1.2,c1:.8,rim:plan}]);
  }
  // The pond under the duck presses into the middle of the base. It prints with the peg up.
  function nest() {
    const n=D.nest,r=n.r;
    return stack([{region:disc(0,0,r,72),z0:0,z1:2.4,c0:.9},{region:disc(0,0,n.peg,60),z0:0,z1:2.4+6,c1:.6}]);
  }

  // ---- cage --------------------------------------------------------------
  function cage(c) {
    const k=D.collar,b=D.bars,g=D.ring,l=D.loop,slabs=[],creases=[],ri=D.R+c,ro=ri+k.wall,F=[];
    const spots=range(3).map(post),bores=union(...spots.map(([x,y])=>disc(x,y,ri,90)));
    const floor=.5,ring=difference(union(offset([spots],ro,30),disc(0,0,g.out,90)),disc(0,0,g.in,90),bores);
    const mouth=(x,y)=>{ let e=9; for (const [a,b] of spots) e=Math.min(e,Math.hypot(x-a,y-b)-ri); return .8*Math.max(0,1-Math.max(0,e)/.65); };
    for (const [x,y] of spots) creases.push(arc(ri+.65,0,360,4).map(([p,q])=>[p+x,q+y]));
    slabs.push({region:ring,z0:mouth,z1:k.high,c1:.8,rim:offset([spots],ro,30)});
    // A tall guide on the inner side of every collar keeps the cage from tipping.
    spots.forEach(([x,y],i)=>{
      const back=at[i]+180,guide=transform(sector(ri,ro,back-k.span,back+k.span,4),{dx:x,dy:y});
      slabs.push({region:guide,z0:mouth,z1:(X,Y)=>k.guide-Math.max(0,.8-(Math.hypot(X-x,Y-y)-ri))});
      // The finger. Its inner end is the pin.
      const u=P(1,at[i]),n=[-u[1],u[0]],w=D.pin/2,ch=1.1,tip=D.core+c,box=(r0,r1,t)=>[[[r0,-t],[r1,-t],[r1,t],[r0,t]].map(([r,t])=>[x+u[0]*r+n[0]*t,y+u[1]*r+n[1]*t])];
      const along=(X,Y)=>(X-x)*u[0]+(Y-y)*u[1],across=(X,Y)=>Math.abs((X-x)*n[0]+(Y-y)*n[1]),hi=D.first+w,lo=D.first-w;
      for (const t of [-1,1]) creases.push([tip-1,ro+2].map(r=>[x+u[0]*r+n[0]*t*(w-ch),y+u[1]*r+n[1]*t*(w-ch)]));
      for (const r of [ri]) creases.push([-9,9].map(t=>[x+u[0]*r+n[0]*t,y+u[1]*r+n[1]*t]));
      const shave=(X,Y)=>Math.tan(rad(D.slope))*Math.max(0,across(X,Y)-(w-ch));
      slabs.push({region:box(tip,ro-.3,w),z0:(X,Y)=>Math.max(0,lo-Math.max(0,along(X,Y)-tip))+shave(X,Y),z1:(X,Y)=>hi-shave(X,Y)});
    });
    // Bars: an upright part, then a pointed dome that never leans past 45 degrees.
    const outer=dome(g.out,b.round+g.out-g.in),inner=dome(g.in,b.round),rim=3.4;
    for (let i=0;i<b.n;i++) {
      const d=at[0]+360*i/b.n,turn=r=>transform(r,{rotate:rad(d)}),w=b.wide/2,stops=[...range(13).map(j=>rim+(g.in-rim)*j/12),...range(4).map(j=>g.in+(g.out-g.in)*(j+1)/4)];
      for (const r of stops) creases.push([-w-1,w+1].map(t=>turn([[[r,t],[r,t],[r,t]]])[0][0]));
      slabs.push({region:turn(rect(g.in,-w,g.out,w)),z0:0,z1:(x,y)=>outer(Math.hypot(x,y))});
      slabs.push({region:turn(rect(rim,-w,g.in,w)),z0:(x,y)=>inner(Math.max(rim,Math.hypot(x,y))),z1:(x,y)=>outer(Math.max(rim,Math.hypot(x,y)))});
    }
    const crown=outer(rim),hub=6.2;
    slabs.push({region:disc(0,0,hub,48),z0:(x,y)=>inner(Math.max(rim,Math.hypot(x,y))),z1:crown+1.5});
    for (const q of [rim,4.3,5.2]) creases.push(arc(q,0,360,7.5));
    // The ring on top, drawn across x. Both its hole and its foot end in 45 degree points.
    const mid=crown+1+l.out,y=l.thick/2,S=Math.SQRT1_2;
    const sole=crown-3,near=z=>Math.abs(z-crown-1.5)<.002?crown+1.5:z,low=x=>near(Math.max(sole,Math.abs(x)<l.out*S?mid-l.out/S+Math.abs(x):mid-Math.sqrt(Math.max(0,l.out**2-x*x)))),high=x=>mid+Math.sqrt(Math.max(0,l.out**2-x*x));
    const roof=x=>Math.abs(x)<l.hole*S?mid+l.hole/S-Math.abs(x):mid+Math.sqrt(Math.max(0,l.hole**2-x*x)),sill=x=>mid-Math.sqrt(Math.max(0,l.hole**2-x*x));
    const xs=[0,sole-mid+l.out/S,crown+1.5-mid+l.out/S,4.3,l.hole*S,7,7.7,l.hole,l.out*S,10,11.2,12,12.4]; for (const x of xs) for (const s of [-1,1]) creases.push([[s*x,-y-1],[s*x,y+1]]);
    slabs.push({region:union(rect(-l.out,-y,-l.hole,y),rect(l.hole,-y,l.out,y)),z0:x=>low(x),z1:x=>high(x)},
      {region:rect(-l.hole,-y,l.hole,y),z0:x=>low(x),z1:x=>sill(x)},{region:rect(-l.hole,-y,l.hole,y),z0:x=>roof(x),z1:x=>high(x)});
    return stack(slabs,{creases});
  }
  // Middle of the grip ring, above the bottom of the cage.
  const grip=()=>dome(D.ring.out,D.bars.round+D.ring.out-D.ring.in)(3.4)+1+D.loop.out;
  // Height of an arc that starts upright at radius r0 and leans in up to the steepest angle.
  function dome(r0,round) {
    const b=D.bars,end=rad(b.steep),turned=r0-round*(1-Math.cos(end));
    return r=>r>=r0?b.up:r>turned?b.up+round*Math.sin(Math.acos(1-(r0-r)/round)):b.up+round*Math.sin(end)+(turned-r)/Math.tan(end);
  }

  // ---- duck --------------------------------------------------------------
  function duck() {
    const slabs=[],creases=[],oval=(x,y,a,b,n=60)=>[range(n).map(i=>[x+a*Math.cos(2*Math.PI*i/n),y+b*Math.sin(2*Math.PI*i/n)])];
    const a=18,b=13.5,rho=(x,y)=>Math.hypot(x/a,y/b),lip=4.5;
    for (const q of [.35,.6,.75,.87,.95]) creases.push([...oval(0,0,a*q,b*q)[0],oval(0,0,a*q,b*q)[0][0]]);
    const back=(x,y)=>6+13*Math.sqrt(Math.max(0,1-rho(x,y)**2));
    const tail=(x,y)=>10+.62*(-10-x)-.1*y*y,under=(x,y)=>Math.max(0,rho(x,y)-.75)*4*lip;
    slabs.push({region:union(oval(0,0,a,b),oval(-15,0,8,6.5,40)),z0:under,z1:(x,y)=>Math.max(under(x,y)+1.2,back(x,y),x<-9?tail(x,y):0),step:1.6});
    // Head and neck
    const hx=6,hz=29.5,r=9.8,dist=(x,y)=>Math.hypot(x-hx,y);
    for (const q of [.3,.55,.7071,.85,.94,.985]) creases.push([...disc(hx,0,r*q,48)[0],disc(hx,0,r*q,48)[0][0]]);
    const skull=disc(hx,0,r,48),low=(x,y)=>hz-r*Math.SQRT2+dist(x,y),high=(x,y)=>hz+Math.sqrt(Math.max(0,r*r-dist(x,y)**2));
    const eyes=union(disc(11.3,4.6,1.8,20),disc(11.3,-4.6,1.8,20)),b0=D.beak,slot=intersection(skull,rect(hx+r-b0.peg-.6,-b0.half-.1,40,b0.half+.1)),all=difference(skull,eyes,slot),sill=b0.z-b0.thick/2-.1,roof=b0.z+b0.thick/2+.1;
    slabs.push({region:difference(disc(hx,0,7.1,48),slot),z0:10,z1:hz},{region:intersection(disc(hx,0,7.1,48),slot),z0:10,z1:sill},
      {region:all,z0:low,z1:high},{region:eyes,z0:low,z1:(x,y)=>high(x,y)-2.4},{region:slot,z0:low,z1:sill},{region:slot,z0:roof,z1:high});
    return stack(slabs,{creases});
  }
  // The beak prints flat and its tongue presses into the head. Its middle is at the front of the head.
  function beak() {
    const b=D.beak,lip=[range(40).map(i=>{ const t=2*Math.PI*i/40; return [2.6+5.6*Math.cos(t),6.6*Math.sin(t)]; })];
    return stack([{region:lip,z0:0,z1:b.thick,c0:.7,c1:1.1},{region:rect(-b.peg,-b.half,1,b.half),z0:0,z1:b.thick,c0:.3}]);
  }
  const names=["Left post","Right post","Back post"];
  globalThis.BirdCageMesh={D,at,post,height,top,walls,carved,cap,base,nest,cage,grip,duck,beak,dome,names};
})();
