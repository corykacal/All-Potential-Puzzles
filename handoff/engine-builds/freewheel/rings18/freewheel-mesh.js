// Plastic for Freewheel, in millimetres. Five fixed parts and 18 pegs. All print as they stand,
// except the two small tiles, which print upside down.
// Tray: floor, rim and island with 45 degree lips over one side of every track, and a low dome at each crossing.
// Two home plates: flat lips over the other side, each with the doorway of its own pegs.
// Two tiles on the island: the half beside a ring has that ring's colour.
(() => {
  "use strict";
  const {union,difference,intersection,disc,rect,stack,distance}=PuzzleSolid;
  const N=10,C=3,tau=2*Math.PI;       // pegs per ring, steps between crossings
  const range=n=>Array.from({length:n},(_,i)=>i);

  // ---- The loops. Each is straights and arcs that all bend the same way, for a spacing of 22.6 mm.
  // From crossing 0: straight, arc, straight, crossing 3, then straight, arc, straight and half the
  // last arc, and the same again mirrored. Found by a numeric search for loops in which round feet fit.
  const unit=22.6,half=30.29,shape={A:[5.499, 38.113, 87.319, 5.209, 24.329, 114.444, 14.03, 35.71, 21.896],B:[5.698, 38.239, 86.207, 5.183, 24.356, 119.401, 14.148, 37.455, 17.495]};
  function loops(pitch) {
    const k=pitch/unit,ring={};
    for (const r of "AB") {
      const [s0,r0,t0,s1,r1,t1,s2,r2,t2]=shape[r],w=r==="A"?-1:1;        // A turns clockwise, B the other way
      const list=[[s0],[r0,t0],[s0],[s1],[r1,t1],[s2],[r2,2*t2],[s2],[r1,t1],[s1]];
      let p=[0,-half*k],a=Math.PI/2-w*t0/2*Math.PI/180,u=0; const pieces=[];
      for (const [x,t] of list) {
        const dir=[Math.cos(a),Math.sin(a)];
        if (t===undefined) { const l=x*k,from=p; pieces.push({u,l,at:q=>({at:[from[0]+q*dir[0],from[1]+q*dir[1]],dir})}); p=pieces.at(-1).at(l).at; u+=l; }
        else { const R=x*k,c=[p[0]-w*R*dir[1],p[1]+w*R*dir[0]],b=a-w*Math.PI/2,turn=t*Math.PI/180,l=R*turn,f=q=>{ const e=b+w*q/R; return {at:[c[0]+R*Math.cos(e),c[1]+R*Math.sin(e)],dir:[-w*Math.sin(e),w*Math.cos(e)]}; };
          pieces.push({u,l,at:f,c,R,b,turn}); p=f(l).at; a+=w*turn; u+=l; }
      }
      const inner=pieces[3].u,total=u,point=u=>{ const q=pieces.findLast(q=>q.u<=u+1e-9)||pieces[0]; return q.at(u-q.u); };
      // Stops: equal gaps between centres from crossing 0 to crossing 3, and again from there back to crossing 0.
      const even=(from,to,n)=>{ const walk=d=>{ const s=[from]; for (let i=0;i<n;i++) { const a=point(s[i]).at; let lo=s[i]+.8*d,hi=s[i]+1.3*d; for (let j=0;j<40;j++) { const m=(lo+hi)/2,b=point(Math.min(m,total)).at; if (m<total+d && Math.hypot(a[0]-b[0],a[1]-b[1])+Math.max(0,m-total)<d) lo=m; else hi=m; } s.push(lo); } return s; };
        let lo=.9*pitch,hi=1.1*pitch; for (let j=0;j<40;j++) { const m=(lo+hi)/2; if (walk(m)[n]<to) lo=m; else hi=m; } return walk(lo); };
      const stops=[...even(0,inner,C),...even(inner,total,N-C).slice(1)]; stops[C]=inner; stops[N]=total; const stop=i=>stops[i];
      // The loop moved out by e (in when negative): the same centres with other radii.
      const grown=e=>{ const out=pieces.filter(q=>q.c).flatMap(q=>{ const n=Math.ceil(q.turn/.085); return range(n+1).map(i=>{ const t=q.b+w*q.turn*i/n; return [q.c[0]+(q.R+e)*Math.cos(t),q.c[1]+(q.R+e)*Math.sin(t)]; }); }); return [w<0?out.reverse():out]; };
      ring[r]={w,pieces,stop,point,grown};
    }
    // Where peg i of a ring stands t steps past its stop.
    const track=(r,i,t)=>{ const n=((i+t)%N+N)%N,j=Math.floor(n),g=ring[r]; return g.point(g.stop(j)+(n-j)*(g.stop(j+1)-g.stop(j))); };
    const A=i=>track("A",i,0).at,B=i=>track("B",i,0).at;
    // The smallest gap between neighbours' centres at any time.
    let least=Infinity; for (const r of "AB") for (let t=0;t<1;t+=.02) for (let i=0;i<N;i++) { const p=track(r,i,t).at,q=track(r,i+1,t).at; least=Math.min(least,Math.hypot(p[0]-q[0],p[1]-q[1])); }
    return {k,ring,A,B,track,least,cross:half*k,middle:{A:[18*k,0],B:[-18*k,0]}};
  }

  // ---- Heights from the table, and the sizes every part shares.
  function sizes(p) {
    const P=p.pitch,c=p.clearance,foot=.4867*P,floor=2.4,footH=2.4,dome=.4,under=floor+footH+.7,deck=under+2.6,groove=foot+c,fat=.35*P,neck=4.5;
    // The tray's lip starts to lean in just above the rim of the foot, at 45 degrees.
    const lean=floor+2.5+.3*c,lip=groove-(deck-1-lean);
    // rise: a peg is drawn this far over the floor, high enough to clear the domes.
    // brim: height over the deck where the star is done being wide. stem: where the ball starts to widen.
    return {P,c,foot,floor,footH,dome,rise:.45,under,deck,neck,fat,slot:neck+c+.15,groove,lip,lean,border:6,brim:fat-neck+.6,stem:3.4,lipUp:.3,
      door:fat+c+.4,tight:neck+c+.4,band:10,crown:4,thick:Math.min(3.2,P/2-fat-c-.1)};
  }
  // A turned shape from its outline [[radius,height],...], bottom to top.
  function turned(profile,n=40,star=0) {
    const v=[[0,0,profile[0][1]]],f=[],ring=k=>1+k*n;
    // A star has five points. Between them it is cut back towards its core, above the foot only.
    const cut=(r,z,i)=>{ if (!star || z<star || r<=3.3) return r; const k=Math.abs((i%(n/5))/(n/10)-1),core=Math.min(r,4.5); return core+(r-core)*(.6+.4*k); };
    for (const [R,z] of profile) for (let i=0;i<n;i++) { const r=cut(R,z,i),a=tau*i/n,x=q=>Math.round(q*1e4)/1e4; v.push([x(r*Math.cos(a)),x(r*Math.sin(a)),x(z)]); }
    v.push([0,0,profile[profile.length-1][1]]); const top=v.length-1,last=ring(profile.length-1);
    for (let i=0;i<n;i++) {
      const j=(i+1)%n; f.push([0,1+j,1+i],[top,last+i,last+j]);
      for (let k=1;k<profile.length;k++) { const a=ring(k-1),b=ring(k); f.push([a+i,a+j,b+j],[a+i,b+j,b+i]); }
    }
    return {v,f};
  }
  // Peg outlines, height measured from the underside of the foot.
  function outline(kind,z) {
    const F=z.foot,d=z.deck-z.floor,w=z.fat,n=z.neck,foot=[[3.1,.8],[3.9,0],[F-.5,0],[F,.5],[F,z.footH-.4],[F-.4,z.footH],[n,z.footH]];
    const up=w-n;
    if (kind==="star") return [...foot,[n,d+.3],[w,d+.3+up],[w,d+z.brim],[3.3,d+z.brim+.8*(w-3.3)],[2.4,d+10],[1.4,d+10.7]];
    if (kind==="ball") { const t=d+z.stem+up; return [...foot,[n,d+z.stem],[w,t],[w,t+2.2],[w-.9,t+3.1],[w-2.6,t+3.8],[w-5,t+4.2]]; }
    return [...foot,[n,d+6.4],[n-.8,d+7.4],[n-2.2,d+8]];
  }
  // A press fit: a round boss with 0.16 to 0.2 mm of air and three thin ribs that crush by 0.1 mm.
  const hole=4.32,boss=(x,y)=>union(disc(x,y,hole-.2,24),...[0,1,2].map(k=>{ const a=tau*(k/3+1/48),q=hole-.2+.26-.7; return disc(x+q*Math.cos(a),y+q*Math.sin(a),.7,12); }));

  function regions(p) {
    const z=sizes(p),g=loops(p.pitch),A=g.ring.A.grown,B=g.ring.B.grown,k=g.k,rim=z.groove+z.border;
    const box=(x0,y0,x1,y1)=>[[[x0,y0],[x1,y0],[x1,y1],[x0,y1]]];
    // The notch at the front and the back, where the loops meet, is filled.
    const outline=e=>{ const f=24-e,fill=w=>{
        const [a,b]=["A","B"].map(r=>g.ring[r].pieces.filter(q=>q.c)[w<0?3:1]),Ra=a.R+rim+e+f,Rb=b.R+rim+e+f,dx=b.c[0]-a.c[0],dy=b.c[1]-a.c[1],D=Math.hypot(dx,dy),m=(Ra*Ra-Rb*Rb+D*D)/2/D,h=Math.sqrt(Ra*Ra-m*m);
        const o=[1,-1].map(s=>[a.c[0]+m*dx/D-s*h*dy/D,a.c[1]+m*dy/D+s*h*dx/D]).sort((p,q)=>w*(q[1]-p[1]))[0];
        const a0=Math.atan2(a.c[1]-o[1],a.c[0]-o[0]); let a1=Math.atan2(b.c[1]-o[1],b.c[0]-o[0]); while (a1-a0>Math.PI) a1-=tau; while (a1-a0<-Math.PI) a1+=tau;
        const l=[[0,w*(g.cross-4)],...range(13).map(i=>{ const t=a0+(a1-a0)*i/12; return [o[0]+f*Math.cos(t),o[1]+f*Math.sin(t)]; })];
        return [w<0?l:l.reverse()].map(l=>l.reduce((s,p,i)=>{ const q=l[(i+1)%l.length]; return s+p[0]*q[1]-p[1]*q[0]; },0)<0?[...l].reverse():l); };
      // The front edge runs straight across, so that the pillar of the two doorways stands on solid ground.
      const [a,b]=["A","B"].map(r=>g.ring[r].pieces.filter(q=>q.c)[3]),front=[[[b.c[0],b.c[1]-b.R-rim-e],[a.c[0],a.c[1]-a.R-rim-e],[a.c[0],-g.cross],[b.c[0],-g.cross]]];
      return union(A(rim+e),B(rim+e),front,fill(1)); },outer=outline(0);
    const spots=[[31.5,15],[31.5,-15],[33.5,0]],bosses={A:spots.map(([x,y])=>[x*k,y*k]),B:spots.map(([x,y])=>[-x*k,y*k])};
    // At a crossing the walls lose their sharp tips, so a foot a little off line is led in.
    const e=Math.SQRT2*z.groove+1.1,ease=[-1,1].map(w=>box(-e,w*g.cross-e,e,w*g.cross+e));
    const places=range(N).flatMap(i=>[g.A(i),g.B(i)]),scallop=d=>places.map(([x,y])=>disc(x,y,z.fat+z.c+d,24));
    const tips=[-1,1].map(w=>disc(0,w*g.cross,Math.SQRT2*z.groove+1.6,36)),lens=d=>intersection(A(-d),B(-d)),core=difference(lens(z.groove),...ease);
    return {z,g,outer,outline,bosses,box,lens,core,
      // A doorway keeps clear of the heads that pass on the other ring.
      clear:(at,area)=>difference(area,at?A(z.fat+z.c+.2):B(z.fat+z.c+.2)),
      beside:(at,area,d)=>difference(intersection(area,at?B(-d):A(-d)),...places.map(([x,y])=>disc(x,y,z.fat+z.c+.15,24))),
      tracks:union(A(z.groove),B(z.groove),...ease),
      rimLip:difference(union(A(z.groove),B(z.groove)),A(z.lip),B(z.lip),...tips),
      islandLip:difference(lens(z.lip),core,...tips),
      rootA:difference(A(-z.groove),B(z.groove),...ease),rootB:difference(B(-z.groove),A(z.groove),...ease),
      homeA:d=>difference(A(-z.slot-d),B(z.slot+d),...scallop(d)),homeB:d=>difference(B(-z.slot-d),A(z.slot+d),...scallop(d))};
  }
  // ---- The three fixed parts at their places, as printed.
  const kept=new Map();
  function board(p) {
    const key=p.pitch+"/"+p.clearance; if (!kept.has(key)) kept.set(key,make(p)); return kept.get(key);
  }
  function make(p) {
    const q=regions(p),{z,g}=q,K=PuzzleLab.colors,list=[],d=z.deck,h=z.thick,near=z.door,band=z.band;
    const add=(name,color,mesh,over=false)=>{ const b=PuzzleGeometry.bounds(mesh.v); list.push(PuzzleGeometry.part(name,{v:over?mesh.v.map(([x,y,h])=>[x,-y,-h]):mesh.v,f:mesh.f},color,b.lo.map((x,i)=>x+b.size[i]/2),0,over)); };
    // A doorway lies across the track half way between the last place and place 0. u runs along the track,
    // v across it: negative over the home plate, positive over the rim. at=0 is ring A, at=1 ring B.
    const frame=["A","B"].map(r=>{ const {at,dir:T}=g.track(r,N-1,.5),R=r==="A"?[-T[1],T[0]]:[T[1],-T[0]]; return {at,T,R}; });
    const put=(list,at)=>{ const f=frame[at],l=list.map(([u,v])=>[f.at[0]+u*f.T[0]+v*f.R[0],f.at[1]+u*f.T[1]+v*f.R[1]]),area=l.reduce((a,p,i)=>{ const n=l[(i+1)%l.length]; return a+p[0]*n[1]-p[1]*n[0]; },0); return [area<0?l.reverse():l]; };
    // The two outer legs meet on the line x=0 and stand there as one pillar, 0.2 mm apart.
    const side=at=>at?q.box(-200,-200,-.1,200):q.box(.1,-200,200,200);
    const plain=(at,u0,v0,u1,v1)=>put([[u0,v0],[u0,v1],[u1,v1],[u1,v0]],at),box=(at,...w)=>q.clear(at,intersection(plain(at,...w),side(at)));
    const wide=near+band,across=at=>(x,y)=>Math.abs((x-frame[at].at[0])*frame[at].R[0]+(y-frame[at].at[1])*frame[at].R[1]);
    // Each doorway is a thick outline of its own peg: a pointed arch for the stars, a round one for the balls.
    function doorway(kind,at) {
      const v=across(at),low=z.under,slabs=[],star=kind==="star",edge=near+band,sill=d+z.brim+.5;
      const roof=star?(x,y)=>sill+near-v(x,y):(x,y)=>{ const w=v(x,y); return d+z.stem+z.lipUp+near-z.tight+.1+(w>near*.7071?Math.sqrt(Math.max(0,near**2-w*w)):near*1.4142-Math.max(1,w)); };
      const top=star?(x,y)=>sill+near-v(x,y)+1.42*band+z.crown:(x,y)=>d+7.5+z.crown+Math.sqrt(Math.max(0,edge**2-v(x,y)**2));
      const strips=(marks,f)=>marks.slice(1).forEach((b,i)=>f(marks[i],b));
      const cut=(a,b)=>[box(at,-h,-b,h,-a),box(at,-h,a,h,b)];
      strips(star?[0,near]:[0,1,near*.7071,near*.86,near*.96,near],(a,b)=>cut(a,b).forEach(region=>slabs.push({region,z0:roof,z1:top})));
      if (!star) cut(z.tight,near).forEach(region=>slabs.push({region,z0:low,z1:(x,y)=>d+z.stem+z.lipUp+v(x,y)-z.tight}));
      strips(star?[near,edge]:[near,near+2,near+4,edge],(a,b)=>cut(a,b).forEach(region=>slabs.push({region,z0:low,z1:top})));
      // The foot of the arch on the plate follows the track, and keeps clear of the peg at the next stop.
      slabs.push({region:q.beside(at,box(at,-h-2.2,-near-7,h+2.2,-near+.01),near),z0:low,z1:d+2.5});
      return slabs;
    }
    const pocket=[0,1].map(at=>plain(at,-h-.3,z.slot,h+.3,wide+.3)),pit=z.under-.3;
    // The rim of a boss slopes at 45 degrees over the last half mm, so it finds its hole.
    const pin=([x,y])=>{ const full=boss(x,y),e=distance(full); return [{region:full,z0:z.under-.5,z1:(x,y)=>d-.4-Math.max(0,.5-e(x,y))},{region:disc(x,y,hole-.66,24),z0:z.under-.5,z1:d-.4}]; };
    // A home plate: 0.4 mm off its lower edges, which lie on the print bed beside the pegs, and 0.7 mm off the upper ones.
    const plate=(shape,at)=>{ const S=c=>difference(shape(c),...at.map(([x,y])=>disc(x,y,hole+c,24))),e=distance(S(0));
      return [{region:S(0),z0:(x,y)=>z.under+Math.max(0,.4-e(x,y)),z1:(x,y)=>d-Math.max(0,.7-e(x,y))},{region:S(.4),z0:z.under,z1:d-.35},{region:S(.7),z0:z.under,z1:d}]; };
    // The island carries two tiles side by side, each beside the ring of its colour.
    const k=g.k,bar=(l,s,q0,q1)=>s>0?q.box(-q1,-l,-q0,l):q.box(q0,-l,q1,l),well=intersection(q.lens(z.groove-.58),q.box(-20,-8*k,20,8*k)),bottom=d-1.6;
    const tile=s=>{ const l=8*k+.1-.6; return stack([{region:union(intersection(q.lens(z.groove-.4),bar(7.8*k,s,.1,20)),disc(-1.2*s,l,.6,12),disc(-1.2*s,-l,.6,12)),z0:bottom+.2,z1:d+.5},{region:intersection(q.lens(near),bar(13*k,s,.1,20)),z0:d,z1:d+4.5,c1:.6}]); };
    const edge=distance(q.outer),slope=f=>(x,y)=>Math.min(d-1,z.lean+1.05*f(x,y));
    const rim=difference(q.outer,q.tracks);
    add("Tray",PuzzleLab.dark,stack([
      {region:q.outer,z0:(x,y)=>Math.max(0,.6-edge(x,y)),z1:z.floor},{region:q.outline(-.6),z0:0,z1:z.floor},
      {region:rim,z0:z.floor-.5,z1:pit},
      {region:difference(rim,...pocket),z0:z.floor-.5,z1:(x,y)=>d-Math.max(0,.9-edge(x,y))},{region:difference(q.outline(-.9),q.tracks,...pocket),z0:z.floor-.5,z1:d},
      {region:difference(q.rimLip,...pocket),z0:slope(distance(rim)),z1:d},
      {region:difference(q.core,well),z0:z.floor-.5,z1:d},{region:intersection(q.core,well),z0:z.floor-.5,z1:bottom},
      {region:difference(q.islandLip,well),z0:slope(distance(q.core)),z1:d},{region:intersection(q.islandLip,well),z0:slope(distance(q.core)),z1:bottom},
      // A low dome under each crossing drops into the dimple of a foot, so a ring clicks when it stands right.
      ...[-1,1].map(w=>({region:disc(0,w*g.cross,3,24),z0:z.floor-.5,z1:(x,y)=>z.floor+Math.min(z.dome,Math.max(.02,.2*(3-Math.hypot(x,y-w*g.cross))))})),
      {region:union(q.rootA,q.rootB),z0:z.floor-.5,z1:z.under-.05},
      ...[...q.bosses.A,...q.bosses.B].flatMap(pin)]));
    add("Star home",K[0],stack([...plate(q.homeA,q.bosses.A),...doorway("star",0)]));
    add("Ball home",K[3],stack([...plate(q.homeB,q.bosses.B),...doorway("ball",1)]));
    add("Star tile",K[0],tile(1),true); add("Ball tile",K[3],tile(-1),true);
    return {parts:list,regions:q};
  }
  function pegs(p,cells,where) {
    const z=sizes(p),K=PuzzleLab.colors,count={},names={b:["Star","star",K[0]],m:["Ball","ball",K[3]],p:["Pin","pin","#9aa3ad"]},made={};
    return cells.map((k,i)=>{
      const [name,kind,color]=names[k],mesh=made[k]||=turned(outline(kind,z),40,kind==="star"?z.deck-z.floor+.2:0),h=outline(kind,z).at(-1)[1],[x,y]=where(i);
      count[k]=(count[k]||0)+1;
      return {...PuzzleGeometry.part(name+" "+count[k],mesh,color,[x,y,z.floor+z.rise+h/2]),shape:kind};
    });
  }
  globalThis.FreewheelMesh={N,C,loops,sizes,regions,board,pegs,outline,turned};
})();
