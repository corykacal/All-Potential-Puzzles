// Plastic for Freewheel, in millimetres. Five fixed parts and 22 pegs. All print as they stand,
// except the two small tiles, which print upside down.
// Tray: floor, rim and island with 45 degree lips over one side of every track.
// Two home plates: flat lips over the other side, each with the doorway of its own pegs.
// Two tiles on the island: the half beside a ring has that ring's colour.
(() => {
  "use strict";
  const {union,difference,intersection,disc,rect,stack,distance}=PuzzleSolid;
  const N=12,C=3,tau=2*Math.PI;       // pegs per ring, steps between crossings
  const range=n=>Array.from({length:n},(_,i)=>i);

  // ---- The loops. Two equal rounded squares that cross at the middles of their sides.
  // Worked out with ring A centred on (0,0), ring B on (s,s) and the doors at crossing (0,s).
  // Everything is then turned half round, so the doors stand at the front of the board.
  function loops(pitch,round=1.4) {
    const r=round*pitch;                    // corner radius of the centre line
    // Quarter of a loop, from the middle of one side to the middle of the next.
    const quarter=s=>{
      const e=s-r,arc=r*Math.PI/2,L=2*e+arc;
      // Starts at (0,s) heading +x, ends at (s,0) heading -y. u may run past both ends.
      const at=u=>u<=e?[u,s]:u>=e+arc?[s,s-r-(u-e-arc)]:[e+r*Math.sin((u-e)/r),e+r*Math.cos((u-e)/r)];
      return {L,at};
    };
    const turn=([x,y],k)=>{ for (let i=0;i<((k%4)+4)%4;i++) [x,y]=[y,-x]; return [x,y]; };
    const whole=s=>{ const q=quarter(s); return u=>{ const k=Math.floor(u/q.L); return turn(q.at(u-k*q.L),k); }; };
    const next=(at,u,d)=>{ const p=at(u); let lo=u+.8*d,hi=u+1.6*d; for (let i=0;i<50;i++) { const m=(lo+hi)/2,q=at(m); if (Math.hypot(q[0]-p[0],q[1]-p[1])<d) lo=m; else hi=m; } return lo; };
    // Size the square so that three equal steps of one pitch lead from crossing to crossing.
    let lo=Math.max(r,pitch)+.01,hi=3*pitch;
    for (let i=0;i<50;i++) { const s=(lo+hi)/2,at=whole(s); let u=0; for (let k=0;k<C;k++) u=next(at,u,pitch); if (u>quarter(s).L) lo=s; else hi=s; }
    const s=(lo+hi)/2,at=whole(s),L=quarter(s).L;
    // Places of the pegs when the ring stands t steps past a stop: equal gaps all round.
    const stops=[0,next(at,0,pitch)]; stops.push(L-stops[1],L);
    const e=s-r,arc=r*Math.PI/2,breaks=[(e+arc-stops[2])/(L-stops[2]),e/stops[1]].sort((a,b)=>a-b);
    // Where peg i of ring A or B stands t steps past its stop, and the corner it is rounding, if any.
    const mirror=([x,y])=>[s-y,s-x],half=([x,y])=>[s-x,s-y];
    const track=(ring,i,t)=>{
      const n=i+t,k=Math.floor(n/C),j=Math.min(C-1,Math.floor(n-k*C)),u=stops[j]+(n-k*C-j)*(stops[j+1]-stops[j]),m=ring==="A"?p=>turn(p,k):p=>mirror(turn(p,k));
      return {at:half(m(at(u))),corner:u>e-1e-6&&u<e+arc+1e-6?half(m([e,e])):null,angle:(ring==="A"?-1:1)*(Math.min(Math.max(u,e),e+arc)-e)/r};
    };
    const A=i=>track("A",i,0).at,B=i=>track("B",i,0).at;
    // The smallest gap between neighbours' centres at any time, less one pitch.
    let least=Infinity; for (let t=0;t<1;t+=.02) for (let i=0;i<C;i++) { const p=track("A",i,t).at,q=track("A",i+1,t).at; least=Math.min(least,Math.hypot(p[0]-q[0],p[1]-q[1])); }
    return {s,r,A,B,track,breaks,least,middle:{A:half([0,0]),B:half([s,s])}};
  }

  // ---- Heights from the table, and the sizes every part shares.
  function sizes(p) {
    const P=p.pitch,c=p.clearance,foot=P/2-.15,floor=2.4,footH=2.4,under=floor+footH+.4,deck=under+3,groove=foot+c,fat=.3667*P;
    // The tray's lip starts to lean in just above the rim of the foot, at 45 degrees.
    const lean=floor+2+.3*c,lip=groove-(deck-1-lean);
    return {P,c,foot,floor,footH,under,deck,neck:4,fat,slot:4+c+.15,groove,lip,lean,border:6,
      door:fat+c+.35,tight:4+c+.4,roof:12.8,band:5,from:fat+c+.55,to:P-fat-c-.05};
  }
  // A turned shape from its outline [[radius,height],...], bottom to top.
  function turned(profile,n=36) {
    const v=[[0,0,profile[0][1]]],f=[],ring=k=>1+k*n;
    for (const [r,z] of profile) for (let i=0;i<n;i++) { const a=tau*(i+.5)/n,x=q=>Math.round(q*1e4)/1e4; v.push([x(r*Math.cos(a)),x(r*Math.sin(a)),x(z)]); }
    v.push([0,0,profile[profile.length-1][1]]); const top=v.length-1,last=ring(profile.length-1);
    for (let i=0;i<n;i++) {
      const j=(i+1)%n; f.push([0,1+j,1+i],[top,last+i,last+j]);
      for (let k=1;k<profile.length;k++) { const a=ring(k-1),b=ring(k); f.push([a+i,a+j,b+j],[a+i,b+j,b+i]); }
    }
    return {v,f};
  }
  // Peg outlines, height measured from the underside of the foot.
  function outline(kind,z) {
    const F=z.foot,d=z.deck-z.floor,w=z.fat,n=z.neck,foot=[[F-.5,0],[F,.5],[F,z.footH-.4],[F-.4,z.footH],[n,z.footH]];
    if (kind==="bell") return [...foot,[n,d+.3],[w,d+.3+w-n],[w,d+4.2],[w-1.4,d+5.1],[n,d+7],[n-.5,d+8.8],[n-1.4,d+9.5],[n-1,d+10.3],[n-1,d+11.1],[n-2,d+12.1]];
    if (kind==="mushroom") return [...foot,[n,d+4.5],[w,d+4.5+w-n],[w,d+4.5+w-n+.7],[w-.6,d+6.6+w-n],[w-2,d+7.9+w-n],[w-4,d+8.8+w-n],[w-5.6,d+9.1+w-n]];
    return [...foot,[n,d+10.2],[n-.5,d+11.2],[n-1.6,d+11.9]];
  }
  // A press fit: a round boss with 0.16 to 0.2 mm of air and three thin ribs that crush by 0.1 mm.
  const hole=4.32,boss=(x,y)=>union(disc(x,y,hole-.2,24),...[0,1,2].map(k=>{ const a=tau*(k/3+1/48),q=hole-.2+.26-.7; return disc(x+q*Math.cos(a),y+q*Math.sin(a),.7,12); }));

  // A loop's centre line moved out by d (in when negative) is again a rounded square.
  function square(c,half,r,n=11) {
    return [range(4).flatMap(k=>range(n+1).map(i=>{ const a=tau/4*(k+i/n),x=[1,-1,-1,1][k],y=[1,1,-1,-1][k]; return [c+x*(half-r)+r*Math.cos(a),c+y*(half-r)+r*Math.sin(a)]; }))];
  }
  function regions(p) {
    const z=sizes(p),g=loops(p.pitch),{s,r}=g,A=d=>square(0,s+d,r+d),B=d=>square(s,s+d,r+d),half=s/2,rim=z.groove+z.border;
    const flip=([x,y])=>[s-x,s-y];
    // The notch on the outside of each crossing is filled by a round that touches both loops.
    const e=s-r,outline=d=>{ const R=r+rim+d,f=22-d; const ca=[-e,e],cb=[s-e,s+e],mid=ca.map((x,i)=>(x+cb[i])/2),far=Math.sqrt((R+f)**2-Math.hypot(ca[0]-cb[0],ca[1]-cb[1])**2/4)/Math.SQRT2,o=[mid[0]-far,mid[1]+far];
    const a0=Math.atan2(ca[1]-o[1],ca[0]-o[0]),a1=Math.atan2(cb[1]-o[1],cb[0]-o[0]),fill=[[...range(13).map(i=>{ const a=a0+(a1-a0)*i/12; return [o[0]+f*Math.cos(a),o[1]+f*Math.sin(a)]; }),[2,s-2]]];
      return union(A(rim+d),B(rim+d),fill,fill.map(l=>l.map(flip))); },outer=outline(0);
    const home=[[-half,half-4.5],[1.6-half,1.6-half],[half-4.5,-half]],bosses={A:home,B:home.map(flip)};
    // At a crossing the walls lose their sharp tips, so a foot a little off line is led in.
    const ease=[[0,s],[s,0]].map(([x,y])=>{ const q=2*z.groove+1.6; return [[x-q,y],[x,y-q],[x+q,y],[x,y+q]]; });
    const places=range(N).flatMap(i=>[g.A(i),g.B(i)]).map(flip),scallop=d=>places.map(([x,y])=>disc(x,y,z.fat+z.c+d,24));
    const tips=[[0,s],[s,0]].map(([x,y])=>disc(x,y,z.foot+3.2-.15*Math.max(0,18-z.P)+.4*Math.max(0,z.P-18),24));
    return {z,g,s,outer,outline,bosses,beside:(at,box,d)=>difference(intersection(box,at?B(-d):A(-d)),...places.map(([x,y])=>disc(x,y,z.fat+z.c+.15,24))),lens:d=>intersection(A(-d),B(-d)),
      tracks:union(A(z.groove),B(z.groove),ease),inner:union(intersection(A(-z.groove),B(-z.groove))),ease,
      rimLip:difference(union(A(z.groove),B(z.groove)),A(z.lip),B(z.lip),...tips),
      islandLip:difference(intersection(A(-z.lip),B(-z.lip)),difference(intersection(A(-z.groove),B(-z.groove)),ease),...tips),
      rootA:difference(A(-z.groove),B(z.groove),ease),rootB:difference(B(-z.groove),A(z.groove),ease),
      homeA:d=>difference(A(-z.slot-d),B(z.slot+d),...scallop(d)),homeB:d=>difference(B(-z.slot-d),A(z.slot+d),...scallop(d))};
  }
  // ---- The three fixed parts at their places, as printed.
  const kept=new Map();
  function board(p) {
    const key=p.pitch+"/"+p.clearance; if (!kept.has(key)) kept.set(key,make(p)); return kept.get(key);
  }
  function make(p) {
    const q=regions(p),{z,s}=q,K=PuzzleLab.colors,list=[],d=z.deck,from=z.from,arch=from+.5,to=z.to,near=z.door,tight=z.tight,roof=z.roof,band=z.band;
    const add=(name,color,mesh,over=false)=>{
      const v=mesh.v.map(([x,y,h])=>[s-x,s-y,h]),b=PuzzleGeometry.bounds(v);
      list.push(PuzzleGeometry.part(name,{v:over?v.map(([x,y,h])=>[x,-y,-h]):v,f:mesh.f},color,b.lo.map((x,i)=>x+b.size[i]/2),0,over));
    };
    // A doorway lies across the track half way between two stops. u is the distance from the crossing
    // along the track, v across it: negative over the home plate, positive over the rim.
    // at=0 puts it over ring A, at=1 over ring B (the same plan, mirrored through the corner).
    const put=(list,at)=>[list.map(([u,v])=>at?[v*-1,s+u]:[-u,s+v])];
    const box=(at,u0,v0,u1,v1)=>put(at?[[u0,v0],[u0,v1],[u1,v1],[u1,v0]]:[[u0,v0],[u0,v1],[u1,v1],[u1,v0]],at);
    // Both doorways end at the corner of the rim, so they meet there along the diagonal.
    const g=.2,wide=near+band,ends=at=>put([[from,near],[to-g,to-2*g],[wide+1.2,wide-g],[wide+3.7,wide-g],[wide+3.7,near]],at);
    const across=at=>at?(x=>Math.abs(x)):((x,y)=>Math.abs(y-s));
    function doorway(kind,at) {
      const v=across(at),low=z.under,slabs=[],dome=(x,y)=>d+roof+band-.3-(kind==="bell"?.06:.045)*Math.max(0,v(x,y)-1)**2;
      const cut=(a,b)=>{ const out=[box(at,arch,-b,to,-a)]; if (a<near) out.push(box(at,arch,a,to,Math.min(b,near))); return out; };
      const both=(a,b,z0,z1)=>cut(a,b).forEach(region=>slabs.push({region,z0,z1}));
      // The outer leg stands in a pocket of the rim and is split from the other doorway along the diagonal.
      const leg=ends(at);
      const slim=4.2,skirt=(x,y)=>d+5.3+near-v(x,y)+1.414*slim,post=tight+slim;
      if (kind==="bell") {
        both(0,tight,d+roof,dome); both(tight,near,(x,y)=>d+5.3+near-v(x,y),dome);
        both(near,post,low,dome); slabs.push({region:box(at,arch,-wide,to,-post),z0:low,z1:skirt});
        slabs.push({region:leg,z0:low,z1:(x,y)=>Math.min(dome(x,y),skirt(x,y))});
        slabs.push({region:box(at,arch,-2.4,to,2.4),z0:d+roof+1,z1:(x,y)=>d+roof+band+2.2-.3*Math.max(0,v(x,y)-1)**2});
      } else {
        const brim=(x,y)=>Math.max(d+roof-5.4+Math.max(0,wide-v(x,y))*-1+2,d+4.4+v(x,y)-tight-1.414*slim);
        both(0,tight,d+roof,dome); both(tight,near,low,(x,y)=>d+4.4+v(x,y)-tight); both(tight,near,d+roof,dome);
        both(near,post,low,dome); slabs.push({region:box(at,arch,-wide,to,-post),z0:brim,z1:dome});
        slabs.push({region:leg,z0:low,z1:dome});
      }
      // The foot of the arch on the plate follows the track, and keeps clear of the peg at the next stop.
      slabs.push({region:q.beside(at,box(at,arch,-near-5.5,to+3.4,-near+.01),near),z0:low,z1:d+4.5});
      return slabs;
    }
    const pocket=[0,1].flatMap(at=>[box(at,from-.3,z.slot,to+.3,wide+.3),box(at,to,z.slot,wide+4,wide+.3),box(at,3,3,from,from)]),pit=z.under-.3;
    // The rim of a boss slopes at 45 degrees over the last half mm, so it finds its hole.
    const pin=([x,y])=>{ const full=boss(x,y),e=distance(full); return [{region:full,z0:z.under-.5,z1:(x,y)=>d-.4-Math.max(0,.5-e(x,y))},{region:disc(x,y,hole-.66,24),z0:z.under-.5,z1:d-.4}]; };
    // A home plate: 0.4 mm off its lower edges, which lie on the print bed beside the pegs, and 0.7 mm off the upper ones.
    const plate=(shape,at)=>{ const S=c=>difference(shape(c),...at.map(([x,y])=>disc(x,y,hole+c,24))),e=distance(S(0));
      return [{region:S(0),z0:(x,y)=>z.under+Math.max(0,.4-e(x,y)),z1:(x,y)=>d-Math.max(0,.7-e(x,y))},{region:S(.4),z0:z.under,z1:d-.35},{region:S(.7),z0:z.under,z1:d}]; };
    // The island carries two tiles side by side. Lengths run from crossing to crossing, q is the distance from the line between them.
    const k=p.pitch/18,bar=(l,q0,q1)=>[[[-l,q0],[l,q0],[l,q1],[-l,q1]].map(([a,b])=>[s/2+(a+b)/Math.SQRT2,s/2+(b-a)/Math.SQRT2])];
    const well=intersection(q.lens(z.groove-.58),bar(7.7*k,-20,20)),bottom=d-1.6;
    function tile(side) {
      const half=l=>side>0?bar(l,.1,20):bar(l,-20,-.1),spot=l=>[s/2+(l+1.2*side)/Math.SQRT2,s/2+(1.2*side-l)/Math.SQRT2],l=7.7*k+.1-.6;
      return stack([{region:union(intersection(q.lens(z.groove-.4),half(7.5*k)),disc(...spot(l),.6,12),disc(...spot(-l),.6,12)),z0:bottom+.2,z1:d+.5},{region:intersection(q.lens(near),half(10.5*k)),z0:d,z1:d+4.5,c1:.6}]);
    }
    const edge=distance(q.outer),slope=f=>(x,y)=>Math.min(d-1,z.lean+1.05*f(x,y));
    const rim=difference(q.outer,q.tracks),core=difference(q.inner,q.ease);
    add("Tray",PuzzleLab.dark,stack([
      {region:q.outer,z0:(x,y)=>Math.max(0,.6-edge(x,y)),z1:z.floor},{region:q.outline(-.6),z0:0,z1:z.floor},
      {region:rim,z0:z.floor-.5,z1:pit},
      {region:difference(rim,...pocket),z0:z.floor-.5,z1:(x,y)=>d-Math.max(0,.9-edge(x,y))},{region:difference(q.outline(-.9),q.tracks,...pocket),z0:z.floor-.5,z1:d},
      {region:difference(q.rimLip,...pocket),z0:slope(distance(rim)),z1:d},
      {region:difference(core,well),z0:z.floor-.5,z1:d},{region:intersection(core,well),z0:z.floor-.5,z1:bottom},
      {region:difference(q.islandLip,well),z0:slope(distance(core)),z1:d},{region:intersection(q.islandLip,well),z0:slope(distance(core)),z1:bottom},
      {region:union(q.rootA,q.rootB),z0:z.floor-.5,z1:z.under-.05},
      ...[...q.bosses.A,...q.bosses.B].flatMap(pin)]));
    add("Bell home",K[0],stack([...plate(q.homeA,q.bosses.A),...doorway("bell",0)]));
    add("Mushroom home",K[3],stack([...plate(q.homeB,q.bosses.B),...doorway("mushroom",1)]));
    add("Bell tile",K[0],tile(1),true); add("Mushroom tile",K[3],tile(-1),true);
    return {parts:list,regions:q};
  }
  function pegs(p,cells,where) {
    const z=sizes(p),K=PuzzleLab.colors,count={},names={b:["Bell","bell",K[0]],m:["Mushroom","mushroom",K[3]],p:["Pin","pin",K[5]]},made={};
    return cells.map((k,i)=>{
      const [name,kind,color]=names[k],mesh=made[k]||=turned(outline(kind,z)),h=outline(kind,z).at(-1)[1],[x,y]=where(i);
      count[k]=(count[k]||0)+1;
      return {...PuzzleGeometry.part(name+" "+count[k],mesh,color,[x,y,z.floor+h/2]),shape:kind};
    });
  }
  globalThis.FreewheelMesh={N,C,loops,sizes,regions,board,pegs,outline,turned};
})();
