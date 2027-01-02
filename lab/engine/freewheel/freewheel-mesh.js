// Plastic for Freewheel, in millimetres. Tray, plates and pegs print as they stand.
// The island and the gate print upside down. Nothing needs support.
(() => {
  "use strict";
  const {union,difference,intersection,disc,rect,stack,distance}=PuzzleSolid;
  const N=12,C=3,tau=2*Math.PI;       // pegs per ring, steps between crossings
  const range=n=>Array.from({length:n},(_,i)=>i);

  // ---- The loops. Two equal rounded squares that cross at the middles of their sides.
  // Ring A is centred on (0,0), ring B on (s,s). Crossings: (0,s) and (s,0).
  function loops(pitch) {
    const r=pitch;                          // corner radius of the centre line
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
    let lo=r+.01,hi=3*r;
    for (let i=0;i<50;i++) { const s=(lo+hi)/2,at=whole(s); let u=0; for (let k=0;k<C;k++) u=next(at,u,pitch); if (u>quarter(s).L) lo=s; else hi=s; }
    const s=(lo+hi)/2,at=whole(s),L=quarter(s).L;
    // Places of the pegs when the ring stands t steps past a stop: equal gaps all round.
    const stops=[0,next(at,0,pitch)]; stops.push(L-stops[1],L);
    const e=s-r,arc=r*Math.PI/2,breaks=[(e+arc-stops[2])/(L-stops[2]),e/stops[1]];
    // Where peg i of ring A or B stands t steps past its stop, and the corner it is rounding, if any.
    const mirror=([x,y])=>[s-y,s-x];
    const track=(ring,i,t)=>{
      const n=i+t,k=Math.floor(n/C),j=Math.min(C-1,Math.floor(n-k*C)),u=stops[j]+(n-k*C-j)*(stops[j+1]-stops[j]),m=ring==="A"?p=>turn(p,k):p=>mirror(turn(p,k));
      return {at:m(at(u)),corner:u>e-1e-6&&u<e+arc+1e-6?m([e,e]):null,angle:(ring==="A"?-1:1)*(Math.min(Math.max(u,e),e+arc)-e)/r};
    };
    const A=i=>track("A",i,0).at,B=i=>track("B",i,0).at;
    // The smallest gap between neighbours' centres at any time, less one pitch.
    let least=Infinity; for (let t=0;t<1;t+=.02) for (let i=0;i<C;i++) { const p=track("A",i,t).at,q=track("A",i+1,t).at; least=Math.min(least,Math.hypot(p[0]-q[0],p[1]-q[1])); }
    return {s,r,A,B,track,breaks,least};
  }

  // ---- Heights from the table, and the sizes every part shares.
  function sizes(p) {
    const P=p.pitch,c=p.clearance,foot=P/2-.15,floor=2.4,plate=3,footH=2.4;
    const under=floor+footH+.4,deck=under+plate;
    return {P,c,foot,floor,plate,footH,under,deck,neck:4,fat:.3667*P,slot:4+c+.15,groove:foot+c,border:6,
      door:.3667*P+c+.35,tight:4+c+.4,top:deck+19,roof:deck+14.3};
  }
  // A turned shape from its outline [[radius,height],...], bottom to top.
  function turned(profile,n=48) {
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
    if (kind==="bell") return [...foot,[n,d+.3],[w,d+.3+w-n],[w,d+4.2],[w-1.3,d+5.1],[n+.1,d+6.8],[n-.3,d+8.9],[n-.9,d+10.1],[n-1.5,d+10.6],[n-1.1,d+11.3],[n-.9,d+12.1],[n-1.2,d+12.9],[n-2.2,d+13.5]];
    if (kind==="mushroom") return [...foot,[n,d+5.4],[w,d+5.4+w-n],[w,d+5.4+w-n+.7],[w-.4,d+9.9],[w-1.3,d+11.2],[w-2.7,d+12.4],[w-4.4,d+13.1],[w-5.9,d+13.4]];
    return [...foot,[n,d+11.6],[n-.5,d+12.6],[n-1.6,d+13.3]];
  }
  const hex=(x,y,r)=>[range(6).map(i=>[x+r*Math.cos(tau*i/6),y+r*Math.sin(tau*i/6)])];

  // A loop's centre line moved out by d (in when negative) is again a rounded square.
  function square(c,half,r,n=10) {
    return [range(4).flatMap(k=>range(n+1).map(i=>{ const a=tau/4*(k+i/n),x=[1,-1,-1,1][k],y=[1,1,-1,-1][k]; return [c+x*(half-r)+r*Math.cos(a),c+y*(half-r)+r*Math.sin(a)]; }))];
  }
  function regions(p) {
    const z=sizes(p),g=loops(p.pitch),{s,r}=g,A=d=>square(0,s+d,r+d),B=d=>square(s,s+d,r+d),half=s/2,rim=z.groove+z.border;
    const flip=([x,y])=>[s-x,s-y];
    // The notch on the outside of each crossing is filled by a round that touches both loops.
    const e=s-r,outline=d=>{ const R=r+rim+d,f=22-d; const ca=[-e,e],cb=[s-e,s+e],mid=ca.map((x,i)=>(x+cb[i])/2),far=Math.sqrt((R+f)**2-Math.hypot(ca[0]-cb[0],ca[1]-cb[1])**2/4)/Math.SQRT2,o=[mid[0]-far,mid[1]+far];
    const a0=Math.atan2(ca[1]-o[1],ca[0]-o[0]),a1=Math.atan2(cb[1]-o[1],cb[0]-o[0]),fill=[[...range(13).map(i=>{ const a=a0+(a1-a0)*i/12; return [o[0]+f*Math.cos(a),o[1]+f*Math.sin(a)]; }),[2,s-2]]];
      return union(A(rim+d),B(rim+d),fill,fill.map(l=>l.map(flip))); },outer=outline(0);
    const k=s+z.groove+2.9,pins={frame:[[-15.5,s+15.5],[-k,e],[-k,-e],[-e,-k],[e,-k]],A:[[-half,half-3],[-half,-half],[half-3,-half]]};
    pins.frame=[...pins.frame,...pins.frame.map(flip)]; pins.B=pins.A.map(flip);
    return {z,g,s,outer,pins,outline,
      bands:union(difference(A(z.groove),A(-z.groove)),difference(B(z.groove),B(-z.groove))),
      well:intersection(A(-z.groove),B(-z.groove)),
      // Plate outlines, d further in all round, for the sloped rims.
      frame:d=>difference(outline(-d),A(z.slot+d),B(z.slot+d)),
      homeA:d=>difference(A(-z.slot-d),B(z.slot+d)),homeB:d=>difference(B(-z.slot-d),A(z.slot+d)),
      inside:d=>intersection(A(-d),B(-d)),
      lens:d=>intersection(A(-z.fat-.45-d),B(-z.fat-.45-d)),root:intersection(A(-z.groove-.1),B(-z.groove-.1)),
      // The hole in the floor where the island's foot is pressed in, and that foot.
      socket:intersection(A(-z.groove-1.4),B(-z.groove-1.4)),foot:intersection(A(-z.groove-1.45),B(-z.groove-1.45))};
  }
  // ---- Parts at their places. Each entry: mesh as printed, colour, centre, upside down or not.
  const kept=new Map();
  function board(p) {
    const key=p.pitch+"/"+p.clearance; if (!kept.has(key)) kept.set(key,make(p)); return kept.get(key);
  }
  function make(p) {
    const q=regions(p),{z,s,pins}=q,K=PuzzleLab.colors,list=[];
    const add=(name,color,v,invert=false)=>{
      const b=PuzzleGeometry.bounds(v.v),center=b.lo.map((x,i)=>x+b.size[i]/2);
      // The page turns an upside down part about the x axis, so print it mirrored the same way.
      const mesh=invert?{v:v.v.map(([x,y,h])=>[x,-y,-h]),f:v.f}:v;
      list.push(PuzzleGeometry.part(name,mesh,color,center,0,invert));
    };
    const lensHole=q.socket,small=2.1,big=3.3,all=[...pins.frame.slice(0,1),...pins.frame.slice(5,6)],thin=pins.frame.filter(x=>!all.includes(x));
    const wall=difference(q.outer,q.bands,q.well);
    // A slab with a 45 degree rim of c along its top edge.
    const rimmed=(shape,holes,z0,z1,c)=>{ const full=shape(0),d=distance(full),cut=r=>holes.length?difference(r,...holes.map(([x,y,r])=>disc(x,y,r-.1,18))):r; return [{region:cut(full),z0,z1:(x,y)=>z1-Math.max(0,c-d(x,y))},{region:cut(shape(c)),z0,z1}]; };
    const edge=distance(q.outer),posts3=[...thin.map(([x,y])=>[x,y,small]),...[...all,...pins.A,...pins.B].map(([x,y])=>[x,y,big])];
    add("Tray",PuzzleLab.dark,stack([
      {region:difference(q.outer,lensHole),z0:(x,y)=>Math.max(0,.6-edge(x,y)),z1:z.floor},{region:difference(q.outline(-.6),lensHole),z0:0,z1:z.floor},{region:wall,z0:z.floor-.5,z1:z.under},
      ...posts3.flatMap(([x,y,r])=>[{region:hex(x,y,r),z0:z.under-.5,z1:z.deck-.9},{region:hex(x,y,r-.4),z0:z.under-.5,z1:z.deck-.5}])]));
    const plate=(name,color,shape,holes)=>add(name,color,stack(rimmed(shape,holes,z.under,z.deck,.7)));
    plate("Frame",K[6],q.frame,[...thin.map(x=>[...x,small]),...all.map(x=>[...x,big])]);
    plate("Bell home",K[0],q.homeA,pins.A.map(x=>[...x,big]));
    plate("Mushroom home",K[3],q.homeB,pins.B.map(x=>[...x,big]));
    // The gate stands round crossing (0,s). u runs along ring A into the island, w along ring B.
    const h=p.pitch/2,t=1.8,near=z.door,tower=near+12,leg=near+6,ux=(a,b,c,d)=>rect(Math.min(a,c),s-Math.max(b,d),Math.max(a,c),s-Math.min(b,d));
    const plug=[s/2,s/2],square5=(r,c=1)=>{ const [x,y]=[plug[0],s-plug[1]]; return [[[x-r+c,y-r],[x+r-c,y-r],[x+r,y-r+c],[x+r,y+r-c],[x+r-c,y+r],[x-r+c,y+r],[x-r,y+r-c],[x-r,y-r+c]]]; },P=intersection(ux(near,near,tower,tower),q.inside(near)),LA=ux(near,-near,leg,-leg),LB=ux(-near,near,-leg,leg);
    const wallA=(a,b)=>ux(h-t,a,h+t,b),wallB=(a,b)=>ux(a,h-t,b,h+t),posts=union(P,LA,LB);
    const roofed=union(posts,wallA(-near-1.5,near+1.5),wallB(-near-1.5,near+1.5)),d=z.deck,ya=y=>Math.abs(y-s);
    add("Island",K[1],stack([...rimmed(q.lens,[],z.under,z.deck,.7).map(l=>({...l,region:difference(l.region,square5(3.3))})),
      {region:difference(q.root,square5(3.3)),z0:z.floor+.1,z1:z.under+.5},{region:difference(q.foot,square5(3.3)),z0:.4,z1:z.floor+.5}]),true);
    add("Gate",K[2],stack([
      {region:posts,z0:d,z1:z.roof+.2},{region:roofed,z0:z.roof,z1:z.top,c1:1.2},
      // Bell doorway over ring A: wide below, narrow above.
      ...[1,-1].map(k=>({region:wallA(k*z.tight,k*(near+.3)),z0:(x,y)=>Math.min(d+5.3+near-z.tight,d+5.3+Math.max(0,near-ya(y))),z1:z.roof+.2})),
      // Mushroom doorway over ring B: narrow below, wide above.
      ...[1,-1].map(k=>({region:wallB(k*z.tight,k*(near+.3)),z0:d,z1:(x,y)=>d+4.4+Math.min(near,Math.abs(x))-z.tight})),
      {region:square5(3.25),z0:z.deck-5.4,z1:d+.5,c0:.5}
    ]),true);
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
