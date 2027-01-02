// Pockets outline library. Millimetres, for a 40 mm pitch. Loops are CCW.
// One outline describes a peg and, moved out by the clearance, its pocket.
// Every shape looks the same after a quarter turn AND after turning the peg
// over, so a loose peg cannot be put down the wrong way. That is why shape 5
// is a spark and not a pinwheel: a pinwheel lying on its back fits nothing.
(() => {
  "use strict";
  const NOMINAL=40, tau=2*Math.PI;
  const turn=(p,a)=>{const c=Math.cos(a),s=Math.sin(a); return p.map(([x,y])=>[c*x-s*y,s*x+c*y]);};
  const arc=(x,y,r,a,b,n)=>Array.from({length:n+1},(_,i)=>{const t=a+(b-a)*i/n; return [x+r*Math.cos(t),y+r*Math.sin(t)];});
  const poly=(n,r,a0=0)=>turn(Array.from({length:n},(_,i)=>{const q=r(i); return [q*Math.cos(tau*i/n),q*Math.sin(tau*i/n)];}),a0);
  const cross=(r,w)=>[[r,-w],[r,w],[w,w],[w,r],[-w,r],[-w,w],[-r,w],[-r,-w],[-w,-w],[-w,-r],[w,-r],[w,-w]];
  // Four round leaves centred at D on the diagonals, joined by fillets of radius q.
  function leaves(D,r,q) {
    const d=D/Math.SQRT2, x=d+Math.sqrt((r+q)**2-d*d), t=Math.atan2(-d,x-d); // fillet centre [x,0]
    const one=[...arc(x,0,q,Math.PI+Math.atan2(d,x-d)*-1,Math.PI-Math.atan2(d,x-d)*-1,10).reverse().slice(0,-1),
      ...arc(d,d,r,t,Math.PI/2-t,48).slice(0,-1)];
    return [0,1,2,3].flatMap(i=>turn(one,i*Math.PI/2));
  }
  // Round each corner with an arc of radius r (outer corners) or q (inner ones).
  function soften(loop,r,q=r) {
    const out=[];
    loop.forEach((b,i)=>{
      const a=loop[(i+loop.length-1)%loop.length], c=loop[(i+1)%loop.length];
      const u=[a[0]-b[0],a[1]-b[1]], v=[c[0]-b[0],c[1]-b[1]], U=Math.hypot(...u), V=Math.hypot(...v);
      const bend=(v[0]*u[1]-v[1]*u[0])/(U*V), cos=(u[0]*v[0]+u[1]*v[1])/(U*V);
      const half=Math.acos(Math.max(-1,Math.min(1,cos)))/2, rad=bend>0?r:q;
      if (Math.PI/2-half<.15 || !rad) { out.push(b); return; } // already smooth
      const t=rad/Math.tan(half);
      const p=[b[0]+u[0]/U*t,b[1]+u[1]/U*t], e=[b[0]+v[0]/V*t,b[1]+v[1]/V*t];
      const d=rad/Math.sin(half), m=[u[0]/U+v[0]/V,u[1]/U+v[1]/V], M=Math.hypot(...m);
      const o=[b[0]+m[0]/M*d,b[1]+m[1]/M*d];
      const a0=Math.atan2(p[1]-o[1],p[0]-o[0]);
      let sweep=Math.atan2(e[1]-o[1],e[0]-o[0])-a0;
      sweep=((sweep+Math.PI)%tau+tau)%tau-Math.PI;
      const n=Math.max(2,Math.ceil(Math.abs(sweep)/.3));
      for (let k=0;k<=n;k++) out.push([o[0]+rad*Math.cos(a0+sweep*k/n),o[1]+rad*Math.sin(a0+sweep*k/n)]);
    });
    // A wide corner arc can run past its short neighbours: keep the loop simple.
    return out.filter((p,i)=>{const n=out[(i+1)%out.length]; return Math.hypot(p[0]-n[0],p[1]-n[1])>1e-6;});
  }
  const unit=([x,y],[z,w])=>{const l=Math.hypot(z-x,w-y); return [(w-y)/l,(x-z)/l];}; // outward for CCW
  // Move each point of a loop along its corner normal, by d or by d(i).
  function offset(loop,d) {
    return loop.map((b,i)=>{
      const p=unit(loop[(i+loop.length-1)%loop.length],b), q=unit(b,loop[(i+1)%loop.length]);
      const k=(typeof d==="function"?d(i):d)/(1+p[0]*q[0]+p[1]*q[1]);
      return [b[0]+k*(p[0]+q[0]),b[1]+k*(p[1]+q[1])];
    });
  }
  // id is the digit in layout.cells. dip: middle of the nail scoop, from the centre.
  // Other sizes scale the whole outline, slits and beams included.
  const LIBRARY=[
    {id:0,name:"star",  dip:10, loop:soften(poly(16,i=>i%2?8.6:14.4,tau/16),.8,1.6)},
    {id:1,name:"disc",  dip:11.2, loop:arc(0,0,11.6,0,tau,96).slice(0,-1)},
    {id:2,name:"square",dip:12.2, loop:soften(poly(4,()=>9.8*Math.SQRT2,Math.PI/4),.8,1)},
    {id:3,name:"plus",  dip:7.6, loop:soften(cross(13.3,4.2),.8,1.6)},
    {id:4,name:"clover",dip:9.6, loop:leaves(7.6,5.6,1.5)},
    {id:5,name:"spark", dip:9.4, loop:soften(poly(8,i=>i%2?7.9:19.5,Math.PI/4),.8,3)}
  ];

  const at=id=>{const s=LIBRARY[+id]; if (!s) throw Error("Unknown shape "+id+"."); return s;};
  // Outline of a shape for a given pitch, moved out by grow.
  function outline(id,{pitch=NOMINAL,grow=0}={}) {
    const k=pitch/NOMINAL, p=at(id).loop.map(([x,y])=>[x*k,y*k]);
    return grow?offset(p,grow):p;
  }
  // ---- springs. A slit runs behind part of the rim and leaves it standing as
  // a thin beam, fixed at one end, with a bump near the free end. All bending
  // is in the plane of the print. Each quarter of a peg holds one beam, and
  // neighbours are mirrored so that the four bumps cannot twist the peg.
  // from: where the quarter starts (degrees), always at a nail nick.
  // root, bump, free: along the quarter in mm. The slit leaves through the rim
  // at free, or straight on through the next side when the beam ends in a corner.
  // t: beam thickness, chosen so that all six pegs click with about the same force.
  const SLIT=.75, NICK=2.7, SPRINGS=[
    {from:0,  root:9.6, bump:18,   corner:18.2, t:.9},
    {from:45, root:2.8, bump:13.2, free:14.5, t:.97},
    {from:45, root:2.8, bump:13.8, free:15.2, t:1.11},
    {from:45, root:2.8, bump:15.6, corner:16.2, t:1},
    {from:0,  root:3.2, bump:16,   free:17.5, t:.835},
    {from:0,  root:2.8, bump:13.5, corner:12.4, t:.9}
  ];
  const mid=(a,b,t)=>[a[0]+(b[0]-a[0])*t,a[1]+(b[1]-a[1])*t];
  // The rim from one nick to the next, by length: point and outward normal.
  function quarter(id) {
    const loop=outline(id), a=at(id).spring.from*Math.PI/180, n=loop.length, ray=t=>([x,y])=>y*Math.cos(t)-x*Math.sin(t);
    const hit=t=>{ for (let i=0;i<n;i++) {
      const p=loop[i], q=loop[(i+1)%n], u=ray(t)(p), v=ray(t)(q);
      if (u<-1e-9 && v>=-1e-9 && p[0]*Math.cos(t)+p[1]*Math.sin(t)>0) return [i,mid(p,q,u/(u-v))];
    } };
    const [i,p]=hit(a), [j,q]=hit(a+Math.PI/2), path=[p];
    for (let k=(i+1)%n;;k=(k+1)%n) { path.push(loop[k]); if (k===j) break; }
    path.push(q);
    const clean=path.filter((x,k)=>!k || Math.hypot(x[0]-path[k-1][0],x[1]-path[k-1][1])>1e-4);
    const turned=turn([clean.at(-2)],-Math.PI/2)[0], next=turn([clean[1]],Math.PI/2)[0];
    const run=[0]; for (let k=1;k<clean.length;k++) run.push(run[k-1]+Math.hypot(clean[k][0]-clean[k-1][0],clean[k][1]-clean[k-1][1]));
    const normals=clean.map((b,k)=>{
      const u=unit(clean[k-1]||turned,b), v=unit(b,clean[k+1]||next), x=u[0]+v[0], y=u[1]+v[1], l=Math.hypot(x,y); return [x/l,y/l];
    });
    return {path:clean,run,length:run.at(-1),spot(s) {
      let k=run.findIndex(r=>r>=s-1e-9); k=k<0?run.length-1:Math.max(k,1);
      const t=Math.min(1,Math.max(0,(s-run[k-1])/(run[k]-run[k-1]))), m=mid(normals[k-1],normals[k],t), l=Math.hypot(...m);
      return {p:mid(clean[k-1],clean[k],t),n:[m[0]/l,m[1]/l]};
    },stops(a,b,step) { // kinks of the rim plus an even spacing
      const s=[a,b,...run.filter(r=>r>a+.02 && r<b-.02)];
      for (let x=a+step;x<b-.02;x+=step) if (s.every(y=>Math.abs(x-y)>step*.45)) s.push(x);
      return s.sort((x,y)=>x-y);
    }};
  }
  // Cut the little loops that an inward offset makes behind a sharp corner.
  function unloop(path) {
    for (let i=0;i<path.length-2;i++) for (let j=path.length-2;j>i+1;j--) {
      const [a,b,c,d]=[path[i],path[i+1],path[j],path[j+1]];
      const rx=b[0]-a[0], ry=b[1]-a[1], sx=d[0]-c[0], sy=d[1]-c[1], D=rx*sy-ry*sx;
      if (Math.abs(D)<1e-12) continue;
      const t=((c[0]-a[0])*sy-(c[1]-a[1])*sx)/D, u=((c[0]-a[0])*ry-(c[1]-a[1])*rx)/D;
      if (t>=0 && t<=1 && u>=0 && u<=1) { path=[...path.slice(0,i+1),mid(a,b,t),...path.slice(j+1)]; break; }
    }
    return path.filter((p,i)=>!i || Math.hypot(p[0]-path[i-1][0],p[1]-path[i-1][1])>.02);
  }
  const hump=x=>Math.abs(x)>=1?0:Math.cos(x*Math.PI/2)**2;
  const shelf=new Map();
  // The peg seen from above, slits included, as one loop for a 40 mm pitch.
  // Every point: p, the rim's outward normal n, rim (1 on the outline, 0 in a
  // slit), bump and nick (0 to 1, how far it follows either of them), and way,
  // the direction from the centre to the nearest nick.
  function peg(id) {
    if (shelf.has(id)) return shelf.get(id);
    const {root,bump,corner,t}=at(id).spring, q=quarter(id), L=q.length, gap=1;
    const ends=[q.path[0],q.path.at(-1)].map(([x,y])=>{const l=Math.hypot(x,y); return [x/l,y/l];});
    const rim=s=>{const e=q.spot(s), d=Math.min(s,L-s); return {...e,rim:1,way:ends[s<L/2?0:1],bump:hump((s-bump)/1.9),nick:d<1.5?1:hump((d-1.5)/(NICK-1.5))};};
    const fine=(a,b)=>[...new Set([...q.stops(a,b,2.5),...q.stops(Math.max(a,bump-1.9),Math.min(b,bump+1.9),.48),
      ...(a<NICK?q.stops(a,NICK,.45):[]),...(b>L-NICK?q.stops(Math.max(a,L-NICK),b,.45):[])].filter(s=>s>=a && s<=b))].sort((x,y)=>x-y)
      .filter((s,i,l)=>!i || s===b || s-l[i-1]>.02);
    const inset=(a,b,d)=>unloop(q.stops(a,b,.4).map(s=>{const {p,n}=q.spot(s); return [p[0]-d*n[0],p[1]-d*n[1]];}));
    let {free}=at(id).spring, back=free+gap, inner, outer;
    if (corner) { // carry the slit straight on to the far side of the corner
      const leave=(d,cut)=>{
        const path=inset(root,corner-3,d), e=q.spot(corner-3), o=path.at(-1), u=[-e.n[1],e.n[0]];
        for (let k=1;k<q.path.length;k++) {
          const [c,f]=[q.path[k-1],q.path[k]]; if (q.run[k]<=corner) continue;
          const sx=f[0]-c[0], sy=f[1]-c[1], D=u[0]*sy-u[1]*sx, x=((c[0]-o[0])*sy-(c[1]-o[1])*sx)/D, y=((c[0]-o[0])*u[1]-(c[1]-o[1])*u[0])/D;
          if (x>0 && y>=0 && y<=1) return [cut?[...path,[o[0]+u[0]*(x-cut),o[1]+u[1]*(x-cut)]]:path,q.run[k-1]+y*(q.run[k]-q.run[k-1])+cut];
        }
        throw Error("The slit does not leave the peg.");
      };
      [inner,free]=leave(t,0); [outer,back]=leave(t+SLIT,.6); // no thin spike beside the slit
    } else { inner=inset(root,free,t); outer=inset(root,back,t+SLIT); }
    inner.reverse();
    // Round end of the slit at the root of the beam.
    const a=inner.at(-1), b=outer[0], c=mid(a,b,.5), cap=[1,2,3,4,5].map(i=>turn([[a[0]-c[0],a[1]-c[1]]],-Math.PI*i/6)[0]).map(([x,y])=>[x+c[0],y+c[1]]);
    const cut=[...inner,...cap,...outer].map(p=>({p,rim:0,bump:0,nick:0}));
    const one=[...fine(0,free).map(rim),...cut,...fine(back,L).map(rim)];
    const axis=at(id).spring.from*Math.PI/180+Math.PI/4, flip=([x,y])=>{const C=Math.cos(2*axis),D=Math.sin(2*axis); return [C*x+D*y,D*x-C*y];};
    const move=(e,f)=>e.rim?{...e,p:f(e.p),n:f(e.n),way:f(e.way)}:{...e,p:f(e.p)};
    const two=one.map(e=>move(e,flip)).reverse();
    const all=[0,1,2,3].flatMap(i=>(i%2?two:one).slice(0,-1).map(e=>move(e,v=>turn([v],i*Math.PI/2)[0])));
    // Straight runs need no points in between, except where the rim moves.
    const still=e=>!e.bump && !e.nick, loop=[];
    all.forEach((e,i)=>{
      const a=loop.at(-1)||all.at(-1), b=all[(i+1)%all.length];
      const x=b.p[0]-a.p[0], y=b.p[1]-a.p[1], off=Math.abs(x*(e.p[1]-a.p[1])-y*(e.p[0]-a.p[0]))/Math.hypot(x,y);
      if (!(off<2e-4 && a.rim===e.rim && e.rim===b.rim && still(a) && still(e) && still(b))) loop.push(e);
    });
    const beam={t,root,free,bump,length:L,line:q.stops(root,bump,.2).map(s=>{const {p,n}=q.spot(s); return [p[0]-t/2*n[0],p[1]-t/2*n[1]];}),push:q.spot(bump).n,at:q.spot(bump).p};
    const made={loop,beam}; shelf.set(id,made); return made;
  }
  // The pocket wall for a 40 mm pitch. way points from the centre to the nail
  // scoop, which faces one of the four nicks. Points are close together there.
  function pocket(id) {
    const loop=outline(id), a=at(id).spring.from*Math.PI/180, way=[Math.cos(a),Math.sin(a)];
    const close=([x,y])=>x*way[0]+y*way[1]>0 && Math.abs(y*way[0]-x*way[1])<6.5;
    const dense=loop.flatMap((p,i)=>{
      const q=loop[(i+1)%loop.length], n=close(p)||close(q)?Math.ceil(Math.hypot(q[0]-p[0],q[1]-p[1])/.3):1;
      return Array.from({length:n},(_,k)=>mid(p,q,k/n));
    });
    return {loop:dense,way,dip:at(id).dip};
  }
  LIBRARY.forEach((s,i)=>{s.spring=SPRINGS[i];});
  globalThis.PocketsShapes={NOMINAL,LIBRARY,NAMES:LIBRARY.map(s=>s.name),at,outline,offset,soften,turn,quarter,peg,pocket,SLIT,SPRINGS};
})();
