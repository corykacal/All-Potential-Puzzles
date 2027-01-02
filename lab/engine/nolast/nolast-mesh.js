// Printed shapes for Heartbreak, in mm. Every piece prints as it lies on the
// table, tabs down. Two floors: tabs and sockets below, a plain roof above.
// A tab is a tapered tongue that points the way its seam opens. A groove on the
// roof runs over every tab, like a stitch across the crack.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.PuzzleSolid) require("../../../docs/solid.js");
  const {union,difference,intersection,stack,within,distance}=PuzzleSolid;
  const z={tab:10.5,top:16.5,stitch:.8}, tab={wide:8.2,long:9,back:4,draft:Math.tan(4*Math.PI/180),round:2,spare:.35,gable:3.6,ridge:3.42,steep:1.2};
  const edge={top:1.1,bottom:.4}, stitch={half:7,wide:2.4}, tau=2*Math.PI;
  // Every outline moved inwards by d, as guide lines for a chamfer.
  const inset=(region,d)=>region.map(l=>{
    const n=l.map(([x,y],i)=>{ const [a,b]=l[(i+1)%l.length],L=Math.hypot(a-x,b-y)||1; return [(y-b)/L,(a-x)/L]; });
    const r=l.map(([x,y],i)=>{ const p=n[(i+l.length-1)%l.length],q=n[i],k=d/Math.max(.4,1+p[0]*q[0]+p[1]*q[1]); return [x+k*(p[0]+q[0]),y+k*(p[1]+q[1])]; }); return [...r,r[0]]; });
  // Outlines fit a box of `size` mm and are centred on their own middle.
  const raw={
    heart:()=>Array.from({length:180},(_,i)=>{ const t=tau*i/180; return [16*Math.sin(t)**3,13*Math.cos(t)-5*Math.cos(2*t)-2*Math.cos(3*t)-Math.cos(4*t)]; }),
    star:()=>Array.from({length:10},(_,i)=>{ const r=i%2?.62:1,a=Math.PI/2+tau*i/10; return [r*Math.cos(a),r*Math.sin(a)]; }),
    cat:()=>Array.from({length:180},(_,i)=>{ const a=tau*i/180,x=Math.cos(a)*1.08,y=Math.sin(a)*.94,e=Math.max(0,1-Math.abs(Math.abs(a-Math.PI/2)-.62)/.34); return a<Math.PI?[x*(1+.42*e),y*(1+.42*e)]:[x,y]; })
  };
  const memo=new Map();
  function outline(shape,size) {
    const key=shape+size; if (memo.has(key)) return memo.get(key);
    const p=raw[shape](),x=p.map(q=>q[0]),y=p.map(q=>q[1]),w=Math.max(...x)-Math.min(...x),k=size/w;
    const mx=(Math.max(...x)+Math.min(...x))/2,my=(Math.max(...y)+Math.min(...y))/2;
    const loop=[p.map(q=>[(q[0]-mx)*k,(q[1]-my)*k])],tip=shape==="star"?7:5;
    // Even spacing, then a running average: tip and cleft come out round.
    const line=loop[0],cum=[0]; line.forEach((q,i)=>{ const n=line[(i+1)%line.length]; cum.push(cum[i]+Math.hypot(n[0]-q[0],n[1]-q[1])); });
    const total=cum[cum.length-1],N=Math.round(total/2),even=Array.from({length:N},(_,i)=>{ const d=total*i/N; let k=0; while (cum[k+1]<d) k++; const t=(d-cum[k])/(cum[k+1]-cum[k]||1),q=line[k],n=line[(k+1)%line.length]; return [q[0]+t*(n[0]-q[0]),q[1]+t*(n[1]-q[1])]; });
    const s=tip/2/2,R=Math.ceil(3*s),g=Array.from({length:2*R+1},(_,i)=>Math.exp(-((i-R)**2)/(2*s*s))),W=g.reduce((a,b)=>a+b,0);
    const r=[even.map((_,i)=>g.reduce((o,x,j)=>{ const q=even[(i+j-R+N)%N]; return [o[0]+x*q[0]/W,o[1]+x*q[1]/W]; },[0,0]))];
    memo.set(key,r); return r;
  }
  // Depth inside the outline in mm, negative outside, from a 2 mm grid.
  const fields=new Map();
  function field(shape,size) {
    const key=shape+size; if (fields.has(key)) return fields.get(key);
    const all=outline(shape,size),d=distance(all),R=Math.ceil(size/4)+6,N=2*R+1,g=new Float32Array(N*N),pts=[];
    for (let j=0;j<N;j++) for (let i=0;i<N;i++) { const x=2*(i-R),y=2*(j-R),q=d(x,y),into=within(all,x,y); g[j*N+i]=into?q:-q; if (into && i%2===0 && j%2===0) pts.push([x,y]); }
    const depth=(x,y)=>{ const u=x/2+R,v=y/2+R,i=Math.floor(u),j=Math.floor(v); if (i<0||j<0||i>=N-1||j>=N-1) return -99; const a=u-i,b=v-j,k=j*N+i; return (1-b)*((1-a)*g[k]+a*g[k+1])+b*((1-a)*g[k+N]+a*g[k+N+1]); };
    const f={all,depth,pts}; fields.set(key,f); return f;
  }
  // The cell of seed i: every point nearer to it than to any other seed.
  function cell(seeds,i,shrink=0,far=150) {
    let p=[[-far,-far],[far,-far],[far,far],[-far,far]]; const [ax,ay]=seeds[i];
    seeds.forEach(([bx,by],j)=>{ if (j===i) return;
      const nx=bx-ax,ny=by-ay,c=(bx*bx+by*by-ax*ax-ay*ay)/2-shrink*Math.hypot(nx,ny),f=q=>q[0]*nx+q[1]*ny-c,out=[];
      p.forEach((a,k)=>{ const b=p[(k+1)%p.length],s=f(a),t=f(b); if (s<=0) out.push(a); if (s*t<0) { const u=s/(s-t); out.push([a[0]+(b[0]-a[0])*u,a[1]+(b[1]-a[1])*u]); } });
      p=out; });
    return [p];
  }
  // A convex outline with round corners of radius r, grown by `grow`.
  function rounded(p,r,grow,n=5) {
    const k=p.length,turn=p.reduce((s,a,i)=>{ const b=p[(i+1)%k]; return s+a[0]*b[1]-a[1]*b[0]; },0)>0?1:-1,loop=[];
    const line=p.map((a,i)=>{ const b=p[(i+1)%k],l=Math.hypot(b[0]-a[0],b[1]-a[1]),m=[turn*(b[1]-a[1])/l,-turn*(b[0]-a[0])/l]; return [m,m[0]*a[0]+m[1]*a[1]-r]; });
    line.forEach(([m,c],i)=>{ const [q,d]=line[(i+1)%k],w=m[0]*q[1]-m[1]*q[0],x=(c*q[1]-d*m[1])/w,y=(m[0]*d-q[0]*c)/w,a=Math.atan2(m[1],m[0]),b=Math.atan2(w,m[0]*q[0]+m[1]*q[1]);
      for (let j=0;j<=n;j++) loop.push([x+(r+grow)*Math.cos(a+b*j/(n||1)),y+(r+grow)*Math.sin(a+b*j/(n||1))]); });
    return [loop];
  }
  // A tongue rooted on the crack at `at`, running along `dir`. `seam` is the unit
  // vector of the crack, so the tip stays parallel to it.
  function tongue({at,dir,seam},grow=0,more=0,ridge=false) {
    const c=Math.abs(seam[0]*dir[1]-seam[1]*dir[0]),half=b=>(tab.wide/2-tab.draft*b)/c,L=tab.long+more;
    const q=(a,b)=>[at[0]+a*seam[0]+b*dir[0],at[1]+a*seam[1]+b*dir[1]];
    const p=[q(-half(-tab.back),-tab.back),q(half(-tab.back),-tab.back),q(half(L),L),q(-half(L),L)];
    return ridge?[p,tab.round]:rounded(p,tab.round,grow);
  }
  // Lines where a gable over a tongue bends: the foot of its flat top, and the
  // four hips that run from the round corners up to it.
  function hips(t,grow,more,deep) {
    const [p,r]=tongue(t,grow,more,true),inner=rounded(p,deep-grow,grow-deep,0)[0],foot=rounded(p,r,-r,0)[0];
    return [[...inner,inner[0]],...inner.map((q,i)=>[foot[i],q])];
  }
  function groove({at,dir}) {
    const a=Math.atan2(dir[1],dir[0]),loop=[]; for (const s of [1,-1]) for (let k=-6;k<=6;k++) { const t=a+(s<0?Math.PI:0)+k*Math.PI/12; loop.push([at[0]+s*stitch.half*dir[0]+stitch.wide/2*Math.cos(t),at[1]+s*stitch.half*dir[1]+stitch.wide/2*Math.sin(t)]); }
    return [loop];
  }
  // Plane regions of every piece: low has tabs and sockets, high is the roof.
  function regions(layout,gap) {
    const all=outline(layout.shape,layout.size);
    return layout.seeds.map((_,i)=>{
      const high=intersection(all,cell(layout.seeds,i,gap/2));
      const mine=layout.tabs.filter(t=>t.from===i),theirs=layout.tabs.filter(t=>t.to===i);
      const holes=theirs.map(t=>tongue(t,gap,tab.spare)),tongues=mine.map(t=>tongue(t));
      const body=difference(high,...holes),low=difference(union(high,...tongues),...holes);
      const marks=layout.tabs.filter(t=>t.from===i||t.to===i).map(groove);
      const ridges=[...theirs.flatMap(t=>hips(t,gap,tab.spare,tab.gable)),...mine.flatMap(t=>hips(t,0,0,tab.ridge))];
      return {high,body,low,marks,holes,tongues,ridges,out:difference(tongues.flat(),...holes)};
    });
  }
  function piece(r,gap) {
    const d=distance(r.high),b=distance(r.low),h=distance(r.holes.flat()),t=distance(r.tongues.flat());
    // One chamfer for roof and grooves, so a groove never stands above the roof.
    const top=(x,y)=>{ const e=d(x,y); return e>edge.top-.02?z.top:z.top-edge.top+e; },floor=(x,y)=>Math.min(z.top-z.stitch,top(x,y));
    const foot=(x,y)=>{ const e=b(x,y); return e>edge.bottom-.02?0:edge.bottom-e; };
    // Tabs and sockets have gables 40 degrees from upright, so nothing needs a bridge.
    const slope=(e,high,g)=>e>g-.02?high:high-tab.steep*(g-e),under=(x,y)=>slope(h(x,y),z.tab,tab.gable),crown=(x,y)=>slope(t(x,y),z.tab-gap,tab.ridge);
    return stack([
      {region:r.body,z0:foot,z1:floor},
      {region:r.high,z0:under,z1:floor},
      {region:difference(r.high,...r.marks),z0:z.tab,z1:top},
      {region:r.out,z0:foot,z1:crown}
    ],{creases:[...inset(r.high,edge.top),...inset(r.high,edge.top-z.stitch),...inset(r.low,edge.bottom),...r.ridges]});
  }
  function parts(layout,gap,places) {
    return regions(layout,gap).map((r,i)=>{
      const mesh=piece(r,gap),b=PuzzleGeometry.bounds(mesh.v),[dx,dy]=places?places[i]:[0,0];
      return PuzzleGeometry.part("Piece "+(i+1),mesh,layout.colors[i],[b.lo[0]+b.size[0]/2+dx,b.lo[1]+b.size[1]/2+dy,b.size[2]/2]);
    });
  }
  globalThis.NolastMesh={z,tab,stitch,outline,field,cell,tongue,regions,piece,parts,within,rounded};
})();
