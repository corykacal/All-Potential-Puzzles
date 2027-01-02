// Heartbreak. Thick shards of a heart lie on a table. Each crack opens only
// along its own line, because tabs under both roofs point that way. So groups
// join only if every crack between them can close in one motion. Two groups
// slide together, and three often have to close at once, like a flower.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.NolastMesh) require("./nolast-mesh.js");
  const {engines,random,colors}=PuzzleLab, M=NolastMesh;
  const range=n=>Array.from({length:n},(_,i)=>i), cross=(a,b)=>a[0]*b[1]-a[1]*b[0], dot=(a,b)=>a[0]*b[0]+a[1]*b[1];
  const sub=(a,b)=>[a[0]-b[0],a[1]-b[1]], add=(a,b,k=1)=>[a[0]+k*b[0],a[1]+k*b[1]], unit=a=>{ const l=Math.hypot(...a); return [a[0]/l,a[1]/l]; };
  const subsets=(list,k)=>k===0?[[]]:list.flatMap((x,i)=>subsets(list.slice(i+1),k-1).map(r=>[x,...r]));

  // ---- the rule ----------------------------------------------------------
  // seams: {a,b,dir}. Piece b leaves piece a along dir. A group is a sorted
  // list of pieces. cracks() lists every seam between two groups of a set.
  function cracks(seams,groups) {
    const of=new Map(); groups.forEach((g,k)=>g.forEach(p=>of.set(p,k)));
    return seams.filter(s=>of.has(s.a) && of.has(s.b) && of.get(s.a)!==of.get(s.b)).map(s=>({i:of.get(s.a),j:of.get(s.b),dir:s.dir,s}));
  }
  const linked=(n,list)=>{ const seen=new Set([0]); for (let more=true;more;) { more=false; for (const {i,j} of list) if (seen.has(i)!==seen.has(j)) { seen.add(i); seen.add(j); more=true; } } return seen.size===n; };
  // Velocities of the groups that open every crack between them at once, each
  // along its own line. Group 0 stands still. Returns null if there are none.
  function opening(seams,groups) {
    const list=cracks(seams,groups),n=groups.length;
    if (!list.length || !linked(n,list)) return null;
    // Velocities with no sideways slip on any crack: a null space.
    const row=(c,d)=>{ const r=Array(2*n).fill(0); r[2*c.j]+=d[0]; r[2*c.j+1]+=d[1]; r[2*c.i]-=d[0]; r[2*c.i+1]-=d[1]; return r.slice(2); };
    const A=list.map(c=>row(c,[-c.dir[1],c.dir[0]])),open=list.map(c=>row(c,c.dir)),m=2*n-2,lead=[]; let r=0;
    for (let c=0;c<m && r<A.length;c++) {
      let p=r; for (let i=r;i<A.length;i++) if (Math.abs(A[i][c])>Math.abs(A[p][c])) p=i;
      if (Math.abs(A[p][c])<1e-7) continue;
      [A[r],A[p]]=[A[p],A[r]]; const k=A[r][c]; A[r]=A[r].map(x=>x/k);
      A.forEach((q,i)=>{ if (i!==r && q[c]) { const f=q[c]; A[i]=q.map((x,j)=>x-f*A[r][j]); } });
      lead.push(c); r++;
    }
    const free=range(m).filter(c=>!lead.includes(c)),basis=free.map(c=>{ const v=Array(m).fill(0); v[c]=1; lead.forEach((l,i)=>v[l]=-A[i][c]); return v; });
    if (!basis.length) return null;
    const Q=open.map(o=>basis.map(b=>o.reduce((s,x,i)=>s+x*b[i],0)));
    // The combination that opens the slowest crack fastest: a tiny linear program.
    const k=basis.length,limit=[]; for (const q of Q) limit.push([[...q.map(x=>-x),1],0]); for (let i=0;i<k;i++) for (const f of [1,-1]) limit.push([range(k+1).map(j=>j===i?f:0),1]); limit.push([range(k+1).map(j=>j===k?1:0),1]);
    const x=simplex(range(k+1).map(j=>j===k?1:0),limit.map(l=>l[0]),limit.map(l=>l[1]),true); if (!x || x[k]<1e-5) return null;
    return [[0,0],...range(n-1).map(i=>[0,1].map(j=>basis.reduce((s,b,q)=>s+b[2*i+j]*x[q],0)/x[k]))];
  }
  const tag=g=>g.map(p=>p+1).join(""), key=s=>s.map(tag).sort().join(" ");
  const order=s=>s.map(g=>[...g].sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]);
  const merge=(state,set)=>order([...state.filter(g=>!set.includes(g)),set.flat()]);

  // Every partial build that can be reached, and which of them can be finished.
  // `limit` is the most groups that may move at once. Sets that are only a few
  // separate joins in a row add nothing and are left out of the moves.
  function graph(layout,limit=layout.seeds.length,can=null) {
    const {seams}=layout,n=layout.seeds.length,memo=new Map(),start=order(range(n).map(i=>[i])),nodes=new Map();
    const joins=set=>{ const k=key(set); if (!memo.has(k)) memo.set(k,can?can(set):opening(seams,set)); return memo.get(k); };
    const list=[start]; nodes.set(key(start),{state:start,next:[]});
    for (const s of list) for (let k=2;k<=Math.min(limit,s.length);k++) for (const set of subsets(s,k)) {
      if (!joins(set)) continue;
      const t=merge(s,set),id=key(t); nodes.get(key(s)).next.push({set,to:id});
      if (!nodes.has(id)) { nodes.set(id,{state:t,next:[]}); list.push(t); }
    }
    const goal=key([range(n)]),good=new Map(),fine=id=>{ if (id===goal) return true; if (!good.has(id)) { good.set(id,false); good.set(id,nodes.get(id).next.some(e=>fine(e.to))); } return good.get(id); };
    for (const [id,v] of nodes) v.good=fine(id);
    return {nodes,start:key(start),goal,joins,built:nodes.has(goal)};
  }
  // Groups of one join cannot be split into two joins: all must move at once.
  const atOnce=(layout,set)=>set.length===2 || !subsets(set,2).some(p=>opening(layout.seams,p) && opening(layout.seams,merge(set,p)));
  // Fewest joins, and among those the fewest groups moving at once.
  function solve(layout,limit=3) {
    const g=graph(layout,limit); if (!g.built) return null;
    const best=new Map([[g.goal,{cost:0,route:[]}]]),todo=[...g.nodes.values()].sort((a,b)=>a.state.length-b.state.length);
    for (const v of todo) { const id=key(v.state); if (id===g.goal) continue;
      for (const e of v.next) { const b=best.get(e.to); if (!b) continue; const cost=b.cost+1+(e.set.length>2?.1:0); if (!best.has(id) || cost<best.get(id).cost) best.set(id,{cost,route:[e.set,...b.route]}); } }
    return best.get(g.start)?.route||null;
  }
  // A lucky dip: make any join that fits, two or three at a time. At a dead end
  // take everything apart. Gives the mean number of fresh starts.
  function measure(layout) {
    const all=graph(layout),hands=graph(layout,3),win=new Map(),ids=[...hands.nodes.values()].sort((a,b)=>a.state.length-b.state.length);
    for (const v of ids) { const id=key(v.state); if (id===hands.goal) { win.set(id,1); continue; }
      const pick=v.next; win.set(id,pick.length?pick.reduce((s,e)=>s+win.get(e.to),0)/pick.length:0); }
    const first=all.nodes.get(all.start).next.filter(e=>e.set.length===2),chance=win.get(hands.start);
    const count=[...all.nodes.values()];
    return {builds:count.length,dead:count.filter(v=>!v.good).length,pairs:first.length,right:first.filter(e=>all.nodes.get(e.to).good).length,
      chance,tries:chance?Math.round(1/chance):Infinity};
  }

  // ---- loose parts -------------------------------------------------------
  // Largest opening (mm) that every crack of a set can reach together when each
  // tab has `gap` of play per side, tapers, and the groups may also turn a little.
  function looseOpening(layout,groups,gap) {
    const list=cracks(layout.seams,groups),m=groups.length,deep=M.tab.long,nv=3*(m-1)+1,rows=[],rhs=[];
    const D=(k,p,w)=>{ const r=Array(nv).fill(0); if (k) { r[3*k-3]=w[0]; r[3*k-2]=w[1]; r[3*k-1]=(p[0]*w[1]-p[1]*w[0])/30; } return r; };
    const less=(a,b)=>a.map((x,i)=>x-b[i]),put=(r,b)=>{ rows.push(r); rhs.push(b); };
    for (const {i,j,dir:u,s} of list) {
      const side=[-u[1],u[0]],along=p=>less(D(j,p,u),D(i,p,u));
      for (const t of s.tabs) for (const reach of [0,deep]) {
        const p=add(t.at,t.dir,reach),slip=less(D(j,p,side),D(i,p,side)),go=along(t.at);
        for (const k of [1,-1]) put(slip.map((x,q)=>k*x-M.tab.draft*go[q]),gap);
      }
      for (const e of s.ends) { const n=dot([-s.seam[1],s.seam[0]],u)>0?[-s.seam[1],s.seam[0]]:[s.seam[1],-s.seam[0]]; put(less(D(i,e,n),D(j,e,n)),gap); }
      const r=along(s.mid).map(x=>-x); r[nv-1]=1; put(r,0);
    }
    const cap=Array(nv).fill(0); cap[nv-1]=1; put(cap,deep+.5);
    for (let k=0;k<nv-1;k++) for (const q of [1,-1]) { const r=Array(nv).fill(0); r[k]=q; put(r,80); }
    return simplex(cap,rows,rhs);
  }
  // max c x, A x <= b, x free, b >= 0
  function simplex(c,A,b,point=false) {
    const m=A.length,n=c.length,w=2*n+m+1,base=range(m).map(i=>2*n+i),T=A.map((r,i)=>{ const t=new Float64Array(w); r.forEach((x,j)=>{ t[j]=x; t[n+j]=-x; }); t[2*n+i]=1; t[w-1]=b[i]; return t; }),z=new Float64Array(w);
    c.forEach((x,j)=>{ z[j]=-x; z[n+j]=x; });
    for (let it=0;it<4000;it++) {
      let j=-1; if (it<500) { let v=-1e-9; for (let k=0;k<w-1;k++) if (z[k]<v) { v=z[k]; j=k; } } else for (let k=0;k<w-1;k++) if (z[k]<-1e-9) { j=k; break; }
      if (j<0) break;
      let i=-1,best=Infinity; for (let k=0;k<m;k++) if (T[k][j]>1e-9) { const q=T[k][w-1]/T[k][j]; if (q<best-1e-12) { best=q; i=k; } }
      if (i<0) return Infinity;
      base[i]=j; const p=T[i][j]; for (let k=0;k<w;k++) T[i][k]/=p;
      for (let k=0;k<m;k++) if (k!==i && T[k][j]) { const f=T[k][j]; for (let q=0;q<w;q++) T[k][q]-=f*T[i][q]; }
      const f=z[j]; for (let q=0;q<w;q++) z[q]-=f*T[i][q];
    }
    if (!point) return z[w-1];
    const x=Array(n).fill(0); base.forEach((j,i)=>{ if (j<n) x[j]+=T[i][w-1]; else if (j<2*n) x[j-n]-=T[i][w-1]; }); return x;
  }
  // Does looseness open any set of groups that no series of legal joins can close?
  function sneaks(layout,gap) {
    const g=graph(layout),seen=new Set(),out=[],memo=new Map();
    const legal=set=>{ const id=key(set); if (!memo.has(id)) { memo.set(id,false); memo.set(id,!!g.joins(set) || range(set.length-2).some(k=>subsets(set,k+2).some(p=>g.joins(p) && legal(merge(set,p))))); } return memo.get(id); };
    for (const v of g.nodes.values()) for (let k=2;k<=v.state.length;k++) for (const set of subsets(v.state,k)) {
      const id=key(set); if (seen.has(id)) continue; seen.add(id);
      const list=cracks(layout.seams,set); if (!list.length || !linked(set.length,list) || legal(set)) continue;
      const mm=looseOpening(layout,set,gap); if (mm>=M.tab.long-.1) out.push({id,mm});
    }
    return {tested:seen.size,out};
  }

  // Two groups that must not join have to be stopped firmly: whichever crack's
  // line they follow, some other crack between them points at least 25 degrees away.
  function firm(layout) {
    const g=graph(layout),seen=new Set();
    for (const v of g.nodes.values()) for (const set of subsets(v.state,2)) {
      const id=key(set); if (seen.has(id)) continue; seen.add(id); if (g.joins(set)) continue;
      const list=cracks(layout.seams,set); if (list.some(x=>!list.some(y=>Math.abs(cross(x.dir,y.dir))>=.42))) return false;
    }
    return true;
  }

  // ---- generator ---------------------------------------------------------
  const shapes=["heart","star","cat"];
  // Even cuts: random seeds, relaxed, so every cell is a chunky shard. `lines`
  // holds the crack between two cells as [nx,ny,c]: c-n.p is the depth in cell i.
  const shape_={shortest:25,square:.75,disc:6.5,slack:6.5},lost={empty:0,short:0,split:0,skew:0,thin:0};
  function cut(rand,shape,size,n) {
    const {depth,pts}=M.field(shape,size),few=pts.filter((_,i)=>i%3===0);
    let seeds=range(n).map(()=>pts[rand(pts.length)]);
    for (let t=0;t<4;t++) {
      const sum=new Float64Array(3*n);
      for (const [x,y] of few) { let b=0,d=Infinity; for (let i=0;i<n;i++) { const u=x-seeds[i][0],v=y-seeds[i][1],e=u*u+v*v; if (e<d) { d=e; b=i; } } sum[3*b]+=x; sum[3*b+1]+=y; sum[3*b+2]++; }
      for (let i=0;i<n;i++) if (!sum[3*i+2]) { lost.empty++; return null; }
      seeds=range(n).map(i=>[sum[3*i]/sum[3*i+2],sum[3*i+1]/sum[3*i+2]]);
    }
    // A nudge, so that not every heart is cut the same way.
    seeds=seeds.map(p=>p.map(x=>Math.round((x+(rand(101)-50)*.1)*100)/100));
    const lines=seeds.map((a,i)=>seeds.map((b,k)=>{ if (k===i) return null; const x=b[0]-a[0],y=b[1]-a[1],l=Math.hypot(x,y); return [x/l,y/l,((a[0]+b[0])*x+(a[1]+b[1])*y)/2/l]; })),seams=[];
    for (let a=0;a<n;a++) for (let b=a+1;b<n;b++) {
      const [ux,uy]=lines[a][b],mx=(seeds[a][0]+seeds[b][0])/2,my=(seeds[a][1]+seeds[b][1])/2; let lo=NaN,hi=NaN,count=0;
      for (let t=-size;t<=size;t++) {
        const x=mx-uy*t,y=my+ux*t; let inside=true;
        for (let k=0;k<n && inside;k++) if (k!==a && k!==b && lines[a][k][2]-lines[a][k][0]*x-lines[a][k][1]*y<0) inside=false;
        if (!inside || depth(x,y)<0) continue;
        if (!count) lo=t; hi=t; count++;
      }
      if (!count) continue;
      if (count<hi-lo+1) { lost.split++; return null; } if (hi-lo<shape_.shortest) { lost.short++; return null; }   // Too short, or cut in two by the cleft.
      const at=t=>[mx-uy*t,my+ux*t],ends=[at(lo),at(hi)];
      // A crack must meet the rim squarely, or it leaves a pointed shard.
      for (const [x,y] of ends) if (depth(x,y)<1.6) { const gx=depth(x+2,y)-depth(x-2,y),gy=depth(x,y+2)-depth(x,y-2),l=Math.hypot(gx,gy); if (l>2 && Math.abs(-uy*gx+ux*gy)/l<shape_.square) { lost.skew++; return null; } }
      seams.push({a,b,normal:[ux,uy],seam:[-uy,ux],lo,hi,base:[mx,my],ends,mid:at((lo+hi)/2)});
    }
    // No thin parts: a 14 mm coin that stays inside must come near every spot.
    for (let i=0;i<n;i++) {
      const mine=[],core=[];
      for (const [x,y] of pts) { let r=depth(x,y); for (let k=0;k<n && r>0;k++) if (k!==i) r=Math.min(r,lines[i][k][2]-lines[i][k][0]*x-lines[i][k][1]*y); if (r<=0) continue; mine.push([x,y]); if (r>=shape_.disc) core.push([x,y]); }
      if (!core.length || mine.some(([x,y])=>core.every(([u,v])=>(x-u)**2+(y-v)**2>(shape_.disc+shape_.slack)**2))) { lost.thin++; return null; }
    }
    return {seeds,seams,depth,lines};
  }
  // Merge 2 or 3 groups at a time. One point per group gives every crack
  // between two groups the same line, so the whole merge is one motion.
  function aim(rand,{seeds,seams},plan) {
    let groups=range(seeds.length).map(i=>[i]); const noise=()=>(rand(2001)-1000)*.012;
    for (const k of plan) {
      const touch=(x,y)=>seams.some(s=>x.includes(s.a)&&y.includes(s.b)||x.includes(s.b)&&y.includes(s.a));
      const opts=subsets(groups,k).filter(c=>subsets(c,2).every(([x,y])=>touch(x,y))); if (!opts.length) return false;
      let done=false;
      for (let t=0;t<14 && !done;t++) {
        const c=opts[rand(opts.length)],at=c.map(g=>add([0,0],[0,1].map(q=>g.reduce((s,i)=>s+seeds[i][q],0)/g.length+noise()))),put=[]; let ok=true;
        for (const {i,j,s} of cracks(seams.map(s=>({...s,ref:s})),c)) { const u=unit(sub(at[j],at[i])); if (dot(u,s.normal)<.7) { ok=false; break; } put.push([s.ref,u]); }
        if (ok && k===3) { const d=subsets(at,2).map(([p,q])=>unit(sub(p,q))); ok=subsets(d,2).every(([p,q])=>Math.abs(cross(p,q))>.5); }
        if (!ok) continue;
        for (const [s,u] of put) s.dir=u;
        groups=[...groups.filter(g=>!c.includes(g)),c.flat()]; done=true;
      }
      if (!done) return false;
    }
    return groups.length===1;
  }
  // Two tabs on every crack, one from each side, with solid plastic all round.
  function tabs({seeds,seams,depth,lines}) {
    const W=M.tab.wide/2+.6,reach=[0,3.2,6.4,M.tab.long+.6],n=seeds.length,list=[];
    // The thinnest wall round a tab that stands at p and points along d into a piece.
    const wall=(p,d,from,to)=>{ let w=5; for (const b of reach) for (let k=-1;k<=1;k++) { const x=p[0]+b*d[0]-k*W*d[1],y=p[1]+b*d[1]+k*W*d[0]; w=Math.min(w,depth(x,y)); for (let q=0;q<n && w>=2;q++) if (q!==to && q!==from) w=Math.min(w,lines[to][q][2]-lines[to][q][0]*x-lines[to][q][1]*y); if (w<2) return -1; } return w; };
    // Short cracks fail first.
    for (const s of [...seams].sort((x,y)=>(x.hi-x.lo)-(y.hi-y.lo))) {
      const c=Math.abs(cross(s.seam,s.dir)),need=(M.tab.wide+2.4)/c,back=s.dir.map(v=>-v),spots=(d,from,to)=>{ const o=[]; for (let t=s.lo+4.5;t<=s.hi-4.5;t++) { const at=add(s.base,s.seam,t),w=wall(at,d,from,to); if (w>=2) o.push([t,w,at]); } return o; };
      const A=spots(s.dir,s.a,s.b),B=A.length?spots(back,s.b,s.a):[],best=[null,null];
      for (const x of A) for (const y of B) { const d=Math.abs(x[0]-y[0]),o=x[0]<y[0]?0:1; if (d<need) continue; const v=Math.min(x[1],y[1])+Math.min(d-need,4)*.4; if (!best[o] || v>best[o].v) best[o]={v,x,y}; }
      s.orders=best.filter(Boolean).map(({x,y})=>[{from:s.a,to:s.b,at:x[2],dir:s.dir,seam:s.seam},{from:s.b,to:s.a,at:y[2],dir:back,seam:s.seam}]);
      if (!s.orders.length) return null;
    }
    if (!alternate({seeds,seams})) return null;
    for (const s of seams) list.push(...s.tabs);
    // Sockets of neighbouring cracks must not meet inside a piece.
    const rim=t=>[0,3,6,M.tab.long+.6].flatMap(b=>[-W,0,W].map(a=>[t.at[0]+b*t.dir[0]-a*t.dir[1],t.at[1]+b*t.dir[1]+a*t.dir[0]]));
    for (const [p,q] of subsets(list,2)) if (p.to===q.to && (crossing(p,q) || rim(p).some(a=>rim(q).some(b=>Math.hypot(a[0]-b[0],a[1]-b[1])<3)))) return null;
    return list;
  }
  // A piece can be tilted in if one line parts its own tabs from the tabs that
  // reach under it: they dip on one side while its roof lifts on the other. So
  // pick the order of the two tabs on every crack that leaves the narrowest gap
  // for such a line, over all groups that must not join. At wide corners a gap
  // stays, so tall upright tab walls have to do the rest.
  const fan=range(24).map(k=>[Math.cos(k*Math.PI/24),Math.sin(k*Math.PI/24)]);
  function parted(seams,g,h) {
    const own=[],other=[]; for (const s of seams) for (const t of s.tabs) { const a=g.includes(t.from)&&h.includes(t.to),b=h.includes(t.from)&&g.includes(t.to); if (a||b) (a?own:other).push(add(t.at,t.dir,5)); }
    let gap=-Infinity; for (const d of fan) { let a=Infinity,A=-Infinity,b=Infinity,B=-Infinity; for (const p of own) { const x=dot(p,d); if (x<a) a=x; if (x>A) A=x; } for (const p of other) { const x=dot(p,d); if (x<b) b=x; if (x>B) B=x; } gap=Math.max(gap,a-B,b-A); }
    return gap;
  }
  function alternate(layout) {
    const {seams}=layout,g=graph(layout),pairs=new Map();
    for (const v of g.nodes.values()) for (const set of subsets(v.state,2)) { const id=key(set); if (!pairs.has(id)) pairs.set(id,!g.joins(set) && cracks(seams,set).length>1?set:null); }
    const must=[...pairs.values()].filter(Boolean); let best=null;
    for (let code=0;code<2**seams.length;code++) {
      if (seams.some((s,i)=>(code>>i&1)>=s.orders.length)) continue;
      seams.forEach((s,i)=>s.tabs=s.orders[code>>i&1]); let worst=-Infinity;
      for (let i=0;i<must.length;i++) { const q=parted(seams,...must[i]); if (q>worst) worst=q; if (best && worst>=best.worst) { must.unshift(...must.splice(i,1)); break; } }
      if (!best || worst<best.worst) { best={worst,code}; if (worst<=-3) break; }
    }
    if (!best) return false;
    seams.forEach((s,i)=>s.tabs=s.orders[best.code>>i&1]); return true;
  }
  const crossing=(p,q)=>{ const a=p.at,b=add(p.at,p.dir,M.tab.long+2),c=q.at,d=add(q.at,q.dir,M.tab.long+2),s=(x,y,z)=>cross(sub(y,x),sub(z,x)); return s(a,b,c)*s(a,b,d)<0 && s(c,d,a)*s(c,d,b)<0; };
  const levels=[{want:[1,99],plans:[[3]]},{want:[6,60],plans:[[2,3],[3,2]]},{want:[20,150],plans:[[2,2,3],[2,3,2],[3,2,2],[3,3]]},{want:[300,9999],plans:[[2,2,2,3],[2,3,3],[3,2,3],[2,2,3,2],[3,3,2]]}];
  function make(p,level,seed) {
    const rand=random(seed*4+level+1),L=levels[p.pieces-3],why={cut:0,aim:0,near:0,tabs:0,route:0,sneak:0}; let best=null,cuts=0,aims=0;
    for (let t=0;t<6000;t++) {
      const c=cut(rand,shapes[p.shape],p.width,p.pieces); if (!c) { why.cut++; continue; } cuts++;
      for (let k=0;k<12;k++) {
        for (const s of c.seams) delete s.dir;
        if (!aim(rand,c,L.plans[rand(L.plans.length)])) { why.aim++; continue; }
        // Lines that are nearly but not quite parallel would be unfair.
        if (subsets(c.seams,2).some(([x,y])=>{ if (![x.a,x.b].some(q=>q===y.a||q===y.b)) return false; const d=Math.abs(cross(x.dir,y.dir)); return d>1e-6 && d<.42; })) { why.near++; continue; }
        aims++; const list=tabs(c); if (!list) { why.tabs++; continue; }
        const layout={shape:shapes[p.shape],size:p.width,seeds:c.seeds,seams:c.seams.map(({a,b,dir,seam,ends,mid,tabs})=>({a,b,dir,seam,ends,mid,tabs})),tabs:list};
        const q=measure(layout),route=solve(layout); if (!route) { why.route++; continue; }
        const threes=route.filter(s=>s.length>2).length; if (!threes) continue;
        // Stop at the first heart whose difficulty lies in the window of its level.
        const [lo,hi]=L.want,miss=q.tries<lo?lo/q.tries:q.tries>hi?q.tries/hi:1;
        if (best && miss>=best.miss) continue;
        if (!firm(layout)) { why.near++; continue; }
        if (sneaks(layout,.55).out.length) { why.sneak++; continue; }
        best={miss,layout,q,route}; if (miss===1) return {...best,cuts,aims,why};
      }
      if (best && aims>=60) break;
    }
    if (!best) throw Error("No fair cut found. Try another seed. "+JSON.stringify({cuts,aims,...why}));
    return {...best,cuts,aims,why};
  }

  // ---- the moving model --------------------------------------------------
  // Groups rest on the table, spread out from the middle of the heart. A join
  // brings the smaller groups next to the largest one and then closes every
  // crack at once. Splits are joins played backwards.
  const far=M.tab.long+3, high=24, step=3;
  function table(layout,gap) {
    const n=layout.seeds.length,R=Math.ceil((layout.size/2+20)/step),N=2*R+1,low=M.regions(layout,gap).map(r=>r.low);
    const cells=low.map(r=>{ const o=[],m=new Uint8Array(N*N); for (let j=0;j<N;j++) for (let i=0;i<N;i++) if (M.within(r,(i-R)*step,(j-R)*step)) o.push([i,j]); for (const [i,j] of o) for (let b=-2;b<=2;b++) for (let a=-2;a<=2;a++) if (i+a>=0 && j+b>=0 && i+a<N && j+b<N) m[(j+b)*N+i+a]=1; return {o,m}; });
    const clash=(g,h,by)=>{
      const a=Math.round(by[0]/step),b=Math.round(by[1]/step);
      for (const p of g) for (const q of h) { const {o}=cells[p],{m}=cells[q]; for (let k=0;k<o.length;k++) { const x=o[k][0]+a,y=o[k][1]+b; if (x>=0 && y>=0 && x<N && y<N && m[y*N+x]) return true; } }
      return false;
    };
    const weight=cells.map(c=>c.o.length),mid=g=>{ let x=0,y=0,w=0; for (const p of g) for (const [i,j] of cells[p].o) { x+=(i-R)*step; y+=(j-R)*step; w++; } return [x/w,y/w]; };
    const whole=mid(range(n)),start=range(n).map(i=>[i]),memo=new Map();
    let spread=.7; const plain=g=>{ const m=mid(g); return [(m[0]-whole[0])*spread,(m[1]-whole[1])*spread]; };
    while (spread<3 && subsets(start,2).some(([a,b])=>clash(a,b,sub(plain(a),plain(b))))) spread+=.1;
    // Where every group of a state lies. A group that would touch a larger one
    // moves further out until it is clear.
    function place(state) {
      const id=key(state); if (memo.has(id)) return memo.get(id);
      const at=new Map(),done=[],size=g=>g.reduce((s,p)=>s+weight[p],0);
      for (const g of [...state].sort((a,b)=>size(b)-size(a))) {
        let p=plain(g); const hit=()=>done.find(h=>clash(g,h,sub(p,at.get(tag(h))))||clash(h,g,sub(at.get(tag(h)),p)));
        const h=hit(); if (h) { const u=sub(mid(g),mid(h)),d=Math.hypot(...u)>1?unit(u):[0,-1]; for (let k=0;k<80 && hit();k++) p=add(p,d,step); }
        at.set(tag(g),p); done.push(g);
      }
      memo.set(id,at); return at;
    }
    return {clash,place,weight,spread};
  }
  const names=g=>g.length===1?"piece "+(g[0]+1):"pieces "+g.slice(0,-1).map(p=>p+1).join(", ")+" and "+(g[g.length-1]+1);
  function rigFor(layout,gap,route) {
    const n=layout.seeds.length,T=table(layout,gap),first=T.place(range(n).map(i=>[i])),home=range(n).map(i=>first.get(tag([i]))),{seams}=layout;
    const put=(o,g,[x,y],z=0)=>{ for (const p of g) o["Piece "+(p+1)]={dx:x-home[p][0],dy:y-home[p][1],dz:z}; return o; };
    const up=30; // Blocked tries happen here, so only the lock itself can stop them.
    const clear=(g,others,a,b)=>{ const L=Math.hypot(...sub(b,a)),k=Math.max(1,Math.ceil(L/step)); return range(k+1).every(i=>{ const at=add(a,sub(b,a),i/k); return others.every(([h,p])=>!T.clash(g,h,sub(at,p))); }); };
    const pose=state=>{ const o={},at=T.place(state); for (const g of state) put(o,g,at.get(tag(g))); return o; };
    // Way-points of one join. Each leg names only what moves.
    function legs(state,want) {
      const set=want.map(g=>state.find(h=>tag(h)===tag(g)));
      const v=opening(seams,set),size=g=>g.reduce((s,p)=>s+T.weight[p],0),a=set.reduce((b,g,i)=>size(g)>size(set[b])?i:b,0);
      const was=T.place(state),will=T.place(merge(state,set)),spot=g=>was.get(tag(g)),whole=order([set.flat()])[0];
      const at=spot(set[a]),out=[{}],now=new Map(state.map(g=>[g,spot(g)])),rest=state.filter(h=>!set.includes(h)).map(h=>[h,spot(h)]);
      // A group that must make room waits high up until the join is done.
      const shy=rest.filter(([h,p])=>Math.hypot(...sub(will.get(tag(h)),p))>.01),others=rest.filter(h=>!shy.includes(h)); shy.forEach(([h,p],k)=>{ out.push(put({},h,p,high*(k+2))); now.delete(h); });
      const goal=will.get(tag(whole)),pre=set.map((g,i)=>add(at,sub(v[i],v[a]),far));
      // On the table if nothing is in the way. Otherwise in the hand, above the rest.
      const flat=clear(whole,others,at,goal) && set.every((g,i)=>i===a || clear(g,others,pre[i],at));
      if (!flat) out.push(put({},set[a],at,high));
      set.forEach((g,i)=>{ if (i===a) return; const from=now.get(g),near=[...now].filter(([h])=>h!==g);
        if (!flat) out.push(put({},g,from,high),put({},g,pre[i],high));
        else if (clear(g,near,from,pre[i])) out.push(put({},g,pre[i]));
        else out.push(put({},g,from,high),put({},g,pre[i],high),put({},g,pre[i]));
        now.set(g,pre[i]); });
      const shut={}; set.forEach((g,i)=>{ if (i!==a) put(shut,g,at,flat?0:high); }); out.push(shut);
      shy.forEach(([h],k)=>out.push(put({},h,will.get(tag(h)),high*(k+2))));
      if (flat) out.push(put({},whole,goal)); else out.push(put({},whole,goal,high),put({},whole,goal));
      shy.forEach(([h])=>out.push(put({},h,will.get(tag(h)))));
      return out;
    }
    const back=(state,path)=>{ let now=pose(state); const full=path.map(p=>now={...now,...p}); return full.reverse().map((p,i,all)=>{ if (!i) return {}; const o={}; for (const k of Object.keys(p)) if (JSON.stringify(p[k])!==JSON.stringify(all[i-1][k])) o[k]=p[k]; return o; }); };
    const joins=state=>[2,3].flatMap(k=>subsets(state,k)).filter(set=>opening(seams,set) && atOnce(layout,set));
    function splits(state) {
      const out=[]; for (const g of state) if (g.length>1) {
        const seen=new Set(); for (let code=0;code<3**(g.length-1);code++) { const part=[[g[0]],[],[]]; let c=code; for (const p of g.slice(1)) { part[c%3].push(p); c=Math.floor(c/3); }
          const set=order(part.filter(x=>x.length)); if (set.length<2) continue; const id=set.map(tag).join("|"); if (seen.has(id)) continue; seen.add(id);
          if (set.every(x=>x.length===1 || whole(x)) && opening(seams,set) && atOnce(layout,set)) out.push({g,set,id}); } }
      return out;
    }
    // Can this group have been built at all?
    const made=new Map(),whole=g=>{ const k=tag(g); if (!made.has(k)) { const sub=graph({...layout,seeds:g.map(i=>layout.seeds[i]),seams:seams.filter(s=>g.includes(s.a)&&g.includes(s.b)).map(s=>({...s,a:g.indexOf(s.a),b:g.indexOf(s.b)}))},3); made.set(k,sub.built); } return made.get(k); };
    const turn=(d,a)=>[d[0]*Math.cos(a)-d[1]*Math.sin(a),d[0]*Math.sin(a)+d[1]*Math.cos(a)];
    function moves(state) {
      const list=joins(state).map(set=>({id:set.map(tag).join("+"),to:merge(state,set),path:legs(state,set),
        say:set.length===2?"Slide "+names(set[1])+" into "+names(set[0])+".":"Close "+set.map(names).join(" with ")+", all "+(set.length===3?"three":set.length)+" at once."}));
      for (const {g,set,id} of splits(state)) { const to=order([...state.filter(h=>h!==g),...set]); list.push({id:"open "+id,to,path:back(to,legs(to,set)),say:"Pull "+set.map(names).join(" and ")+" apart."}); }
      return list;
    }
    function blocked(state) {
      const list=[],push=(id,from,to)=>list.push({id,path:[from,to]});
      for (const set of subsets(state,2)) {
        const c=cracks(seams,set); if (!c.length) continue; const [a,b]=set,at=T.place(state).get(tag(a)),fits=opening(seams,set);
        // Dropped in from above, or pushed up from below.
        push("drop "+tag(b)+" on "+tag(a),put(put({},a,at,up),b,at,up+20),put({},b,at,up)); push("lift "+tag(b)+" under "+tag(a),put(put({},a,at,up),b,at,up-20),put({},b,at,up));
        if (fits) { for (const q of [40,-40]) { const d=turn(c[0].dir,q*Math.PI/180),s=c[0].i===0?1:-1; push("skew "+q+" "+tag(b)+" to "+tag(a),put(put({},a,at,up),b,add(at,d,s*14),up),put({},b,at,up)); } continue; }
        // No single line closes both cracks. Try each crack's own line and the middle one.
        const dirs=[]; for (const k of c) { const d=k.i===0?k.dir:k.dir.map(x=>-x); if (!dirs.some(e=>Math.abs(cross(e,d))<.02)) dirs.push(d); } dirs.push(unit(dirs.reduce((s,d)=>add(s,d),[0,0])));
        dirs.forEach((d,i)=>push("push "+tag(b)+" into "+tag(a)+" line "+(i+1),put(put({},a,at,up),b,add(at,d,16),up),put({},b,at,up)));
      }
      for (const g of state) if (g.length>1) for (const p of g) {
        const at=T.place(state).get(tag(g)),free=opening(seams,order([[p],g.filter(x=>x!==p)].filter(x=>x.length))); let out=null;
        push("raise "+(p+1),put({},g,at,up),put({},[p],at,up+16)); push("sink "+(p+1),put({},g,at,up),put({},[p],at,up-16));
        if (free) { const c=cracks(seams,[g.filter(x=>x!==p),[p]])[0]; out=c.dir.map(x=>c.i===0?x:-x); }
        for (const k of range(8)) { const d=[Math.cos(k*Math.PI/4+.1),Math.sin(k*Math.PI/4+.1)]; if (out && dot(d,out)>.85) continue; push("pull "+(p+1)+" way "+k,put({},g,at,up),put({},[p],add(at,d,14),up)); }
      }
      return list;
    }
    const start=order(range(n).map(i=>[i])),won=s=>s.length===1,end=[range(n)];
    return {start,won,pose,moves,blocked,solution:route.map(set=>set.map(tag).join("+")),show:{start:pose(start),win:pose(end)},table:T,home};
  }

  const paint=[3,0,7,4,1,2].map(i=>colors[i]), word=["three","four","five","six"];
  engines.nolast={
    title:"Heartbreak",subtitle:"Mend the broken heart",
    fields:[["pieces","Pieces",3,6],["shape","Outline (0 heart, 1 star, 2 cat)",0,2]],
    printFields:[["width","Width (mm)",88,180,4],["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:(level,size)=>({pieces:level+3,shape:0,width:[[88,100,112],[104,116,128],[116,132,148],[144,156,168]][level][size],clearance:.35}),
    build(p,level,seed) {
      const {layout,q,route}=make(p,level,seed); layout.colors=layout.seeds.map((_,i)=>paint[i]);
      const rig=rigFor(layout,p.clearance,route),parts=M.parts(layout,p.clearance,rig.home),n=layout.seeds.length;
      const steps=route.map(set=>set.map(names).join(set.length===2?" into ":" with ")+(set.length>2?" (all at once)":"")).join(". Then ");
      const r={layout,parts,rig,path:rig.solution,
        startText:"A heart in "+word[n-3]+" thick shards.",winText:"One whole heart, every crack closed.",
        setupText:"Pull the heart apart and spread the pieces on a table, flat side down.",
        metric:[q.dead,"dead ends"],secondary:[n,"pieces"],difficulty:{metric:"tries",value:q.tries,unit:"tries by luck"},
        difficultyNote:q.pairs+" pairs join perfectly, "+(q.right===1?"1 of them is":q.right+" of them are")+" a right start. "+q.dead+" of "+q.builds+" partial builds are dead ends.",
        rules:"Slide the pieces on the table. Never lift one in. The stitches show the line on which each crack opens and closes. Close every crack.",
        print:"Print every piece as it lies, flat side down. No supports. Nothing to assemble.",
        solution:steps+".",reusable:false,quality:q};
      r.walkthrough=PuzzleRig.walkthrough(parts,rig,{start:r.startText,end:r.winText});
      return r;
    },
    page:{
      note:"Any two pieces may join perfectly and still be a wrong start. More pieces mean more dead ends.",
      steps:r=>["Spread the pieces on a table, flat side down.","Slide pieces together until the crack closes. Stitches show which way each crack moves.","If a piece will not go in, two cracks want it to move two ways. Open up and try another order.","You win when the heart is whole."],
      info:r=>r.layout.seeds.length+" pieces · "+r.quality.dead+" dead ends",
      kit:()=>"A new seed is a new heart. Print all its pieces."
    }
  };
  globalThis.Nolast={shape_,lost,range,subsets,opening,cracks,graph,solve,measure,looseOpening,simplex,sneaks,cut,aim,tabs,make,levels,order,key,tag,merge,atOnce,shapes,linked,parted,alternate,firm,table,rigFor,names};
})();
