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

  // ---- generator ---------------------------------------------------------
  const shapes=["heart","star","cat"];
  // Even cuts: random seeds, relaxed, so every cell is a chunky shard.
  function cut(rand,shape,size,n) {
    const {depth,pts}=M.field(shape,size);
    let seeds=range(n).map(()=>pts[rand(pts.length)]); const near=(p,list)=>{ let b=0,d=Infinity; list.forEach((q,i)=>{ const e=(p[0]-q[0])**2+(p[1]-q[1])**2; if (e<d) { d=e; b=i; } }); return b; };
    for (let t=0;t<5;t++) { const sum=range(n).map(()=>[0,0,0]); for (const p of pts) { const k=near(p,seeds); sum[k][0]+=p[0]; sum[k][1]+=p[1]; sum[k][2]++; } if (sum.some(s=>!s[2])) return null; seeds=sum.map(s=>[s[0]/s[2],s[1]/s[2]]); }
    // A nudge, so that not every heart is cut the same way.
    seeds=seeds.map(p=>p.map(x=>Math.round((x+(rand(101)-50)*.06)*100)/100));
    const seams=[];
    for (const [a,b] of subsets(range(n),2)) {
      const u=unit(sub(seeds[b],seeds[a])),s=[-u[1],u[0]],m=add(seeds[a],sub(seeds[b],seeds[a]),.5),on=[];
      for (let t=-size;t<=size;t+=.5) { const p=add(m,s,t); if (depth(...p)<0) continue; const e=(p[0]-seeds[a][0])**2+(p[1]-seeds[a][1])**2; if (seeds.every(q=>(q[0]-p[0])**2+(q[1]-p[1])**2>=e-1e-6)) on.push(t); }
      if (!on.length) continue;
      const lo=on[0],hi=on[on.length-1]; if (on.length<(hi-lo)/.5) return null;
      if (hi-lo<25) return null;
      seams.push({a,b,normal:u,seam:s,lo,hi,base:m,ends:[add(m,s,lo),add(m,s,hi)],mid:add(m,s,(lo+hi)/2)});
    }
    return {seeds,seams,depth};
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
  function tabs({seeds,seams,depth}) {
    const list=[],far=(t,i)=>{ const e=[]; for (const b of [-1,3,6,M.tab.long+.6]) for (const a of [-M.tab.wide/2-.6,0,M.tab.wide/2+.6]) { const p=add(add(t.at,t.dir,b),[-t.dir[1],t.dir[0]],a); if (b<0) continue; e.push(p); } return e; };
    const room=(p,i)=>{ let r=Infinity; seeds.forEach((q,k)=>{ if (k===i) return; const d=unit(sub(q,seeds[i])); r=Math.min(r,dot(sub(add(seeds[i],sub(q,seeds[i]),.5),p),d)); }); return r; };
    // Short cracks fail first.
    for (const s of [...seams].sort((x,y)=>(x.hi-x.lo)-(y.hi-y.lo))) {
      const c=Math.abs(cross(s.seam,s.dir)),fit=(from,to,dir)=>{ const o=[]; for (let t=s.lo+5;t<=s.hi-5;t+=1) { const q={from,to,at:add(s.base,s.seam,t),dir,seam:s.seam,t}; let wall=Infinity;
        for (const p of far(q,to)) { const e=depth(...p); if (e<2) { wall=-1; break; } wall=Math.min(wall,e); let w=Infinity; seeds.forEach((z,k)=>{ if (k===to||k===from) return; const d=unit(sub(z,seeds[to])); w=Math.min(w,dot(sub(add(seeds[to],sub(z,seeds[to]),.5),p),d)); }); wall=Math.min(wall,w); }
        if (wall>=2) o.push({...q,wall}); } return o; };
      let best=null; const need=(M.tab.wide+2.4)/c;
      for (const x of fit(s.a,s.b,s.dir)) for (const y of fit(s.b,s.a,s.dir.map(v=>-v))) { const d=Math.abs(x.t-y.t); if (d<need) continue; const v=Math.min(x.wall,y.wall,5)+Math.min(d-need,4)*.4; if (!best || v>best.v) best={v,x,y}; }
      if (!best) return null;
      s.tabs=[best.x,best.y].map(({from,to,at,dir,seam})=>({from,to,at,dir,seam})); list.push(...s.tabs);
    }
    // Sockets of neighbouring cracks must not meet inside a piece.
    for (const [p,q] of subsets(list,2)) { if (p.to!==q.to) continue; const P=far(p),Q=far(q); if (P.some(a=>Q.some(b=>Math.hypot(a[0]-b[0],a[1]-b[1])<3))) return null; if (crossing(p,q)) return null; }
    return list;
  }
  const crossing=(p,q)=>{ const a=p.at,b=add(p.at,p.dir,M.tab.long+2),c=q.at,d=add(q.at,q.dir,M.tab.long+2),s=(x,y,z)=>cross(sub(y,x),sub(z,x)); return s(a,b,c)*s(a,b,d)<0 && s(c,d,a)*s(c,d,b)<0; };
  const levels=[{n:3,size:92,plans:[[3]]},{n:4,size:108,plans:[[2,3],[3,2]]},{n:5,size:124,plans:[[2,2,3],[2,3,2],[3,2,2],[3,3]]},{n:6,size:140,plans:[[2,2,2,3],[2,3,3],[3,2,3],[2,2,3,2],[3,3,2]]}];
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
        const worth=p.pieces===3?1:Math.min(q.tries,300)+10*(q.right<=2)+.5*q.dead;
        if (!best || worth>best.worth) { if (sneaks(layout,.55).out.length) { why.sneak++; continue; } best={worth,layout,q,route}; }
        if (p.pieces===3) return {...best,cuts,aims,why};
      }
      if (best && aims>=[0,40,60,150][p.pieces-3]) break;
    }
    if (!best) throw Error("No fair cut found. Try another seed. "+JSON.stringify({cuts,aims,...why}));
    return {...best,cuts,aims,why};
  }

  // ---- the moving model --------------------------------------------------
  // Groups rest on the table, spread out from the middle of the heart. A join
  // brings the smaller groups next to the largest one and then closes every
  // crack at once. Splits are joins played backwards.
  const far=M.tab.long+3, high=24, step=2;
  function table(layout,gap) {
    const n=layout.seeds.length,R=Math.ceil((layout.size/2+20)/step),N=2*R+1,low=M.regions(layout,gap).map(r=>r.low);
    const cells=low.map(r=>{ const o=[],m=new Uint8Array(N*N); for (let j=0;j<N;j++) for (let i=0;i<N;i++) if (M.within(r,(i-R)*step,(j-R)*step)) o.push([i,j]); for (const [i,j] of o) for (let b=-2;b<=2;b++) for (let a=-2;a<=2;a++) if (a*a+b*b<5 && i+a>=0 && j+b>=0 && i+a<N && j+b<N) m[(j+b)*N+i+a]=1; return {o,m}; });
    const clash=(g,h,by)=>{ const a=Math.round(by[0]/step),b=Math.round(by[1]/step); return g.some(p=>h.some(q=>cells[p].o.some(([i,j])=>{ const x=i+a,y=j+b; return x>=0&&y>=0&&x<N&&y<N&&cells[q].m[y*N+x]; }))); };
    const weight=cells.map(c=>c.o.length),mid=g=>{ let x=0,y=0,w=0; for (const p of g) for (const [i,j] of cells[p].o) { x+=(i-R)*step; y+=(j-R)*step; w++; } return [x/w,y/w]; };
    const whole=mid(range(n)),g=graph(layout),states=[...g.nodes.values()].map(v=>v.state);
    let spread=.5; const rest=c=>{ const m=mid(c); return [(m[0]-whole[0])*spread,(m[1]-whole[1])*spread]; };
    const pairs=new Map(); for (const s of states) for (const [a,b] of subsets(s,2)) pairs.set(tag(a)+"/"+tag(b),[a,b]);
    for (;spread<2.4;spread+=.1) if ([...pairs.values()].every(([a,b])=>!clash(a,b,sub(rest(a),rest(b))))) break;
    return {clash,rest,weight,spread,graph:g,ok:spread<2.4};
  }
  const names=g=>g.length===1?"piece "+(g[0]+1):"pieces "+g.slice(0,-1).map(p=>p+1).join(", ")+" and "+(g[g.length-1]+1);
  function rigFor(layout,gap,route) {
    const n=layout.seeds.length,T=table(layout,gap),home=range(n).map(i=>T.rest([i])),{seams}=layout;
    const put=(o,g,[x,y],z=0)=>{ for (const p of g) o["Piece "+(p+1)]={dx:x-home[p][0],dy:y-home[p][1],dz:z}; return o; };
    const up=30; // Blocked tries happen here, so only the lock itself can stop them.
    const clear=(g,others,a,b)=>{ const L=Math.hypot(...sub(b,a)),k=Math.max(1,Math.ceil(L/step)); return range(k+1).every(i=>{ const at=add(a,sub(b,a),i/k); return others.every(([h,p])=>!T.clash(g,h,sub(at,p))); }); };
    const pose=state=>{ const o={}; for (const g of state) put(o,g,T.rest(g)); return o; };
    // Way-points of one join. Each leg names only what moves.
    function legs(state,want) {
      const set=want.map(g=>state.find(h=>tag(h)===tag(g)));
      const v=opening(seams,set),size=g=>g.reduce((s,p)=>s+T.weight[p],0),a=set.reduce((b,g,i)=>size(g)>size(set[b])?i:b,0);
      const at=T.rest(set[a]),out=[{}],now=new Map(state.map(g=>[g,T.rest(g)])),whole=order([set.flat()])[0];
      const others=state.filter(h=>!set.includes(h)).map(h=>[h,now.get(h)]),goal=T.rest(whole),pre=set.map((g,i)=>add(at,sub(v[i],v[a]),far));
      // On the table if nothing is in the way. Otherwise in the hand, above the rest.
      const flat=clear(whole,others,at,goal) && set.every((g,i)=>i===a || clear(g,others,pre[i],at));
      if (!flat) out.push(put({},set[a],at,high));
      set.forEach((g,i)=>{ if (i===a) return; const from=now.get(g),near=[...now].filter(([h])=>h!==g);
        if (!flat) out.push(put({},g,from,high),put({},g,pre[i],high));
        else if (clear(g,near,from,pre[i])) out.push(put({},g,pre[i]));
        else out.push(put({},g,from,high),put({},g,pre[i],high),put({},g,pre[i]));
        now.set(g,pre[i]); });
      const shut={}; set.forEach((g,i)=>{ if (i!==a) put(shut,g,at,flat?0:high); }); out.push(shut);
      if (flat) out.push(put({},whole,goal)); else out.push(put({},whole,goal,high),put({},whole,goal));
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
        const c=cracks(seams,set); if (!c.length) continue; const [a,b]=set,at=T.rest(a),fits=opening(seams,set);
        // Dropped in from above, or pushed up from below.
        push("drop "+tag(b)+" on "+tag(a),put(put({},a,at,up),b,at,up+20),put({},b,at,up)); push("lift "+tag(b)+" under "+tag(a),put(put({},a,at,up),b,at,up-20),put({},b,at,up));
        if (fits) { for (const q of [40,-40]) { const d=turn(c[0].dir,q*Math.PI/180),s=c[0].i===0?1:-1; push("skew "+q+" "+tag(b)+" to "+tag(a),put(put({},a,at,up),b,add(at,d,s*14),up),put({},b,at,up)); } continue; }
        // No single line closes both cracks. Try each crack's own line and the middle one.
        const dirs=[]; for (const k of c) { const d=k.i===0?k.dir:k.dir.map(x=>-x); if (!dirs.some(e=>Math.abs(cross(e,d))<.02)) dirs.push(d); } dirs.push(unit(dirs.reduce((s,d)=>add(s,d),[0,0])));
        dirs.forEach((d,i)=>push("push "+tag(b)+" into "+tag(a)+" line "+(i+1),put(put({},a,at,up),b,add(at,d,16),up),put({},b,at,up)));
      }
      for (const g of state) if (g.length>1) for (const p of g) {
        const at=T.rest(g),free=opening(seams,order([[p],g.filter(x=>x!==p)].filter(x=>x.length))); let out=null;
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
  globalThis.Nolast={range,subsets,opening,cracks,graph,solve,measure,looseOpening,simplex,sneaks,cut,aim,tabs,make,levels,order,key,tag,merge,atOnce,shapes,linked,table,rigFor,names};
})();
