(globalThis.SnakeCode??=[]).push(function() {
// Shape Snake: can a hand really fold it? Joint-move planner and poses.
// Units are cube sides. A move picks joint j (between cubes j and j+1), pulls
// the two sides straight apart by s, swivels one whole side by k quarter turns
// about the cord line, and lets it close. Cubes are true cubes; face contact
// and sliding are allowed, entering another cube by more than TOL is not.
(() => {
  "use strict";
  const TOL=1e-3, H=Math.PI/2, W=96, O=48;
  const add=(a,b,s=1)=>[a[0]+b[0]*s,a[1]+b[1]*s,a[2]+b[2]*s];
  const sub=(a,b)=>add(a,b,-1);
  const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
  const cross=([a,b,c],[d,e,f])=>[b*f-c*e,c*d-a*f,a*e-b*d];
  const same=(a,b)=>a[0]===b[0]&&a[1]===b[1]&&a[2]===b[2];

  // Overlap depth of unit square at (ax,ay) and unit square at (bx,by) turned
  // by t about the origin (separating axes). Positive means they overlap.
  function depth(ax,ay,bx,by,t) {
    const c=Math.cos(t), s=Math.sin(t), half=(1+Math.abs(c)+Math.abs(s))/2;
    return Math.min(half-Math.abs(c*bx-s*by-ax), half-Math.abs(s*bx+c*by-ay),
      half-Math.abs(c*ax+s*ay-bx), half-Math.abs(-s*ax+c*ay-by));
  }
  // Same test for cubes whose edges are rounded by radius r: shrink both
  // squares by r, then they must stay 2r apart.
  function roundDepth(ax,ay,bx,by,t,r) {
    const h=0.5-r, c=Math.cos(t), s=Math.sin(t);
    if (!r) return depth(ax,ay,bx,by,t);
    const gap=(x,y)=>Math.hypot(Math.max(0,Math.abs(x)-h),Math.max(0,Math.abs(y)-h));
    const half=h*(1+Math.abs(c)+Math.abs(s));
    const over=Math.min(half-Math.abs(c*bx-s*by-ax), half-Math.abs(s*bx+c*by-ay),
      half-Math.abs(c*ax+s*ay-bx), half-Math.abs(-s*ax+c*ay-by));
    if (over>0) return over+2*r;
    let d=Infinity;
    for (const i of [-h,h]) for (const j of [-h,h]) {
      const x=bx+i, y=by+j, u=ax+i, v=ay+j;
      d=Math.min(d,gap(c*x-s*y-ax,s*x+c*y-ay),gap(c*u+s*v-bx,-s*u+c*v-by));
    }
    return 2*r-d;
  }
  // Depth changes at most R per radian, so bisection certifies the whole arc.
  function hits(ax,ay,bx,by,end,round=0) {
    const R=Math.max(Math.hypot(ax,ay),Math.hypot(bx,by))+0.7072;
    const stack=[[0,end]];
    while (stack.length) {
      const [a,b]=stack.pop(), m=(a+b)/2, d=roundDepth(ax,ay,bx,by,m,round), r=R*Math.abs(b-a)/2;
      if (d>TOL) return true;
      if (d+r>2*TOL) stack.push([a,m],[m,b]);
    }
    return false;
  }
  const memo=new Map();
  function swept(x,y,k,round) {      // cells entered by the square at (x,y)
    const key=((x+64)*128+y+64)*8+k+2+round;
    let out=memo.get(key);
    if (out) return out;
    out=[];
    const r=Math.hypot(x,y), n=Math.ceil(r+1.5);
    for (let i=-n;i<=n;i++) for (let j=-n;j<=n;j++)
      if (Math.abs(Math.hypot(i,j)-r)<1.4143 && hits(i,j,x,y,k*H,round)) out.push(i,j);
    memo.set(key,out);
    return out;
  }

  const grid=new Uint8Array(W*W*W);
  const spot=(x,y,z)=>((x+O)*W+y+O)*W+z+O;
  const at=(x,y,z)=>x<-O||y<-O||z<-O||x>=W-O||y>=W-O||z>=W-O?0:grid[spot(x,y,z)];

  // Cells of a turned chain after swivelling cubes j+1.. by k about joint j.
  function turned(p,j,k) {
    const a=sub(p[j+1],p[j]), q=(k+4)%4;
    return p.map((v,i)=>{
      if (i<=j+1) return v;
      const d=sub(v,p[j]), h=dot(d,a), u=add(d,a,-h), w=cross(a,u);
      const r=q===0?u:q===1?w:q===2?[-u[0],-u[1],-u[2]]:[-w[0],-w[1],-w[2]];
      return add(add(p[j],a,h),r).map(x=>x+0);
    });
  }
  // Smallest whole stretch (0..max) that makes the swivel possible, or -1.
  // A part-way stretch overlaps both neighbouring layers, so it is never
  // better than a whole one for true cubes.
  function stretch(p,j,k,max=1,round=0,from=0) {
    const n=p.length, a=sub(p[j+1],p[j]), e=a[0]?[0,1,0]:[1,0,0], f=cross(a,e);
    const q=turned(p,j,k), o=p[j];
    for (let i=0;i<=j;i++) grid[spot(...p[i])]=1;
    let ok=-1;
    outer: for (let s=0;s<=max;s++) {
      for (let i=j+1;i<n;i++) {
        // Pull path up to s. A hit there also stops every longer pull.
        if (s && at(p[i][0]+a[0]*s,p[i][1]+a[1]*s,p[i][2]+a[2]*s)) break outer;
      }
      if (s<from) continue;
      let clear=true;
      for (let i=j+1;i<n&&clear;i++) {
        for (let t=0;t<=s;t++) if (at(q[i][0]+a[0]*t,q[i][1]+a[1]*t,q[i][2]+a[2]*t)) { clear=false; break; }
        if (!clear) break;
        const d=sub(p[i],o), h=dot(d,a)+s, cells=swept(dot(d,e),dot(d,f),k,round);
        for (let c=0;c<cells.length;c+=2) {
          const x=cells[c], y=cells[c+1];
          if (at(o[0]+a[0]*h+e[0]*x+f[0]*y,o[1]+a[1]*h+e[1]*x+f[1]*y,o[2]+a[2]*h+e[2]*x+f[2]*y)) { clear=false; break; }
        }
      }
      if (clear) { ok=s; break; }
    }
    for (let i=0;i<=j;i++) grid[spot(...p[i])]=0;
    return ok;
  }

  // Runs between neighbouring corners. Each run has one fold angle (0..3).
  function runs(turns) {
    const c=[...turns].map((t,i)=>t==="C"?i:-1).filter(i=>i>=0);
    return c.slice(1).map((v,i)=>[c[i],v]);
  }
  function angles(p,rs) {
    return rs.map(([a,b])=>{
      const u=sub(p[a],p[a-1]), d=sub(p[a+1],p[a]), w=sub(p[b+1],p[b]);
      if (same(w,u)) return 0;
      const c=cross(d,u);
      return same(w,c)?1:same(w,c.map(x=>-x))?3:2;
    });
  }
  function fold(turns,an) {          // cells from fold angles
    const p=[[0,0,0],[1,0,0]]; let u=[0,-1,0], d=[1,0,0], r=-1;
    for (let i=1;i<turns.length-1;i++) {
      if (turns[i]==="C") {
        const c=cross(d,u), q=r<0?0:an[r]; r++;
        const w=q===0?u:q===1?c:u.map((x,m)=>q===2?-x:-c[m]);
        u=d; d=w;
      }
      p.push(add(p[i],d).map(x=>x+0));
    }
    return p;
  }
  function check(entry) {
    const {turns}=entry;
    if (!/^E[SC]+E$/.test(turns)||turns.length>40) throw Error("Bad turns");
    for (const name of ["brick","target"]) {
      const p=entry[name];
      if (p.length!==turns.length||new Set(p.map(String)).size!==p.length) throw Error("Bad "+name);
      for (let i=1;i<p.length;i++) {
        const d=sub(p[i],p[i-1]);
        if (!p[i].every(Number.isInteger)||dot(d,d)!==1) throw Error("Broken chain in "+name);
        if (i>1 && same(d,sub(p[i-1],p[i-2]))!==(turns[i-1]==="S")) throw Error("Wrong turn in "+name);
      }
    }
  }

  // Every legal swivel out of p: [joint, k, stretch, run].
  function steps(p,rs,max=1,round=0) {
    const out=[];
    rs.forEach(([a,b],r)=>{
      for (const k of [1,-1,2,-2]) {
        let best=null;
        for (let j=a;j<b;j++) {
          const s=stretch(p,j,k,max,round);
          if (s>=0&&(!best||s<best[2])) best=[j,k,s,r];
          if (s===0) break;
        }
        if (best) out.push(best);
      }
    });
    return out.filter(m=>m[1]!==-2||!out.some(o=>o[3]===m[3]&&o[1]===2&&o[2]<=m[2]));
  }
  const touching=p=>{
    let n=0; p.forEach(v=>{grid[spot(...v)]=1;});
    for (const [x,y,z] of p) n+=at(x+1,y,z)+at(x,y+1,z)+at(x,y,z+1);
    p.forEach(v=>{grid[spot(...v)]=0;});
    return n;
  };
  const centre=p=>{ const m=p[p.length>>1]; return p.map(v=>sub(v,m)); };

  // Beam search from a packed solid to the fold angles `goal`.
  // state "locked" is a proof: every reachable fold was listed.
  function unfold(turns,cells,goal,{max=1,round=0,width=12,depth:limit=70,pull=1}={}) {
    const rs=runs(turns), start=centre(cells), a0=angles(start,rs);
    const far=a=>a.reduce((s,v,i)=>s+(v!==goal[i]),0);
    let level=[{p:start,a:a0,h:far(a0),up:null,move:null}], complete=true;
    const seen=new Set([a0.join("")]), least=level[0].h;
    if (!least) return {state:"open",moves:[],least,seen:1};
    for (let g=1;g<=limit&&level.length;g++) {
      const next=[];
      for (const node of level) for (const m of steps(node.p,rs,max,round)) {
        const a=node.a.slice(); a[m[3]]=(a[m[3]]+m[1]+4)%4;
        const key=a.join("");
        if (seen.has(key)) continue;
        seen.add(key);
        const p=turned(node.p,m[0],m[1]), h=far(a), item={p:centre(p),a,h,up:node,move:m};
        if (!h) {
          const moves=[]; for (let x=item;x.up;x=x.up) moves.unshift(x.move.slice(0,3));
          return {state:"open",moves,least,seen:seen.size};
        }
        item.score=h*4+touching(item.p)*0.5+m[2]*pull;
        next.push(item);
      }
      next.sort((x,y)=>x.score-y.score);
      if (next.length>width) complete=false;
      level=next.slice(0,width);
    }
    return {state:complete&&!level.length?"locked":"unknown",moves:null,least,seen:seen.size};
  }

  const pack=(turns,cells,goal,opts)=>{
    let r;
    for (const width of opts.width?[opts.width]:[3,12,60,300]) {
      r=unfold(turns,cells,goal,{...opts,width});
      if (r.state==="locked"||r.moves&&r.moves.length===r.least) break;
    }
    return r;
  };
  const clear=p=>new Set(p.map(String)).size===p.length;
  function random(seed) {
    return n=>{ seed=(Math.imul(seed,1664525)+1013904223)>>>0; return Math.floor(seed/4294967296*n); };
  }

  // One half turn or quarter turn per differing fold angle is a lower bound.
  // via "flat": open fully into a flat staircase that anyone can recognise.
  // via "short": stop at a half-open fold between the two solids.
  function analyse(entry,opts={}) {
    check(entry);
    const {turns}=entry, {via="flat",tries=60,...rest}=opts, rs=runs(turns);
    const b=angles(entry.brick,rs), t=angles(entry.target,rs), flat=rs.map(()=>0);
    const least=b.reduce((s,v,i)=>s+(v!==t[i]),0);
    let best=null;
    if (via==="short") {
      // Look for loose folds close to both solids, then try to reach them.
      const pick=random(1), mids=new Map();
      const cost=a=>a.reduce((x,v,i)=>x+(v!==b[i])+(v!==t[i]),0);
      const rate=(a,w)=>{ const p=fold(turns,a); return clear(p)?cost(a)+w*(touching(centre(p))-turns.length+1):1e9; };
      for (let i=0;i<tries;i++) {
        const w=[0.3,0.6,1,2][i%4], a=b.map((v,m)=>pick(2)?v:pick(4)?t[m]:0);
        let now=rate(a,w);
        for (let miss=0,m=pick(a.length);miss<a.length;m=(m+1)%a.length) {
          const old=a[m]; let good=old;
          for (const v of [0,1,2,3]) { a[m]=v; const r=rate(a,w); if (r<now) { now=r; good=v; } }
          a[m]=good; miss=good===old?miss+1:0;
        }
        if (now<1e9) mids.set(a.join(""),{a,n:cost(a)});
      }
      for (const {a,n} of [...mids.values()].sort((x,y)=>x.n-y.n)) {
        if (best&&n>=best.n) break;
        const x=unfold(turns,entry.brick,a,{...rest,width:2,depth:n});
        if (!x.moves) continue;
        const y=unfold(turns,entry.target,a,{...rest,width:2,depth:n});
        const all=y.moves?x.moves.length+y.moves.length:1e9;
        if (y.moves&&(!best||all<best.n)) best={open:x,close:y,mid:a,n:all};
      }
    }
    if (!best) best={open:pack(turns,entry.brick,flat,rest),close:pack(turns,entry.target,flat,rest),mid:flat};
    const {open,close,mid}=best, ok=!!(open.moves&&close.moves);
    return {state:ok?"open":open.state==="locked"||close.state==="locked"?"locked":"unknown",
      brick:open.state,target:close.state,via:mid.some(Boolean)?"short":"flat",mid,
      openMoves:open.moves&&open.moves.length,closeMoves:close.moves&&close.moves.length,
      least:{direct:least,open:open.least,close:close.least},
      stretch:ok?Math.max(0,...open.moves.concat(close.moves).map(m=>m[2])):null,
      moves:ok?assemble(entry,open.moves,close.moves):null};
  }

  // Rigid transforms as {R: 9 numbers by row, t: 3 numbers}.
  const I=[1,0,0,0,1,0,0,0,1];
  const mul=(A,B)=>I.map((_,i)=>{ const r=i/3|0,c=i%3; return A[3*r]*B[c]+A[3*r+1]*B[c+3]+A[3*r+2]*B[c+6]; });
  const act=(A,v)=>[0,3,6].map(i=>A[i]*v[0]+A[i+1]*v[1]+A[i+2]*v[2]);
  function spin([x,y,z],angle) {
    const c=Math.cos(angle), s=Math.sin(angle), q=1-c;
    return [c+x*x*q,x*y*q-z*s,x*z*q+y*s,y*x*q+z*s,c+y*y*q,y*z*q-x*s,z*x*q-y*s,z*y*q+x*s,c+z*z*q];
  }
  const tidy=x=>Math.round(x)+0;
  const frame=(p,i,j)=>{ const a=sub(p[i],p[i-1]), b=sub(p[j+1],p[j]), c=cross(a,b);
    return [a[0],b[0],c[0],a[1],b[1],c[1],a[2],b[2],c[2]]; };
  const flip=A=>[A[0],A[3],A[6],A[1],A[4],A[7],A[2],A[5],A[8]];

  function assemble(entry,open,close) {
    const list=[...open.map(([joint,k,s])=>({type:"swivel",phase:"open",joint,k,s})),
      ...close.slice().reverse().map(([joint,k,s])=>({type:"swivel",phase:"close",joint,k:-k,s}))];
    const n=entry.turns.length;
    for (const m of list) m.side=m.joint+1>n/2?"end":"start";
    // Turn the whole object once, at its most open, so it finishes upright.
    let at=entry.brick.map((p,i)=>({R:I,t:p}));
    for (const m of list) at=move(at,entry,m,1);
    const p=at.map(c=>c.t.map(tidy)), c=entry.turns.indexOf("C");
    const R=mul(frame(entry.target,c,c),flip(frame(p,c,c))).map(tidy);
    const t=sub(entry.target[0],act(R,p[0])).map(tidy);
    if (R.some((v,i)=>v!==I[i])||t.some(Boolean)) {
      const tr=Math.max(-1,Math.min(3,R[0]+R[4]+R[8])), angle=Math.acos((tr-1)/2);
      let axis=[R[7]-R[5],R[2]-R[6],R[3]-R[1]], d=Math.hypot(...axis);
      if (d<1e-9) {
        const q=[0,1,2].find(i=>R[4*i]+1>0.5);
        axis=angle<1e-9?[0,0,1]:[0,1,2].map(i=>R[3*i+q]+(i===q?1:0)); d=Math.hypot(...axis);
      }
      list.splice(open.length,0,{type:"turn",phase:"open",axis:axis.map(x=>x/d),angle,shift:t});
    }
    return list;
  }

  const ease=t=>t*t*(3-2*t), part=(t,a,b)=>ease(Math.max(0,Math.min(1,(t-a)/(b-a))));
  function move(now,entry,m,t) {
    if (m.type==="turn") {
      // Rotate about the middle of the chain while it drifts to its new place.
      const mid=now.reduce((s,c)=>add(s,c.t,1/now.length),[0,0,0]);
      const end=add(act(spin(m.axis,m.angle),mid),m.shift), u=ease(t);
      const R=spin(m.axis,m.angle*u), to=add(mid,sub(end,mid),u);
      return now.map(c=>({R:mul(R,c.R),t:add(act(R,sub(c.t,mid)),to)}));
    }
    const j=m.joint, a=sub(entry.brick[j+1],entry.brick[j]), axis=act(now[j].R,a), o=now[j].t;
    const s=m.s, out=s?part(t,0,0.25)-part(t,0.75,1):0, u=s?part(t,0.25,0.75):ease(t);
    const sign=m.side==="end"?1:-1, R=spin(axis,sign*m.k*H*u), lift=sign*s*out;
    return now.map((c,i)=>m.side==="end"?i>j:i<=j).map((go,i)=>{
      const c=now[i];
      return go?{R:mul(R,c.R),t:add(add(act(R,sub(c.t,o)),o),axis,lift)}:c;
    });
  }
  const snap=list=>list.map(c=>({R:c.R.map(tidy),t:c.t.map(tidy)}));
  // Cube i at move `step`, a fraction t of the way through. A cube model is
  // centred on the origin and oriented as it sits in entry.brick; its world
  // position is R*x+t. step=moves.length gives the finished solid.
  const starts=new WeakMap();
  function pose(entry,moves,step,t=0) {
    let list=starts.get(moves);
    if (!list||list.entry!==entry||list.n!==moves.length) {
      list={entry,n:moves.length,at:[entry.brick.map(p=>({R:I.slice(),t:p.slice()}))]};
      for (const m of moves) list.at.push(snap(move(list.at[list.at.length-1],entry,m,1)));
      starts.set(moves,list);
    }
    if (!Number.isInteger(step)||step<0||step>moves.length) throw Error("No such step");
    return step===moves.length||t<=0?list.at[step]:t>=1?list.at[step+1]:move(list.at[step],entry,moves[step],t);
  }

  // Re-check a list of moves from the brick; names the first illegal one.
  function verify(entry,moves,{max=1,round=0}={}) {
    check(entry);
    let p=centre(entry.brick);
    for (const [i,m] of moves.entries()) {
      if (m.type==="turn") continue;
      const need=stretch(p,m.joint,m.k,max,round);
      if (need<0||m.s<need||m.s>max||m.s!==need&&stretch(p,m.joint,m.k,m.s,round,m.s)<0) return {ok:false,step:i,need};
      p=centre(turned(p,m.joint,m.k));
    }
    const rs=runs(entry.turns), ok=String(angles(p,rs))===String(angles(entry.target,rs));
    return {ok,step:ok?-1:moves.length};
  }
  function plan(entry,opts) {
    const r=analyse(entry,opts);
    if (!r.moves) throw Error(r.state==="locked"?"Locked: no joint moves open this fold.":"No route found in the search limit.");
    return r.moves;
  }
  globalThis.SnakeMotion={TOL,plan,pose,analyse,verify,stretch,turned,runs,angles,fold,check,steps,unfold,hits,depth};
})();
});
SnakeCode.at(-1)();
