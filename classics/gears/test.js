"use strict";
// node --test classics/gears/test.js
const test=require("node:test"), assert=require("node:assert/strict");
for (const f of ["../../docs/geometry.js","../../docs/core.js","../lib/solid.js","../lib/check.js",
  "./gears.js","./gears-mesh.js","./contact.js"]) require(f);
const G=GearMaze, {mod,unit,rad,xy}=G, M=3, range=PuzzleGeometry.range, built=new Map();
const make=(level,seed)=>{ const k=level+"/"+seed;
  if (!built.has(k)) built.set(k,PuzzleLab.generate("gears",level,1,seed)); return built.get(k); };
const world=r=>r.world??=Object.fromEntries(GearMesh.world(r.layout,r.recipe.params).map(p=>[p.name,p]));
const turn=(g,s)=>({rotate:g.dir*rad(s/g.t),pivot:[g.x,g.y]});
const spot=(l,k,i,s)=>xy(l.gears[k],(l.gears[k].pockets[i]+l.gears[k].dir*s)/l.gears[k].t,M*l.gears[k].t/2);
function puckAt(l,p) { const d=l.enter,h=xy(l.gears[d.g],d.angle,M*l.gears[d.g].t/2+GearMesh.wait); return {dx:p[0]-h[0],dy:p[1]-h[1]}; }
// First solid the puck runs into with the train at s.
function bump(r,p,s,lift=0) {
  const W=world(r);
  for (const n of Object.keys(W)) if (n!=="Puck") {
    const g=r.layout.gears.find(g=>/^(Wheel|Disc)/.test(n) && n.endsWith(" "+g.t));
    if (PuzzleCheck.overlap(W[n],W.Puck,{...puckAt(r.layout,p),dz:lift},{tol:.01,poseA:g?turn(g,s):null})) return n;
  }
  return null;
}

test("same seed, same puzzle; other seeds, other routes",()=>{
  const a=PuzzleLab.generate("gears",1,1,7), b=PuzzleLab.generate("gears",1,1,7);
  assert.deepEqual(a.layout,b.layout); assert.deepEqual(a.parts,b.parts);
  // A rotated, mirrored or relabelled copy has the same rings of gaps.
  const ring=g=>{ const d=g.pockets.toSorted((x,y)=>x-y).map((u,i,p)=>mod(p[(i+1)%p.length]-u,unit*g.t)||unit*g.t);
    return [d,d.toReversed()].flatMap(q=>q.map((_,i)=>[...q.slice(i),...q.slice(0,i)].join())).sort()[0]; };
  const all=range(10).map(s=>make(1,s+1).layout.gears.map(g=>g.t+":"+ring(g)).sort().join("|"));
  assert.equal(new Set(all).size,10);
});

test("levels get harder by solver measure",()=>{
  const mid=[0,1,2,3].map(l=>{ const q=range(5).map(s=>make(l,s+1).quality);
    for (const m of q) assert(m.hops===G.levels[l][1] && m.wrongTurnings>=m.hops);
    return ["hops","randomMedian"].map(k=>q.map(m=>m[k]).sort((a,b)=>a-b)[2]); });
  for (let l=1;l<4;l++) assert(mid[l][0]>mid[l-1][0] && mid[l][1]>mid[l-1][1],JSON.stringify(mid));
});

// Second solver. No arcs, no events: every pocket at every 1/360 tooth,
// stepped one unit at a time. Counts changes of gear by 0-1 search.
function brute(l) {
  const L=unit*G.period(l.gears), base=[]; let n=0;
  for (const g of l.gears) { base.push(n); n+=g.pockets.length; }
  const owner=l.gears.flatMap((g,k)=>g.pockets.map((U,i)=>({k,U})));
  const where=(q,s)=>{ const g=l.gears[owner[q].k], a=(owner[q].U+g.dir*s)%(unit*g.t); return a<0?a+unit*g.t:a; };
  const gates=l.gears.map((g,k)=>new Map(l.links.flatMap(e=>e.a===k?[[mod(e.angle*g.t,unit*g.t),[e.b,e.angle+180]]]
    :e.b===k?[[mod((e.angle+180)*g.t,unit*g.t),[e.a,e.angle]]]:[])));
  const best=new Uint8Array(n*L).fill(255), g=l.gears[l.enter.g], face=mod(l.enter.angle*g.t,unit*g.t);
  let now=[], hops=0;
  // The puck may go in whenever one of its notches faces the doorway.
  for (const [i] of g.pockets.entries()) for (let s=0,q=base[l.enter.g]+i;s<L;s++) if (where(q,s)===face) { now.push(q*L+s); best[q*L+s]=0; }
  const meet=(q,s)=>{ const gate=gates[owner[q].k].get(where(q,s)); if (!gate) return -1;
    const [k,a]=gate, V=mod(a*l.gears[k].t,unit*l.gears[k].t);
    for (let j=base[k];j<n && owner[j].k===k;j++) if (where(j,s)===V) return j;
    return -2; };
  while (now.length) {
    const next=[];
    for (let x;(x=now.pop())!==undefined;) {
      if (best[x]<hops) continue;
      const q=Math.floor(x/L), s=x%L, k=owner[q].k, U=where(q,s);
      if (k===l.door.g && U===mod(l.door.angle*l.gears[k].t,unit*l.gears[k].t)) return hops;
      const j=meet(q,s);
      if (j===-2) continue;      // against a closed rim
      if (j>=0 && best[j*L+s]>hops+1) { best[j*L+s]=hops+1; next.push(j*L+s); }
      for (const t of [(s+1)%L,(s+L-1)%L]) if (best[q*L+t]>hops && meet(q,t)!==-2) { best[q*L+t]=hops; now.push(q*L+t); }
    }
    now=next; hops++;
  }
  return null;
}
test("a second solver agrees, on solvable and unsolvable mazes",()=>{
  let no=0;
  for (const [l,s] of [[0,1],[0,2],[1,1],[1,2],[2,1],[2,2],[3,1],[3,2]]) {
    const {layout,solution}=make(l,s);
    assert.equal(brute(layout),solution.hops);
    for (const [k,g] of layout.gears.entries()) if (k!==layout.enter.g && k<3) {
      const wrong=G.misplace(layout,k,1+s%(g.t-1)), a=G.solve(wrong)?.hops??null;
      assert.equal(brute(wrong),a); if (a===null) no++;
    }
  }
  assert(no>0);
});

test("teeth mesh through a full pitch and really drive",()=>{
  const r=make(3,1), W=world(r), {gears,links}=r.layout;
  for (const e of links) {
    const a=gears[e.a],b=gears[e.b],A=W["Wheel "+a.t],B=W["Wheel "+b.t];
    // One tooth passed on both returns the same mesh, so a pitch is the period.
    assert.equal(PuzzleCheck.sweep(A,B,range(73).map(i=>[turn(a,i*5),turn(b,i*5)]),{tol:.005}),null);
    for (const off of [-.3,.3]) for (const s of [0,90,180,270]) {
      const t=turn(b,s); t.rotate+=off/(M*b.t/2);
      assert(PuzzleCheck.overlap(A,B,t,{poseA:turn(a,s),tol:.005}),"a wheel slips");
    }
  }
  // The whole train against the tray and discs, sampled round the period.
  for (let s=0;s<unit*G.period(gears);s+=unit*G.period(gears)/24+37) {
    const pose=Object.fromEntries(gears.flatMap(g=>["Wheel ","Disc "].map(n=>[n+g.t,turn(g,s)])));
    const {Puck,...rest}=W;
    assert.deepEqual(PuzzleCheck.collisions(Object.values(rest),pose,{tol:.01}),[]);
  }
});

test("the real puck follows the solution, in one doorway and out the other",()=>{
  for (const [level,seed] of [[0,1],[1,2],[3,1]]) {
    const r=make(level,seed), l=r.layout;
    const slide=(d,s)=>{ for (let q=0;q<=45;q+=1.5)
      assert.equal(bump(r,xy(l.gears[d.g],d.angle,M*l.gears[d.g].t/2+q),s),null,"doorway "+q); };
    // It waits in the doorway while the gears turn, then slides in.
    const wait=xy(l.gears[l.enter.g],l.enter.angle,M*l.gears[l.enter.g].t/2+GearMesh.wait);
    let k=l.enter.g, {i,s}=r.solution.start;
    for (let q=0;q<=40;q++) assert.equal(bump(r,wait,s*q/40),null,"waiting");
    slide(l.enter,s);
    for (const p of r.solution.path) {
      const n=Math.max(1,Math.ceil(Math.abs(p.s-s)/90));
      for (let q=0;q<=n;q++) { const t=s+(p.s-s)*q/n; assert.equal(bump(r,spot(l,k,i,t),t),null,level+"/"+seed+" at "+t); }
      s=p.s;
      if (p.to!=="door") { k=p.to; i=p.into; }
    }
    slide(l.door,s);
  }
});

test("closed rims stop the real puck within two millimetres",()=>{
  for (const [level,seed] of [[0,1],[1,2],[2,1]]) {
    const r=make(level,seed), l=r.layout, m=G.graph(l); let n=0;
    for (const a of m.arcs.slice(0,16)) for (const [end,way] of [[a.lo,-1],[a.hi,1]]) if (Number.isFinite(end)) {
      // The model stops at the contact. The disc edge meets the puck before it.
      assert.match(bump(r,spot(l,a.g,a.i,end),end)??"",/^Disc/); n++;
      const back=end-way*1.9*unit;
      if (Math.abs(a.hi-a.lo)>4*unit) assert.equal(bump(r,spot(l,a.g,a.i,back),back),null);
    }
    assert(n>8);
  }
});

test("misaligned pockets never let the puck across",()=>{
  for (const [tA,tB] of [[12,15],[24,20],[12,24]]) {
    for (const slack of [0,1.15,-1.15]) { const f=GearContact.flood({tA,tB,slack}); assert(f.transfer && f.pass); }
    // Even a puck printed 1.5 mm too small in radius stays shut out.
    for (const late of [1,-1,2,-2]) for (const wear of [0,1.5]) {
      const f=GearContact.flood({tA,tB,late,wear}); assert(!f.transfer && !f.pass);
    }
    // No opening is wide enough to lift the flange out.
    for (const late of [0,1,-1,.5]) assert(GearContact.lift({tA,tB,late})<GearContact.size.flange-.75);
  }
  // Worst offset at one hand-over, all play taken up the same way: tooth play,
  // two axles, two keyed discs. Only the two meeting gears count, so a longer
  // train adds nothing.
  const {play,bearing,fit,boss}=GearMesh, key=t=>fit*(M*t/2)/(boss(t)-.9);
  // That leaves over 0.3 mm for printing error.
  assert(play+2*bearing+key(12)+key(15)<=.85);
});

test("nothing falls out when tipped over",()=>{
  const r=make(1,2), l=r.layout, W=world(r);
  for (const g of l.gears) {
    const pin=W["Pin "+g.t], tray=W.Tray, at=[g.x,g.y];
    assert(PuzzleCheck.overlap(tray,pin,{dz:1},{tol:.01}),"locked pin lifts");
    assert(PuzzleCheck.overlap(pin,W["Disc "+g.t],{dz:1},{tol:.01}));
    assert(PuzzleCheck.overlap(W["Disc "+g.t],W["Wheel "+g.t],{dz:1},{tol:.01}));
    for (let a=-60;a<=60;a+=20) assert(PuzzleCheck.overlap(tray,pin,{rotate:rad(a),pivot:at,dz:1},{tol:.01}),"turn "+a);
  }
  const m=G.graph(l);
  for (const a of m.arcs.slice(0,12)) for (const o of a.openings.slice(0,2)) for (const s of [o.s,o.s+1.5*unit]) {
    const [x,y]=spot(l,a.g,a.i,s);
    if (s!==o.s && bump(r,[x,y],s)) continue;
    for (const dx of [-.4,0,.4]) for (const dy of [-.4,0,.4]) assert(bump(r,[x+dx,y+dy],s,1.5),"puck lifts out");
  }
});

test("parts go together one at a time, and only one way",()=>{
  const r=make(2,1), l=r.layout, W=world(r), placed=[W.Tray], down=range(26).map(i=>({dz:25-i}));
  const drop=(p,poses)=>{ for (const q of placed) assert.equal(PuzzleCheck.sweep(q,p,poses,{tol:.01}),null,p.name+" on "+q.name); placed.push(p); };
  for (const g of l.gears) drop(W["Wheel "+g.t],down);
  for (const g of l.gears) drop(W["Disc "+g.t],down);
  for (const g of l.gears) { const at={pivot:[g.x,g.y]};
    drop(W["Pin "+g.t],[...down.map(p=>({...p,...at,rotate:Math.PI/2})),...range(10).map(i=>({...at,rotate:Math.PI/2*(1-i/9)}))]); }
  // A disc turned by any other tooth, or put on another wheel, stays up.
  for (const g of l.gears) for (const h of l.gears) for (let j=0;j<g.t;j++) if (g!==h || j) {
    const pose={rotate:2*Math.PI*j/g.t,pivot:[g.x,g.y],dx:h.x-g.x,dy:h.y-g.y};
    assert(PuzzleCheck.overlap(W["Wheel "+h.t],W["Disc "+g.t],pose,{tol:.01}) ||
      PuzzleCheck.overlap(W.Tray,W["Disc "+g.t],pose,{tol:.01}),g.t+" fits "+h.t);
  }
});

test("a wheel one or more teeth out breaks a timing line by over 5 mm",()=>{
  for (const level of [0,1,2,3]) for (const seed of [1,2,3]) {
    const l=make(level,seed).layout;
    for (const [k,g] of l.gears.entries()) { const m=GearMesh.marks(l,k);
      for (let j=1;j<g.t;j++) assert(Math.max(...m.map(a=>Math.min(...m.map(b=>{
        const d=mod(a+360*j/g.t-b,360); return rad(Math.min(d,360-d))*M*g.t/2; }))))>5); }
  }
});

// Is a point inside a closed mesh? Count facets above it.
function inside(part,[x,y,z]) {
  const C=part.cells??=(()=>{ const m=new Map();
    for (const f of part.f) { const t=f.map(i=>part.v[i]), lo=[0,1].map(a=>Math.floor(Math.min(...t.map(p=>p[a]))/4)), hi=[0,1].map(a=>Math.floor(Math.max(...t.map(p=>p[a]))/4));
      for (let i=lo[0];i<=hi[0];i++) for (let j=lo[1];j<=hi[1];j++) { const k=i+","+j; if (!m.has(k)) m.set(k,[]); m.get(k).push(t); } }
    return m; })();
  let n=0;
  for (const [a,b,c] of C.get(Math.floor(x/4)+","+Math.floor(y/4))??[]) {
    const e=(p,q)=>(q[0]-p[0])*(y-p[1])-(q[1]-p[1])*(x-p[0]), u=e(b,c),v=e(c,a),w=e(a,b), d=u+v+w;
    if (!d || !(u>0 && v>0 && w>0 || u<0 && v<0 && w<0)) continue;
    if ((u*a[2]+v*b[2]+w*c[2])/d>z) n++;
  }
  return n%2===1;
}
// Middles of the runs of angles where test(angle) holds.
function runs(hit,n=7200) {
  const b=range(n).map(i=>hit(360*(i+.37)/n)), out=[], from=b.indexOf(false);
  if (from<0) return [];
  for (let i=1,start=-1;i<=n;i++) { const on=i<n && b[(from+i)%n];
    if (on && start<0) start=i;
    if (!on && start>=0) { out.push({mid:mod(360*(from+(start+i-1)/2+.37)/n,360),wide:360*(i-start)/n}); start=-1; } }
  return out;
}
test("drop test: anonymous solids rebuild the same maze",()=>{
  for (const [level,seed] of [[0,2],[2,3]]) {
    const r=make(level,seed), rand=PuzzleLab.random(seed+99), z=GearMesh.z;
    // Shuffle, spin and flip the exported solids. Names and colours are lost.
    const bag=r.plate.map(p=>{ const a=rand(36000)/18000*Math.PI,c=Math.cos(a),s=Math.sin(a),f=rand(2)?-1:1;
      const v=p.v.map(([x,y,h])=>[x*c-y*s,(x*s+y*c)*f,h*f]), lo=PuzzleGeometry.bounds(v).lo;
      return {key:rand(1e6),v:v.map(q=>q.map((w,i)=>w-lo[i])),f:p.f}; }).sort((a,b)=>a.key-b.key);
    const tall=p=>PuzzleGeometry.bounds(p.v).size, same=(a,b)=>Math.abs(a-b)<.02;
    const flip=p=>({f:p.f,v:p.v.map(([x,y,h])=>[x,tall(p)[1]-y,tall(p)[2]-h])});
    const only=h=>bag.filter(p=>same(tall(p)[2],h));
    const [tray,...extra]=only(z.top); assert(!extra.length);
    const wheels=only(z.boss-z.gear), discs=only(z.top-z.teeth-.05), pucks=only(23-z.puck);
    assert.equal(wheels.length,discs.length); assert.equal(pucks.length,1);
    assert.equal(only(z.top+2.35).length,wheels.length);
    // Right way up: the tray's floor is full, wheels narrow upward, and a
    // disc's keyed recess is underneath.
    // Least-squares circle, dropping points off the round part.
    const ring=pts=>{ let c, use=pts;
      for (let n=0;n<6;n++) { let a=0,b=0,d=0,u=0,w=0,mx=0,my=0,ms=0;
        for (const [X,Y] of use) { mx+=X/use.length; my+=Y/use.length; ms+=(X*X+Y*Y)/use.length; }
        for (const [X,Y] of use) { const h=X-mx,k=Y-my,q=(X*X+Y*Y-ms)/2; a+=h*h;b+=h*k;d+=k*k;u+=h*q;w+=k*q; }
        const D=a*d-b*b; c=[(d*u-b*w)/D,(a*w-b*u)/D];
        const r=pts.map(p=>Math.hypot(p[0]-c[0],p[1]-c[1])), mid=r.toSorted((x,y)=>x-y)[r.length>>1];
        const gap=r.map(x=>Math.abs(x-mid)), cut=Math.max(.02,2*gap.toSorted((x,y)=>x-y)[r.length>>1]);
        use=pts.filter((p,i)=>gap[i]<=cut); }
      return c; };
    // Wheels and discs both turn on a round hole.
    const centre=p=>{ const c=tall(p).map(x=>x/2); return ring(p.v.filter(v=>Math.hypot(v[0]-c[0],v[1]-c[1])<7.2)); };
    const polar=(c,a,q,h)=>[c[0]+q*Math.cos(rad(a)),c[1]+q*Math.sin(rad(a)),h];
    const share=(p,h)=>{ const [a,b]=tall(p); let n=0; for (let i=.5;i<40;i++) for (let j=.5;j<40;j++) n+=inside(p,[a*i/40+.013,b*j/40+.017,h]); return n/1600; };
    const up=(p,low,high)=>share(p,low)>share(p,high)?p:flip(p);
    const base=up(tray,1.9,z.top-1.9);
    const W=wheels.map(p=>{ const q=up(p,2,z.boss-z.gear-2), c=centre(q), far=Math.max(...q.v.map(v=>Math.hypot(v[0]-c[0],v[1]-c[1])));
      const t=runs(a=>inside(q,polar(c,a,far-.5,1.5))).length, R=M*t/2;
      return {t,mark:runs(a=>!inside(q,polar(c,a,R-5,z.teeth-z.gear-.4))).map(x=>x.mid),
        keys:runs(a=>!inside(q,polar(c,a,GearMesh.boss(t)-.8,z.boss-z.gear-1))).map(x=>x.mid)}; });
    const D=discs.map(p=>{ const q=share(p,1)<share(p,tall(p)[2]-1)?p:flip(p), c=centre(q);
      const far=Math.max(...q.v.map(v=>Math.hypot(v[0]-c[0],v[1]-c[1]))), t=Math.round((far+.25)/1.5);
      return {t,hole:runs(a=>!inside(q,polar(c,a,M*t/2-1,1))).map(x=>x.mid),
        keys:runs(a=>inside(q,polar(c,a,GearMesh.boss(t)-.8,1))).map(x=>x.mid)}; });
    // Posts stand alone in the tray. Each well's width names its wheel.
    const [w,h]=tall(base), step=1, seen=new Set(), posts=[];
    const solid=(i,j)=>inside(base,[i*step+.513,j*step+.517,z.top-1]);
    for (let i=0;i<w;i++) for (let j=0;j<h;j++) if (!seen.has(i+","+j) && solid(i,j)) {
      const list=[[i,j]]; seen.add(i+","+j);
      for (const [a,b] of list) for (const [x,y] of [[a+1,b],[a-1,b],[a,b+1],[a,b-1],[a+1,b+1],[a-1,b-1],[a+1,b-1],[a-1,b+1]])
        if (x>=0 && y>=0 && x<w && y<h && !seen.has(x+","+y) && solid(x,y)) { seen.add(x+","+y); list.push([x,y]); }
      if (list.length<110) posts.push([0,1].map(a=>list.reduce((n,p)=>n+p[a]+.515,0)/list.length));
    }
    // The entry slot can split a post in two on this coarse grid.
    const merged=[]; for (const p of posts) { const o=merged.find(m=>Math.hypot(m.at[0]-p[0],m.at[1]-p[1])<12); if (o) { o.all.push(p); o.at=[0,1].map(a=>o.all.reduce((n,q)=>n+q[a],0)/o.all.length); } else merged.push({at:p,all:[p]}); }
    assert.equal(merged.length,W.length);
    const gears=merged.map(({at})=>{
      // Sharpen the centre on the round post.
      let c=at;
      for (let n=0;n<5;n++) { const e=range(72).map(i=>{ let lo=3,hi=8; const a=i*5+1;
          while (hi-lo>.002) { const m=(lo+hi)/2; if (inside(base,polar(c,a,m,z.top-1))) lo=m; else hi=m; } return [a,lo]; }).filter(([,q])=>q>4);
        c=ring(e.map(([a,q])=>polar(c,a,q,0))); }
      const reach=Math.min(...range(360).map(a=>{ let q=12; while (q<60 && !inside(base,polar(c,a+.3,q,4.5))) q+=.1; return q; }));
      return {x:c[0],y:c[1],t:Math.round((reach-3.6)/1.5)};
    });
    assert.deepEqual(gears.map(g=>g.t).sort(),W.map(w=>w.t).sort()); assert.deepEqual(D.map(d=>d.t).sort(),W.map(w=>w.t).sort());
    const bearing=(a,b)=>mod(Math.atan2(b.y-a.y,b.x-a.x)*180/Math.PI,360), near=(a,b)=>{ const d=mod(a-b,360); return Math.min(d,360-d); };
    const meet=(a,b)=>Math.abs(Math.hypot(a.x-b.x,a.y-b.y)-1.5*(a.t+b.t))<.3;
    // Turn every wheel until its lines point at its neighbours, then key on the disc.
    const order=[gears[0]], links=[]; gears[0].dir=1;
    for (const a of order) for (const b of gears) if (!order.includes(b) && meet(a,b)) { b.dir=-a.dir; links.push({a:order.indexOf(a),b:order.length,angle:bearing(a,b)}); order.push(b); }
    const zero=links[0].angle, grid5=a=>mod(5*Math.round((a-zero)/5),360);
    for (const g of order) {
      const wheel=W.find(w=>w.t===g.t), disc=D.find(d=>d.t===g.t), to=order.filter(h=>h!==g && meet(g,h)).map(h=>bearing(g,h));
      const fits=(from,want)=>{ const set=new Set(from.map(a=>mod(want[0]-a,360)));
        return [...set].filter(t=>want.every(b=>from.some(a=>near(a+t,b)<1))); };
      const spin=fits(wheel.mark,to); assert.equal(spin.length,1,"one way to line up");
      const key=fits(disc.keys,wheel.keys.map(a=>a+spin[0])); assert.equal(key.length,1,"one way to key");
      g.seen=disc.hole.map(a=>a+key[0]);
    }
    for (const e of links) e.angle=grid5(e.angle);
    // Doorways: straight clear lanes to the outside, past no other gear.
    const open8=(g,a,side)=>range(440).every(i=>{ const [x,y]=polar([g.x,g.y],a,M*g.t/2+i/2,8);
      if (gears.some(h=>h!==g && Math.hypot(h.x-x,h.y-y)<M*h.t/2+6)) return false;
      return !inside(base,[x-side*Math.sin(rad(a)),y+side*Math.cos(rad(a)),8]); });
    const doors=order.flatMap((g,k)=>runs(a=>[0,-4,4].every(side=>open8(g,a,side)),1440).map(x=>({g:k,angle:grid5(x.mid)})));
    assert.equal(doors.length,2);
    // One tooth grid per gear, tied together by the meshes.
    const clean=order.map((g,k)=>{ const U=g.seen.map(a=>mod((a-zero)*g.t,unit*g.t)); let grid;
      const e=links.find(e=>e.b===k);
      if (!e) grid=Math.round(U[0]); else { const A=order[e.a], s=mod(A.dir*(A.t*e.angle-A.grid),unit); grid=g.t*(e.angle+180)-g.dir*s; }
      g.grid=mod(grid,unit);
      return {t:g.t,x:g.x,y:g.y,dir:g.dir,grid:g.grid,pockets:U.map(u=>{ const j=Math.round((u-g.grid)/unit); assert(Math.abs(u-g.grid-j*unit)<12,"pocket off grid "+(u-g.grid-j*unit)); return mod(g.grid+j*unit,unit*g.t); })}; });
    // Both doorways are alike. In by one and out by the other is the goal.
    const [enter,door]=doors, layout={gears:clean,links,enter,door}, got=G.solve(layout), model=G.graph(layout);
    assert.equal(got.hops,r.solution.hops); assert(Math.abs(got.teeth-r.solution.teeth)<1e-9);
  }
});

test("every part is one closed solid and fits a 220 mm bed",()=>{
  for (const level of [0,1,2,3]) for (const seed of [1,2,3,4]) for (const p of make(level,seed).plate) {
    PuzzleGeometry.check(p); assert(p.size[0]<=212 && p.size[1]<=212,p.name+p.size);
  }
});
