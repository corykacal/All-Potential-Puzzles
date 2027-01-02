// Tests for DOME. Run: node lab/engine/dome/test.js     About 20 seconds.
//
// The second solver here never sees the rule. It turns the printed outlines and
// looks whether two posts meet, then searches forward from the start.
"use strict";
const assert=require("node:assert"),path=require("node:path"),root=path.resolve(__dirname,"../../..");
const {load,rigOf}=require(path.join(root,"lab/engine/load.js")),{straight,turn}=require(path.join(root,"lab/engine/sweep.js"));
const {engine,result:first}=load(__dirname,{seed:42,level:1}),R=globalThis.DomeRule,M=globalThis.DomeMesh;
const range=n=>Array.from({length:n},(_,i)=>i),tau=2*Math.PI,turnDeg=Math.PI/180;
const done=(name,t)=>console.log("ok  "+name+"  "+((Date.now()-t)/1000).toFixed(1)+" s");

// ---- Outlines as distance from the axis, one value every half degree ----
const fine=720;
function shape(loop) {
  const r=new Float64Array(fine),n=loop.length;
  for (let k=0;k<fine;k++) {
    const a=k*tau/fine,c=Math.cos(a),s=Math.sin(a); let far=0;
    for (let i=0;i<n;i++) {
      const [x,y]=loop[i],[u,v]=loop[(i+1)%n],p=-x*s+y*c,q=-u*s+v*c; if (p<0===q<0) continue;
      const t=p/(p-q); far=Math.max(far,(x+t*(u-x))*c+(y+t*(v-y))*s);
    }
    r[k]=far;
  }
  return r;
}
const shapes=(layout,s)=>range(7).map(i=>shape(M.outline(layout.corners[i],layout.flats[i],s)[0]));
// Do post A turned by a and post B turned by b meet? B stands at distance P in direction d.
// Angles here are whole half degrees.
const cos=Float64Array.from({length:fine},(_,k)=>Math.cos(k*tau/fine)),sin=Float64Array.from({length:fine},(_,k)=>Math.sin(k*tau/fine)),wrap=k=>(k%fine+fine)%fine;
function meet(A,a,B,b,P,d) {
  for (const [p,u,q,v,e] of [[A,a,B,b,d],[B,b,A,a,wrap(d+360)]]) for (let k=-90;k<=90;k+=2) {
    const w=wrap(e+k),r=p[wrap(w-u)],x=r*cos[w]-P*cos[e],y=r*sin[w]-P*sin[e],z=x*x+y*y; if (z>640) continue;
    const s=q[wrap(Math.round(Math.atan2(y,x)/tau*fine)-v)]; if (z<s*s) return true;
  }
  return false;
}
const pairs=range(7).flatMap(i=>range(6).map(d=>[i,R.next[i][d],120*d])).filter(([,j])=>j>=0);
// For every post, own click, way and click of each neighbour: does the turn run free?
function outlineRule(layout,s,P=s.pitch,S=shapes(layout,s)) {
  return range(7).map(i=>pairs.filter(p=>p[0]===i).map(([,j,d])=>({j,free:range(6).map(a=>[-1,1].map(w=>range(6).map(b=>{
    for (let t=4;t<=116;t+=4) if (meet(S[i],wrap(a*120+w*t),S[j],b*120,P,d)) return false;
    return true;
  })))})));
}
// Forward search from the start with that table. The first post is the slowest digit.
function secondSolver(table,start) {
  const size=range(7).map(i=>6**(6-i)),key=a=>a.reduce((n,q,i)=>n+q*size[i],0),seen=new Uint8Array(6**7); let now=[key(start)],n=0; seen[now[0]]=1;
  while (now.length) {
    const then=[];
    for (const k of now) {
      if (k%size[0]===0) return n;
      const a=size.map(z=>Math.floor(k/z)%6);
      for (let i=0;i<7;i++) for (const w of [0,1]) {
        const b=k+((a[i]+(w?1:5))%6-a[i])*size[i]; if (seen[b]) continue;
        if (table[i].every(({j,free})=>free[a[i]][w][a[j]])) { seen[b]=1; then.push(b); }
      }
    }
    now=then; n++;
  }
  return -1;
}

// 1. The outlines obey the written rule on every shipped pattern, also with posts 0.8 mm further apart.
let t=Date.now();
const s=M.sizes({pitch:44,clearance:.35});
let turns=0;
const all=process.argv.includes("--all");   // Every pattern takes a few minutes.
for (const [level,list] of R.found.entries()) list.slice(0,all?list.length:1).forEach((_,k)=>{
  const layout=R.pattern(level,k),S=shapes(layout,s);
  for (const P of [44,44.8]) {
    const table=outlineRule(layout,s,P,S);
    for (const [i,j,d] of pairs) for (let a=0;a<6;a++) for (const w of [-1,1]) for (let b=0;b<6;b++) {
      const alone=range(7).fill(0); alone[i]=a; alone[j]=b;
      // Ask the rule about these two posts only, by giving all others scoops all round.
      const two={corners:layout.corners,flats:layout.flats.map((f,n)=>n===j?f:0)};
      const same=table[i].find(q=>q.j===j).free[a][w>0?1:0][b]; turns++;
      assert.strictEqual(same,R.stopper(two,alone,i,w)<0,"level "+level+" pattern "+k+" post "+i+" by "+j);
    }
  }
});
done("outlines obey the rule: "+turns+" turns of two neighbours on "+(all?64:4)+" patterns",t);

// 2. The second solver agrees on the fewest turns, and the listed solution wins.
t=Date.now(); const counts=[];
for (const level of [0,1,2,3]) {
  const rand=PuzzleLab.random(77+level),layout=R.pattern(level,rand(192)),{D,Q}=R.distances(layout),table=outlineRule(layout,s);
  const start=R.decode(Q[Math.floor(Q.length*(.3+.1*rand(6)))]),want=D[R.code(start)];
  assert.strictEqual(secondSolver(table,start),want); counts.push(want);
  let a=start; for (const id of R.solve(layout,start,D)) { const i=+id[0],w=id[1]==="+"?1:-1; assert(R.stopper(layout,a,i,w)<0); a=R.turned(a,i,w); }
  assert(R.won(a));
}
done("two solvers agree: "+counts.join(", ")+" turns",t);

// 3. Must fail: cut off every sharp corner and nothing is stopped, so the count drops.
t=Date.now();
{
  const L=first.layout,round={corners:range(7).fill(0),flats:L.flats},easy=secondSolver(outlineRule(round,s),L.start);
  const plain=L.start.slice(1).reduce((n,q)=>n+Math.min(q,6-q),0);
  assert.strictEqual(easy,plain); assert(easy<first.path.length);
  // A post put in the wrong way round can leave a place that no dome can reach.
  const {D}=R.distances(R.pattern(3,0)); let lost=0; for (let k=0;k<D.length;k++) lost+=D[k]<0; assert(lost>0);
  const gone=R.decode(D.indexOf(-1)),D2=outlineRule(R.pattern(3,0),s); assert.strictEqual(secondSolver(D2,gone)>=0 && R.distances(R.pattern(3,0)).D[R.code(gone)]>=0,false);
  done("rounding every corner makes it "+easy+" turns instead of "+first.path.length,t);
}

// 4. Two posts moved together in any way, on a 3 degree grid of both angles. Inside each
// square of clicks the free places must join two corners only if single turns do.
t=Date.now(); let squares=0;
for (const level of all?[0,1,2,3]:[1,3]) {
  const layout=R.pattern(level,0),S=shapes(layout,s),step=3,n=360/step,m=60/step;
  for (const [i,j,d] of pairs) if (i<j) {
    const hit=new Uint8Array(n*n); for (let a=0;a<n;a++) for (let b=0;b<n;b++) hit[a*n+b]=meet(S[i],a*step*2,S[j],b*step*2,s.pitch,d)?1:0;
    const at=(a,b)=>hit[a%n*n+b%n];
    for (let q=0;q<6;q++) for (let r=0;r<6;r++) {
      squares++; const label=new Int32Array((m+1)*(m+1)).fill(-1); let c=0;
      for (let k=0;k<label.length;k++) if (label[k]<0 && !at(q*m+Math.floor(k/(m+1)),r*m+k%(m+1))) {
        const list=[k]; label[k]=c; for (const z of list) { const x=Math.floor(z/(m+1)),y=z%(m+1);
          for (const [u,v] of [[x-1,y],[x+1,y],[x,y-1],[x,y+1]]) if (u>=0&&v>=0&&u<=m&&v<=m) { const w=u*(m+1)+v; if (label[w]<0 && !at(q*m+u,r*m+v)) { label[w]=c; list.push(w); } } } c++;
      }
      const corner=[label[0],label[m],label[m*(m+1)],label[m*(m+1)+m]]; assert(corner.every(x=>x>=0));
      const line=(x0,y0,dx,dy)=>range(m+1).every(k=>!at(q*m+x0+k*dx,r*m+y0+k*dy)),root=[0,1,2,3],find=x=>root[x]===x?x:find(root[x]);
      for (const [x,y,ok] of [[0,1,line(0,0,0,1)],[2,3,line(m,0,0,1)],[0,2,line(0,0,1,0)],[1,3,line(0,m,1,0)]]) if (ok) root[find(x)]=find(y);
      for (let x=0;x<4;x++) for (let y=0;y<x;y++) assert.strictEqual(corner[x]===corner[y],find(x)===find(y),"posts "+i+" and "+j+" slip past each other together");
    }
  }
}
done("two posts at once open nothing new: "+squares+" squares",t);

// 5. The printed solids. Clips hold, posts that lean still stop.
t=Date.now();
{
  const rig=rigOf(first),parts=Object.fromEntries(rig.built().map(p=>[p.name,globalThis.PuzzleCheck.world(p)]));
  for (const k of range(7)) {
    const post=parts[M.names[k]],clip=parts["Clip "+(k+1)];
    const hold=straight(post,clip,[0,0,15]); assert(hold.width>1.2 && hold.at<.5,"clip "+(k+1)+" holds by "+hold.width);
    const bar=straight(clip,parts.Base,[0,0,15]); assert(bar.width>2 && bar.at<1,"bar "+(k+1));
  }
  // Lean two posts one degree away from each other, as far as the clips allow, and try every stop again.
  const a=range(7).fill(0),L=first.layout; let weak=9,n=0;
  for (const [i,j,d] of pairs) for (const w of [1,-1]) {
    const only={corners:L.corners,flats:L.flats.map((f,k)=>k===j?f:0)}; if (R.stopper(only,a,i,w)<0) continue;
    const e=d*tau/fine,axis=[-Math.sin(e),Math.cos(e),0],lean=(k,g)=>({rotate:g*turnDeg,axis,pivot:[...M.spot(s,k),M.base.plate]}),z=[-Math.sin(turnDeg)*Math.cos(e),-Math.sin(turnDeg)*Math.sin(e),Math.cos(turnDeg)];
    const r=turn(parts[M.names[i]],parts[M.names[j]],{axis:z,pivot:[...M.spot(s,i),M.base.plate],angle:w*tau/6},{poseA:lean(i,-1),poseB:lean(j,1)}); weak=Math.min(weak,r.width); n++;
  }
  assert(n>0 && weak>1.2,"leaning posts stop by "+weak);
  done("clips hold, and "+n+" stops hold by "+weak+" mm with both posts leaning 1 degree apart",t);
}
console.log("All good: "+engine.title);
