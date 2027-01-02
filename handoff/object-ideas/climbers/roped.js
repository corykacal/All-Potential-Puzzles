// Roped: two climbers on one cord. Tracks are edges of a small graph, trees are points the cord cannot pass.
// State = node of A, node of B, taut cord (trees it bends at, with signed bend). Exact search, seeded generator.
// node roped.js [first seed] [seeds] [improving steps] [file for the best board]
"use strict";
const S=34,H=S*Math.sqrt(3)/2,ROWS=[6,5,4,3,2],EPS=1e-9;
const N=[];ROWS.forEach((k,r)=>{for(let i=0;i<k;i++)N.push([(i-(k-1)/2)*S,r*H]);});
const ALL=[];N.forEach((p,i)=>N.forEach((q,j)=>{if(i<j&&Math.hypot(p[0]-q[0],p[1]-q[1])<S*1.01)ALL.push([i,j]);}));
const TOP=[N.length-2,N.length-1];
const cross=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
const ang=(x,p,y)=>{const a=[x[0]-p[0],x[1]-p[1]],b=[y[0]-p[0],y[1]-p[1]];return Math.atan2(a[0]*b[1]-a[1]*b[0],a[0]*b[0]+a[1]*b[1]);};
const turn=(a,b,c)=>ang([2*b[0]-a[0],2*b[1]-a[1]],b,c);
const hit=(a,b,c,d)=>cross(a,b,c)*cross(a,b,d)<-EPS&&cross(c,d,a)*cross(c,d,b)<-EPS;
function rng(s){return()=>{s=s+0x6d2b79f5|0;let t=Math.imul(s^s>>>15,1|s);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296;};}
// Trees met when the free corner v of u,v,w is pulled straight, in order from u to w: the hull on v's side.
function chain(T,u,v,w){
  const o=Math.sign(cross(u,v,w));if(!o)return[];
  const q=T.map((_,i)=>i).filter(i=>o*cross(u,v,T[i])>EPS&&o*cross(v,w,T[i])>EPS&&o*cross(w,u,T[i])>EPS);
  const out=[];let c=u;
  for(;;){let b=-1;for(const i of q)if(!out.includes(i)&&(b<0||o*cross(c,T[b],T[i])<0))b=i; // closest to the side of v
    if(b<0||o*cross(c,w,T[b])>-EPS)break;out.push(b);c=T[b];}
  return out;
}
// The end at a moves straight to a2. rope=[[tree,bend],...] from a to b. Bends change by swept angles, never by a jump.
// Returns the new taut rope, or null when a bend reaches half a turn: the cord would lie across itself.
function slide(T,rope,a,a2,b){
  const r=[[-1,0,0],...rope.map(x=>[x[0],x[1],Math.sign(x[1])])],at=i=>i<0?a2:i>=r.length?b:r[i][0]<0?a:T[r[i][0]];
  // r[0] is the old place of the end, a corner that nothing holds.
  const drop=i=>{const u=at(i-1),v=at(i),w=at(i+1),o=Math.sign(cross(u,v,w)),c=chain(T,u,v,w).filter(t=>t!==r[i][0]);
    const first=c.length?T[c[0]]:w,last=c.length?T[c[c.length-1]]:u;
    if(i>0)r[i-1][1]+=ang(v,u,first);
    if(i+1<r.length)r[i+1][1]-=ang(v,w,last);
    const ins=c.map((t,k)=>[t,turn(k?T[c[k-1]]:u,T[t],k+1<c.length?T[c[k+1]]:w),o]);
    r.splice(i,1,...ins);};
  drop(0);
  for(let guard=0;guard<99;guard++){
    if(r.some(x=>Math.abs(x[1])>Math.PI-1e-6))return null;
    const i=r.findIndex(x=>x[1]*x[2]<=0);if(i<0)return r.map(x=>[x[0],x[1]]);
    drop(i);
  }
  throw Error("rope did not settle");
}
const flip=r=>r.map(x=>[x[0],-x[1]]).reverse();         // the same bend has the other sign from the other end
const length=(T,r,a,b)=>{let c=a,l=0;for(const[t]of r){l+=Math.hypot(T[t][0]-c[0],T[t][1]-c[1]);c=T[t];}return l+Math.hypot(b[0]-c[0],b[1]-c[1]);};
const crossed=(T,r,a,a2,b)=>{const p=[...r.map(x=>T[x[0]]),b];for(let i=0;i+1<p.length;i++)if(hit(a,a2,p[i],p[i+1]))return true;return false;};
const key=(a,b,r)=>a+","+b+":"+r.map(x=>x[0]+(x[1]>0?"+":"-")).join("");
// One end along one straight piece of track.
function step(P,s,who,to,stat){
  const{T,L,P:Q}=P,a=Q[s.a],b=Q[s.b];let r;
  if(who===0){if(crossed(T,s.r,a,Q[to],b)){stat&&stat.met++;return null;}r=slide(T,s.r,a,Q[to],b);}
  else{const f=flip(s.r);if(crossed(T,f,b,Q[to],a)){stat&&stat.met++;return null;}r=slide(T,f,b,Q[to],a);r=r&&flip(r);}
  if(!r){stat&&stat.self++;return null;}
  return who===0?{a:to,b:s.b,r}:{a:s.a,b:to,r};
}
const fits=(P,s)=>length(P.T,s.r,P.P[s.a],P.P[s.b])<=P.L;
function next(P,s,stat){
  const out=[];
  for(const to of P.adj[s.a]){if(to===s.b)continue;const n=step(P,s,0,to,stat);if(!n)continue;
    if(fits(P,n))out.push(n);else stat&&stat.taut++;
    for(const t2 of P.adj[s.b]){if(t2===to||t2===s.a)continue;const m=step(P,n,1,t2);if(m&&fits(P,m))out.push({...m,both:!fits(P,n)});}} // two hands together
  for(const to of P.adj[s.b]){if(to===s.a)continue;const n=step(P,s,1,to,stat);if(!n)continue;
    if(fits(P,n))out.push(n);else stat&&stat.taut++;}
  return out;
}
// Distance in single slides. A move that needs both hands at once counts as two.
function bfs(P,src,cap=60000,stat){
  const D=new Map(),B=[[],[]];for(const s of src){D.set(key(s.a,s.b,s.r),{d:0,s,from:null});B[0].push(s);}
  for(let d=0;d<B.length;d++)for(const s of B[d]||[]){const k=key(s.a,s.b,s.r),e=D.get(k);if(e.d!==d||e.done)continue;e.done=1;
    for(const n of next(P,s,stat)){const q=key(n.a,n.b,n.r),c=d+((n.a!==s.a&&n.b!==s.b)?2:1),o=D.get(q);
      if(!o||o.d>c){D.set(q,{d:c,s:n,from:k});(B[c]=B[c]||[]).push(n);if(D.size>cap)return null;}}}
  return D;
}
function board(seed){
  const R=rng(seed),pick=a=>a.splice(Math.floor(R()*a.length),1)[0];
  const inner=ALL.filter(e=>!(e[0]===TOP[0]&&e[1]===TOP[1])),T=[],cut=new Set();
  const pool=inner.filter(([i,j])=>{const x=(N[i][0]+N[j][0])/2,y=(N[i][1]+N[j][1])/2;return y>8&&Math.abs(x)<(2.5*S-y/H*S/2)-9;});
  const m=5+Math.floor(R()*2);
  while(T.length<m&&pool.length){const e=pick(pool),x=(N[e[0]][0]+N[e[1]][0])/2+(R()-.5)*3+.13,y=(N[e[0]][1]+N[e[1]][1])/2+(R()-.5)*3+.07;
    if(T.some(t=>Math.hypot(t[0]-x,t[1]-y)<S*.95))continue;T.push([x,y]);cut.add(""+e);}
  // A random spanning tree of the rest plus a few loops: few bold paths, real detours.
  let rest=ALL.filter(e=>!cut.has(""+e));const E=[[...TOP]],up=N.map((_,i)=>i),f=i=>up[i]===i?i:f(up[i]);up[TOP[0]]=TOP[1];
  rest=rest.filter(e=>""+e!==""+TOP);const extra=[];
  while(rest.length){const e=pick(rest);if(f(e[0])!==f(e[1])){up[f(e[0])]=f(e[1]);E.push(e);}else extra.push(e);}
  if(N.some((_,i)=>f(i)!==f(0)))return null;
  E.push(...extra.slice(0,3+Math.floor(R()*4)));
  return{T,E};
}
function make(B,L,cutInto=1){
  const P=N.map(p=>p.slice()),adj=N.map(()=>[]);
  for(const[i,j]of B.E){let c=i;for(let k=1;k<=cutInto;k++){let n=j;if(k<cutInto){n=P.length;P.push([0,1].map(z=>N[i][z]+(N[j][z]-N[i][z])*k/cutInto));adj.push([]);}adj[c].push(n);adj[n].push(c);c=n;}}
  return{T:B.T,E:B.E,L,P,adj};
}
const isGoal=s=>s.a>=TOP[0]&&s.b>=TOP[0]&&s.a<N.length&&s.b<N.length;
function study(B,L){
  const P=make(B,L),stat={met:0,self:0,taut:0},one=bfs(P,[{a:TOP[0],b:TOP[1],r:[]},{a:TOP[1],b:TOP[0],r:[]}],8000,stat);
  if(!one||one.size<60)return null;
  const D=bfs(P,[...one.values()].map(x=>x.s).filter(isGoal),8000);
  const low=[...D.values()].filter(x=>x.s.a<6&&x.s.b<6&&x.s.r.length>=2);
  if(!low.length)return null;
  low.sort((x,y)=>y.d-x.d||y.s.r.length-x.s.r.length);
  return{P,D,start:low[0].s,best:low[0].d,stat,size:D.size};
}
function trace(D,s){const o=[];let k=key(s.a,s.b,s.r);while(k){o.push(D.get(k).s);k=D.get(k).from;}return o;}
function random(P,s0,R,limit){let s=s0,last="";for(let i=1;i<=limit;i++){let n=next(P,s).filter(x=>(x.a===s.a)!==(x.b===s.b));const m=n.filter(x=>key(x.a,x.b,x.r)!==last);if(m.length)n=m;last=key(s.a,s.b,s.r);s=n[Math.floor(R()*n.length)];if(isGoal(s))return i;}return 0;}
module.exports={measure,climb,verify,N,S,H,TOP,board,make,study,trace,random,bfs,next,key,fits,isGoal,rng,length};
// Slides needed on the same tracks if the cord were not there.
function bare(B,s){const P=make({T:[],E:B.E},999),D=bfs(P,[{a:s.a,b:s.b,r:[]}],20000);let d=99;for(const x of D.values())if(isGoal(x.s))d=Math.min(d,x.d);return d;}
// Improve a board by small changes: move a tree, add or remove a piece of track, change the cord.
function climb(seed,steps){
  const R=rng(seed*7919+1),clone=B=>({T:B.T.map(t=>t.slice()),E:B.E.map(e=>e.slice())});let B;for(let i=0;!B;i++)B=board(seed+i*1000);
  const onTree=(B,e)=>B.T.some(t=>Math.hypot(t[0]-(N[e[0]][0]+N[e[1]][0])/2,t[1]-(N[e[0]][1]+N[e[1]][1])/2)<6);
  const rate=(B,L)=>{const z=study(B,L);if(!z)return[-99];const bad=z.stat.met+z.stat.self;z.free=bare(B,z.start);return[z.best-z.free*.85+2*Math.log2(z.size/100)-(bad?6+Math.min(6,bad/20):0),z];};
  let L=90,[v,z]=rate(B,L);
  for(let i=0;i<steps;i++){const C=clone(B);let l=L;const u=R();
    if(u<.35&&C.E.length>1)C.E.splice(1+Math.floor(R()*(C.E.length-1)),1);
    if(u>.2&&u<.65){const e=ALL[Math.floor(R()*ALL.length)];if(C.E.some(x=>""+x===""+e)||onTree(C,e))continue;C.E.push(e);}
    if(u>.65&&u<.9){const e=ALL[Math.floor(R()*ALL.length)],x=(N[e[0]][0]+N[e[1]][0])/2,y=(N[e[0]][1]+N[e[1]][1])/2;
      if(C.T.length>4)C.T.splice(Math.floor(R()*C.T.length),1);
      if(y<8||Math.abs(x)>2.5*S-y/H*S/2-9||C.T.some(t=>Math.hypot(t[0]-x,t[1]-y)<S*.95)||C.E.some(f=>""+f===""+e))continue;
      C.T.push([x+(R()-.5)*3+.13,y+(R()-.5)*3+.07]);}
    if(u>=.9)l=70+5*Math.floor(R()*9);
    const[w,y]=rate(C,l);if(w>=v-(R()<.05?1:0)){B=C;L=l;v=w;z=y;}}
  return{B,L,v,z};
}
// Independent check of slide: letters where a path passes above each tree, cancelled in pairs, must not change.
function word(T,pts){const w=[];for(let i=0;i+1<pts.length;i++){const[p,q]=[pts[i],pts[i+1]],c=[];
    T.forEach((t,k)=>{const l=p[0]<t[0],m=q[0]<t[0];if(l!==m){const f=(t[0]-p[0])/(q[0]-p[0]);if(p[1]+f*(q[1]-p[1])>t[1])c.push([f,k+1]);}});
    c.sort((x,y)=>x[0]-y[0]);for(const[,k]of c){const v=q[0]>p[0]?k:-k;if(w[w.length-1]===-v)w.pop();else w.push(v);}}return w.join();}
function drawn(T,r,a,b){const p=[a,...r.map(x=>T[x[0]]),b],o=[a];for(let i=1;i+1<p.length;i++){const s=Math.sign(r[i-1][1]),u=p[i-1],v=p[i],w=p[i+1],n=(x,y)=>{const d=Math.hypot(y[0]-x[0],y[1]-x[1]);return[(y[1]-x[1])/d*s*1e-5,-(y[0]-x[0])/d*s*1e-5];},e=n(u,v),f=n(v,w),g=[e[0]+f[0],e[1]+f[1]],h=Math.hypot(...g)||1;
    o.push([v[0]+e[0],v[1]+e[1]],[v[0]+g[0]/h*1e-5,v[1]+g[1]/h*1e-5],[v[0]+f[0],v[1]+f[1]]);}o.push(b);return o;}
function verify(P,D){let n=0;for(const{s}of D.values())for(const who of[0,1])for(const to of P.adj[who?s.b:s.a]){if(to===(who?s.a:s.b))continue;const m=step(P,s,who,to);if(!m)continue;n++;
    const Q=P.P,old=drawn(P.T,s.r,Q[s.a],Q[s.b]);who?old.push(Q[to]):old.unshift(Q[to]);
    if(word(P.T,old)!==word(P.T,drawn(P.T,m.r,Q[m.a],Q[m.b])))throw Error("rope jumped a tree at "+key(s.a,s.b,s.r)+" to "+to+" "+key(m.a,m.b,m.r));}return n;}
// How it plays: choices on the best line, longest stretch without a choice, random play, and how exact the cord must be.
function measure(B,L,z){
  const p=trace(z.D,z.start),kinds=p.slice(0,-1).map((s,i)=>{const from=i?key(p[i-1].a,p[i-1].b,p[i-1].r):"";return next(z.P,s).filter(n=>key(n.a,n.b,n.r)!==from&&((n.a===s.a)!==(n.b===s.b)||n.both)).length;});
  let dull=0,run=0;for(const k of kinds){run=k<2?run+1:0;dull=Math.max(dull,run);}
  const R=rng(5),t=[];for(let i=0;i<400;i++)t.push(random(z.P,z.start,R,2000)||Infinity);t.sort((a,b)=>a-b);
  const dist=l=>{const P=make(B,l),D=bfs(P,[z.start],20000);if(!D)return-1;let d=0;for(const x of D.values())if(isGoal(x.s)&&(!d||x.d<d))d=x.d;return d;};
  let down=0,must=0;for(let i=1;i<p.length;i++){const a=p[i-1],c=p[i];down+=(N[c.a][1]<N[a.a][1]-1)+(N[c.b][1]<N[a.b][1]-1);
    if(a.a!==c.a&&a.b!==c.b){const x=c.a!==a.b&&step(z.P,a,0,c.a),y=c.b!==a.a&&step(z.P,a,1,c.b);if(!(x&&fits(z.P,x))&&!(y&&fits(z.P,y)))must++;}}
  // The same board with every track cut in four, so the climbers may also stop between crossings.
  const k=4,P=make(B,L,k),F=bfs(P,[z.start],200000);let fine=0;for(const x of F.values())if(isGoal(x.s)&&(!fine||x.d<fine))fine=x.d;
  return{slides:z.best,withoutCord:bare(B,z.start),states:z.size,choices:kinds.filter(k=>k>1).length,dull,down,bothHands:must,within100:t.filter(x=>x<=100).length/400,within1000:t.filter(x=>x<=1000).length/400,cord:[L-2,L-1,L+1,L+2].map(dist).join("/"),fine:fine/k,bends:z.start.r.length};
}
if(require.main===module){
  const[a=1,n=10,steps=1500]=process.argv.slice(2).map(Number);
  let top=-99;const file=process.argv[5];
  for(let seed=a;seed<a+n;seed++){const{B,L,v,z}=climb(seed,steps);if(!z)continue;verify(z.P,z.D);
    if(file&&v>top){top=v;const t=trace(z.D,z.start);require("fs").writeFileSync(file,JSON.stringify({seed,steps,cord:L,T:B.T,E:B.E,start:z.start,end:t[t.length-1],path:t}));}
    console.log(seed,"rate",v.toFixed(1),"cord",L,"met",z.stat.met,z.stat.self,"trees",B.T.length,"tracks",B.E.length,JSON.stringify(measure(B,L,z)));}
}
