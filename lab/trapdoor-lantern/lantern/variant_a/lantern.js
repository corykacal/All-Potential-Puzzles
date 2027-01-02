// Lantern variant A: rules, complete BFS, seeded generator. Plain JS, node or browser.
// Wheel i turns r_i in Z_K. Bar j at angle station a_j, drop s_j in 0..S-1 (0 = peg fully up).
// Tooth at offset o sits at level o+s. Wheel i fills level wl[i]; all other levels are gaps.
// Tooth in wheel i needs notch cell (a_j - r_i) mod K. Turning r -> r+1 moves the tooth from
// cell c to c-1; a tooth in the rim allows that only if the two cells are one wide notch (join[c-1]).
"use strict";
function rng(seed){let t=seed>>>0;return()=>{t=(t+0x6d2b79f5)>>>0;let x=Math.imul(t^t>>>15,1|t);x=x+Math.imul(x^x>>>7,61|x)^x;return((x^x>>>14)>>>0)/4294967296}}
function compile(L){
  const {K,S}=L,W=L.wheels.length,B=L.bars.length,mod=x=>((x%K)+K)%K;
  const eng=L.bars.map(b=>{const e=[];for(let s=0;s<S;s++){let m=0;L.wl.forEach((l,i)=>{if(b.teeth.includes(l-s))m|=1<<i});e.push(m)}return e});
  const ok=L.wheels.map(w=>{const o=[];for(let r=0;r<K;r++){let m=0;L.bars.forEach((b,j)=>{if(w.notch[mod(b.at-r)])m|=1<<j});o.push(m)}return o});
  const tk=L.wheels.map(w=>{const o=[];for(let r=0;r<K;r++){let m=0;L.bars.forEach((b,j)=>{const c=mod(b.at-r);if(w.notch[c]&&w.notch[mod(c-1)]&&w.join[mod(c-1)])m|=1<<j});o.push(m)}return o});
  const mul=[];let N=1;for(let i=0;i<W;i++){mul.push(N);N*=K}for(let j=0;j<B;j++){mul.push(N);N*=S}
  return{L,K,S,W,B,eng,ok,tk,mul,N};
}
const decode=(C,id)=>{const v=[];for(let a=0;a<C.W+C.B;a++){const m=a<C.W?C.K:C.S;v.push(id%m);id=(id/m)|0}return v};
const encode=(C,v)=>v.reduce((s,x,a)=>s+x*C.mul[a],0);
function step(C,v,a,d){ // returns new coordinate or -1
  const{W,B,K,S}=C;
  if(a<W){let e=0;for(let j=0;j<B;j++)if(C.eng[j][v[W+j]]>>a&1)e|=1<<j;
    const r=v[a],q=d>0?(r+1)%K:(r+K-1)%K;return (e&~C.tk[a][d>0?r:q])?-1:q}
  const j=a-W,s=v[a]+d;if(s<0||s>=S)return -1;
  for(let i=0,m=C.eng[j][s];m;i++,m>>=1)if(m&1&&!(C.ok[i][v[i]]>>j&1))return -1;
  return s}
const legal=(C,v)=>{for(let j=0;j<C.B;j++)for(let i=0;i<C.W;i++)if(C.eng[j][v[C.W+j]]>>i&1&&!(C.ok[i][v[i]]>>j&1))return false;return true};
// metric 'hand': one continuous turn or slide of any length = 1. 'click': one station = 1.
function bfs(C,metric,opt={}){
  const{W,B,K,S,N,mul}=C,n=W+B,hand=metric==="hand";
  const dist=new Int16Array(N).fill(-1),par=opt.path?new Int32Array(N).fill(-1):null,q=new Int32Array(N);
  const st=opt.from||Array(n).fill(0);if(!opt.anyUp&&!legal(C,st))return{d:-1,size:0};
  let h=0,t=1,goal=-1;q[0]=encode(C,st);dist[q[0]]=0;
  if(opt.anyUp){t=0;dist.fill(-1);for(let x=0;x<K**W;x++)if(legal(C,decode(C,x))){dist[x]=0;q[t++]=x}} // every wheel setting with all pegs up
  while(h<t){const id=q[h++],v=decode(C,id),d0=dist[id];
    let g=true;for(let j=0;j<B;j++)if(v[W+j]!==S-1){g=false;break}
    if(g&&goal<0){goal=id;if(!opt.full)break}
    for(let a=0;a<n;a++)for(let d=-1;d<2;d+=2){const o=v[a];let id2=id;
      for(let k=1;;k++){const x=step(C,v,a,d);if(x<0||x===o)break;id2+=(x-v[a])*mul[a];v[a]=x;
        if(dist[id2]<0){dist[id2]=d0+1;if(par)par[id2]=id;q[t++]=id2}
        if(!hand)break}
      v[a]=o}}
  const R={d:goal<0?-1:dist[goal],size:t,goal,dist,q};
  if(par&&goal>=0){const p=[];for(let x=goal;x>=0;x=par[x])p.push(decode(C,x));R.path=p.reverse()}
  return R}
// Combination-lock tests.
function lockTests(L){
  const C=compile(L),{W,B,K,S}=C,R={};let keys=0,RK=K**W;
  for(let x=0;x<RK;x++){const v=decode(C,x).slice(0,W).concat(Array(B).fill(0));let g=true;
    for(let j=0;j<B&&g;j++)for(let s=0;s<S&&g;s++)for(let i=0;i<W;i++)if(C.eng[j][s]>>i&1&&!(C.ok[i][v[i]]>>j&1)){g=false;break}
    if(g)keys++}
  R.universalKeys=keys; // wheel settings at which every bar just falls all the way
  // monotone: can it be solved with no bar ever moving up?
  const seen=new Uint8Array(C.N),q=[0];seen[0]=1;R.monotone=false;
  // also smallest total retreat handled by 0-1 style Dijkstra (retreat cost = upward clicks)
  const cost=new Int16Array(C.N).fill(32000);cost[0]=0;let cur=[0],nx=[],c=0;R.minRetreat=-1;
  while(cur.length&&R.minRetreat<0){nx=[];while(cur.length){const id=cur.pop();if(cost[id]!==c)continue;const v=decode(C,id);
      if(v.slice(W).every(s=>s===S-1)){R.minRetreat=c;break}
      for(let a=0;a<W+B;a++)for(let d=-1;d<2;d+=2){const x=step(C,v,a,d);if(x<0)continue;const i2=id+(x-v[a])*C.mul[a],w=a>=W&&d<0?1:0;
        if(cost[i2]>c+w){cost[i2]=c+w;(w?nx:cur).push(i2)}}}
    if(R.minRetreat<0){cur=nx;c++}}
  R.monotone=R.minRetreat===0;return R}
// Real choices on the route: hand moves of a part other than the one just moved, after which some
// third move is possible (not a move you can only take back). 1 = forced.
function options(C,v,last){const n=C.W+C.B,out=[];
  const canOther=(u,a)=>{for(let b=0;b<n;b++)if(b!==a&&(step(C,u,b,1)>=0||step(C,u,b,-1)>=0))return true;return false};
  for(let a=0;a<n;a++){if(a===last)continue;const seen=new Set([v[a]]);
    for(let d=-1;d<2;d+=2){const u=v.slice();for(;;){const x=step(C,u,a,d);if(x<0||seen.has(x))break;u[a]=x;seen.add(x);if(canOther(u,a)||u.slice(C.W).every(s=>s===C.S-1))out.push([a,x])}}}
  return out}
function routeChoice(C,path){let last=-1;const o=[];for(let k=0;k+1<path.length;k++){o.push(options(C,path[k],last).length);last=path[k].findIndex((x,i)=>x!==path[k+1][i])}return o}
// Player who never takes back the last move and never makes a pointless one, otherwise picks at random.
function randomPlayer(C,seed,games=200,cap=5000){const R=rng(seed),T=[];for(let g=0;g<games;g++){let v=Array(C.W+C.B).fill(0),last=-1,t=0;
    while(t<cap&&!v.slice(C.W).every(s=>s===C.S-1)){let o=options(C,v,last);if(!o.length)o=options(C,v,-1);const[a,x]=o[R()*o.length|0];v[a]=x;last=a;t++}T.push(t)}
  return T.sort((a,b)=>a-b)[games>>1]}
// Same, but drops a bar whenever one can drop (the obvious strategy); null = median game never solves within cap.
function pusher(C,seed,games=100,cap=5000){const R=rng(seed),T=[];for(let g=0;g<games;g++){let v=Array(C.W+C.B).fill(0),last=-1,t=0;
    while(t<cap&&!v.slice(C.W).every(s=>s===C.S-1)){let o=options(C,v,last);if(!o.length)o=options(C,v,-1);const p=o.filter(m=>m[0]>=C.W&&m[1]>v[m[0]]);if(p.length&&R()<.9)o=p;const[a,x]=o[R()*o.length|0];v[a]=x;last=a;t++}T.push(t)}
  const m=T.sort((a,b)=>a-b)[games>>1];return m>=cap?null:m}
const without=(L,kind,k)=>{const M=JSON.parse(JSON.stringify(L));if(kind==="bar")M.bars[k].teeth=[];else{M.wheels[k].notch.fill(1);M.wheels[k].join.fill(1)}return M};
function analyse(L){
  const C=compile(L),H=bfs(C,"hand",{path:true}),c=bfs(C,"click",{path:true,full:true}),n=C.W+C.B;
  const out={hand:H.d,click:c.d,states:c.size};if(H.d<0)return out;
  let edges=0,ends=0,far=0;for(let k=0;k<c.size;k++){const v=decode(C,c.q[k]);let e=0;for(let a=0;a<n;a++)for(let d=-1;d<2;d+=2)if(step(C,v,a,d)>=0)e++;edges+=e;if(e===1)ends++;far=Math.max(far,c.dist[c.q[k]])}
  out.meanClickChoices=+(edges/c.size).toFixed(2);out.deadEndStates=ends;out.eccentricity=far;
  const mv=[];for(let k=1;k<H.path.length;k++){const A=H.path[k-1],b=H.path[k],a=A.findIndex((x,i)=>x!==b[i]);mv.push([a,A[a],b[a]])}
  out.moves=mv.map(([a,x,y])=>(a<C.W?"W"+(a+1):"B"+(a-C.W+1))+":"+x+">"+y);
  out.perPart=Array(n).fill(0);mv.forEach(m=>out.perPart[m[0]]++);out.barUps=mv.filter(m=>m[0]>=C.W&&m[2]<m[1]).length;
  // branching met along the route: number of movable parts
  out.movableAlongRoute=H.path.slice(0,-1).map(v=>{let k=0;for(let a=0;a<n;a++)if(step(C,v,a,1)>=0||step(C,v,a,-1)>=0)k++;return k});
  out.withoutWheel=L.wheels.map((_,k)=>bfs(compile(without(L,"wheel",k)),"hand").d);
  out.withoutBar=L.bars.map((_,k)=>bfs(compile(without(L,"bar",k)),"hand").d);
  out.choices=routeChoice(C,H.path);out.choiceBits=+out.choices.reduce((s,x)=>s+Math.log2(Math.max(1,x)),0).toFixed(1);out.forced=out.choices.filter(x=>x<2).length;out.randomMedian=randomPlayer(C,7);out.pusherMedian=pusher(C,7);
  Object.assign(out,lockTests(L));return out}
function randomLayout(P,R){const {K,S,W,B,H}=P,base=P.pad;
  const at=P.even?[...Array(B).keys()].map(i=>i*(K/B|0)):[...Array(K).keys()];if(!P.even)for(let i=K-1;i>0;i--){const j=R()*(i+1)|0;[at[i],at[j]]=[at[j],at[i]]}
  return{K,S,H,wl:[...Array(W).keys()].map(i=>base+2*i),
   wheels:[...Array(W)].map(()=>({notch:[...Array(K)].map(()=>+(R()<.45)),join:[...Array(K)].map(()=>P.wide&&R()<.5?1:0)})),
   bars:at.slice(0,B).sort((a,b)=>a-b).map(a=>({at:a,teeth:[...Array(H-S+1).keys()].filter(()=>R()<.45)}))}}
const valid=(L,P)=>L.bars.every(b=>b.teeth.length&&b.teeth.length<=(P.maxTeeth||4)&&(!P.exit||!L.wl.some(l=>b.teeth.includes(l-L.S+1))));
function mutate(L,P,R){const M=JSON.parse(JSON.stringify(L)),n=1+(R()*3|0);for(let k=0;k<n;k++){const u=R();
   if(u<.45){const w=M.wheels[R()*P.W|0];w.notch[R()*P.K|0]^=1}
   else if(u<.55&&P.wide){const w=M.wheels[R()*P.W|0];w.join[R()*P.K|0]^=1}
   else if(u<.9){const b=M.bars[R()*P.B|0],o=R()*(P.H-P.S+1)|0;b.teeth=b.teeth.includes(o)?b.teeth.filter(x=>x!==o):[...b.teeth,o].sort((a,b)=>a-b)}
   else if(!P.even){const a=R()*P.K|0;if(!M.bars.some(b=>b.at===a))M.bars[R()*P.B|0].at=a}}return M}
function search(P,seed,iters,score){const R=rng(seed);let L,best=-1,bL=null;
  const ev=score||(M=>bfs(compile(M),"hand").d);
  let tries=0;do{L=randomLayout(P,R);best=valid(L,P)?ev(L):-1}while(best<1&&++tries<400);
  let cur=best;bL=L;let T=1.2;
  for(let k=0;k<iters;k++){const M=mutate(L,P,R);if(!valid(M,P))continue;const d=ev(M);if(d<1)continue;
    const temp=T*(1-k/iters)+.05;if(d>=cur||R()<Math.exp((d-cur)/temp)){L=M;cur=d;if(d>best){best=d;bL=M}}}
  return{best,L:bL}}
module.exports={rng,compile,decode,encode,step,legal,bfs,lockTests,analyse,without,randomLayout,valid,mutate,search,options,routeChoice,randomPlayer,pusher};
