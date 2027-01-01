'use strict';
// Climb objective that rewards real decisions instead of raw depth. score(p, g=compile(p), b=bfs(g,[home]), options)
// options: target (shortest pushes), states:[lo,hi] reachable-state band, live (wanted share of steps with a deep wrong push),
//          dull (longest tolerated run of steps without one), counter (wanted pushes that visibly move away), deep (pushes a wrong branch must run), paths
const M=require('./lib.js');
function measure(p,g,b,o={}){const G=M.graph(p,g,b),{nb,dist,start,n}=G,depth=dist[start],deep=o.deep??3,K=o.paths??2,R=M.C.rng(5);M.hs(G);
 if(depth<1)return{depth,n,live:0,dull:0,counter:0};
 let live=0,dull=0,counter=0,steps=0;
 for(let k=0;k<K;k++){const path=[start],bar=[-1],on=new Uint8Array(n);on[start]=1;
  for(let s=start;dist[s]>0;){const gd=nb[s].filter(x=>dist[x[0]]===dist[s]-1),c=gd[R()*gd.length|0];if(G.h[c[0]]>G.h[s])counter++;s=c[0];on[s]=1;path.push(s);bar.push(c[1])}
  const d=new Int32Array(n).fill(-1),Q=path.slice();for(const v of path)d[v]=0;for(let h=0;h<Q.length;h++)for(const[t]of nb[Q[h]])if(d[t]<0){d[t]=d[Q[h]]+1;Q.push(t)}
  const comp=new Int32Array(n).fill(-1),far=[];
  for(let i=0;i<n;i++)if(!on[i]&&comp[i]<0){const c=far.length,S=[i];comp[i]=c;let mx=0;for(let h=0;h<S.length;h++){if(d[S[h]]>mx)mx=d[S[h]];for(const[u]of nb[S[h]])if(!on[u]&&comp[u]<0){comp[u]=c;S.push(u)}}far.push(mx)}
  let run=0,mr=0;for(let t=1;t<path.length-1;t++){steps++;const s=path[t];if(nb[s].some(([u,i])=>i!==bar[t]&&!on[u]&&dist[u]>=dist[s]&&far[comp[u]]>=deep)){live++;run=0}else if(++run>mr)mr=run}dull+=mr}
 return{depth,n,live:steps?live/steps:0,dull:dull/K,counter:counter/K}}
function score(p,g,b,o={}){const T=o.target??25,[lo,hi]=o.states??[4*T,10*T],L=o.live??.7,Du=o.dull??4,Cn=o.counter??(p.kind==='drawers'?3:.35*T);
 const q=measure(p,g,b,o);if(!(q.depth>0))return -60+b.max;
 return -1.2*Math.abs(T-q.depth)+12*Math.min(q.live,L)/L-.8*Math.max(0,q.dull-Du)+4*Math.min(q.counter,Cn)/Cn-20*Math.max(0,Math.log10(lo/q.n))-20*Math.max(0,Math.log10(q.n/hi))}
module.exports={score,measure};
