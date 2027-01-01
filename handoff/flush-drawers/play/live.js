// "live" = a wrong push that opens side country at least `deep` pushes deep (or loops back), so it can't be dismissed at a glance
const M=require('./lib.js');
module.exports=(G,R=M.C.rng(5),K=5,deep=3)=>{const{nb,dist,start,n}=G;let live=0,steps=0,run=0,maxrun=0,sumrun=0;
 for(let k=0;k<K;k++){let s=start;const path=[s],on=new Uint8Array(n);on[s]=1;const bar=[-1];while(dist[s]>0){const gd=nb[s].filter(x=>dist[x[0]]===dist[s]-1),c=gd[R()*gd.length|0];s=c[0];bar.push(c[1]);on[s]=1;path.push(s)}
  const comp=new Int32Array(n).fill(-1),size=[];const dp=new Int32Array(n).fill(0);// depth of side country measured from the whole path
  {const Q=[...path];const d=new Int32Array(n).fill(-1);for(const v of path)d[v]=0;for(let h=0;h<Q.length;h++)for(const[t]of nb[Q[h]])if(d[t]<0){d[t]=d[Q[h]]+1;Q.push(t)}
   for(let i=0;i<n;i++)if(!on[i]&&comp[i]<0){const c=size.length,S=[i];comp[i]=c;let mx=0;for(let h=0;h<S.length;h++){mx=Math.max(mx,d[S[h]]);for(const[u]of nb[S[h]])if(!on[u]&&comp[u]<0){comp[u]=c;S.push(u)}}size.push(mx)}}
  run=0;let mr=0;for(let t=1;t<path.length-1;t++){steps++;const s=path[t];if(nb[s].some(([u,i])=>i!==bar[t]&&!on[u]&&dist[u]>=dist[s]&&size[comp[u]]>=deep)){live++;run=0}else mr=Math.max(mr,++run)}sumrun+=mr}
 // states every solution must pass
 let must=0;const lay={};const fs=M.bfs(nb,[start]).d;for(let i=0;i<n;i++)if(fs[i]>=0){const b=new Uint8Array(n);if(i===start||G.win[i])continue;b[i]=1;if(M.onPath&&!M.onPath[i])continue;if(fs[i]+dist[i]!==dist[start])continue;const d=M.bfs(nb,[start],b).d;let hit=false;for(let j=0;j<n;j++)if(G.win[j]&&d[j]>=0){hit=true;break}if(!hit)must++}
 return{live:live/steps,dull:sumrun/K,must:must/Math.max(1,dist[start]-1)}};
