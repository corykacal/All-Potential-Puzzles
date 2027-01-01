'use strict';const C=require('../prototype/core.js');const M=exports;M.C=C;
M.load=f=>{const p=JSON.parse(require('fs').readFileSync(f));return p};
// explicit graph over states reachable from home. nb[i] = [[target,bar],...]
M.graph=(p,g,b)=>{g=g||C.compile(p);const h=C.enc(g,p.home);b=b||C.bfs(g,[h]);const id=new Int32Array(g.N).fill(-1),n=b.count;for(let q=0;q<n;q++)id[b.Q[q]]=q;
 const nb=[],pos=[];for(let q=0;q<n;q++){const s=b.Q[q],L=[],d=C.dec(g,s);pos.push(d);for(let i=0;i<g.n;i++)for(const e of[-1,1])for(let u=d[i]+e,k=s+e*g.pw[i];u>=0&&u<g.m&&g.ok[k];u+=e,k+=e*g.pw[i])L.push([id[k],i]);nb.push(L)}
 const D=p.kind==='drawers',gb=p.nx+(p.gem??p.ny-1);
 const win=pos.map((d,i)=>D?d[gb]===p.m-1:i===0);let start;if(D)start=0;else start=n-1;
 return{p,g,n,nb,pos,win,start,D,gb,dist:M.bfs(nb,win.map((w,i)=>w?i:-1).filter(i=>i>=0)).d}};
M.bfs=(nb,src,block)=>{const d=new Int32Array(nb.length).fill(-1),Q=[...src];for(const s of src)d[s]=0;for(let h=0;h<Q.length;h++)for(const[t]of nb[Q[h]])if(d[t]<0&&!(block&&block[t])){d[t]=d[Q[h]]+1;Q.push(t)}return{d,Q}};
// statistics averaged over random shortest solutions
M.stats=(G,R=C.rng(5),K=20)=>{const{nb,dist,start,win,n}=G,depth=dist[start];let forced=0,steps=0,opt=0,good=0,bits=0,wrong=0,trap=[],big=0,away=0;
 for(let k=0;k<K;k++){let s=start,last=-1;const on=new Uint8Array(n),path=[s];on[s]=1;while(dist[s]>0){
   const o=nb[s].filter(x=>x[1]!==last),gd=nb[s].filter(x=>dist[x[0]]===dist[s]-1);
   if(last>=0){steps++;if(o.length<2)forced++;opt+=o.length;good+=gd.length;bits+=Math.log2(o.length||1)}
   const c=gd[R()*gd.length|0];if(M.h(G,c[0])>M.h(G,s))away++;last=c[1];s=c[0];on[s]=1;path.push(s)}
  // side regions: components after deleting solution states
  const seen=new Uint8Array(n);for(const v of path)for(const[t]of nb[v])if(!on[t]&&!seen[t]){const Q=[t];seen[t]=1;for(let h=0;h<Q.length;h++)for(const[u]of nb[Q[h]])if(!on[u]&&!seen[u]){seen[u]=1;Q.push(u)}trap.push(Q.length);big=Math.max(big,Q.length)}}
 let dead=0,bp=0,br=0;for(let i=0;i<n;i++){const bars=new Set(nb[i].map(x=>x[1])).size;if(bars<2)dead++;if(bars>2)bp++;br+=nb[i].length}
 trap.sort((a,b)=>a-b);
 return{depth,n,forced:forced/steps,opt:opt/steps,good:good/steps,bits:bits/K,dead:dead/n,bp:bp/n,br:br/n,wins:win.filter(x=>x).length,side:trap.length/K,sideMed:trap[trap.length>>1],sideMax:big,away:away/K/depth,counter:away/K}};
M.h=(G,s)=>{if(G.h)return G.h[s];return M.hs(G)[s]};
M.hs=G=>G.h=G.pos.map(d=>G.D?G.p.m-1-d[G.gb]:d.reduce((a,v,i)=>a+Math.abs(v-G.p.home[i]),0));
// simulated person: remembers `mem` recent states, looks L pushes ahead (L random 2..3), scores a line by best visible distance reached, noise.
M.human=(G,R,o={})=>{const mem=o.mem??10,noise=o.noise??1,cap=o.cap??3000,win=o.win||G.win,h=o.h||M.hs(G),nb=G.nb,penal=o.pen??3;let s=o.start??G.start,last=-1,t=0;const rec=[s];
 const stamp=new Map([[s,1]]);
 const look=(v,lb,L)=>{if(win[v])return -5;let b=h[v]+(stamp.get(v)?penal:0);if(L)for(const[u,i]of nb[v])if(i!==lb){const x=look(u,i,L-1)+.3;if(x<b)b=x}return b};
 while(!win[s]&&t<cap){const L=(R()<.5?2:3)-1;let b=1e9,c=null;const al=nb[s].filter(x=>x[1]!==last);const ops=al.length?al:nb[s];
  for(const x of ops){const q=look(x[0],x[1],L)+(stamp.get(x[0])?penal:0)+noise*Math.log(-Math.log(R()+1e-12)+1e-12);if(q<b){b=q;c=x}}
  s=c[0];last=c[1];t++;rec.push(s);stamp.set(s,(stamp.get(s)||0)+1);if(rec.length>mem){const z=rec.shift(),k=stamp.get(z)-1;k?stamp.set(z,k):stamp.delete(z)}}
 return win[s]?t:cap};
M.rand=(G,R,cap=5000)=>{let s=G.start,l=-1,t=0;while(!G.win[s]&&t<cap){const a=G.nb[s].filter(x=>x[1]!==l),o=a.length?a:G.nb[s],c=o[R()*o.length|0];s=c[0];l=c[1];t++}return G.win[s]?t:cap};
M.q=(a,ps=[.1,.5,.9])=>{a=[...a].sort((x,y)=>x-y);return ps.map(p=>a[Math.min(a.length-1,p*a.length|0)])};
M.effort=(G,N=200,o,seed=9)=>{const R=C.rng(seed),a=[];for(let i=0;i<N;i++)a.push(M.human(G,R,o));return a};
