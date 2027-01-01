'use strict';
// Crossed bars. X bars carry maze windows, Y bars carry pins. rule[i*ny+j] is null (no pin) or Uint8Array(m*m), 1 = pin may stand there.
function rng(s){return()=>{s|=0;s=s+0x6D2B79F5|0;let t=Math.imul(s^s>>>15,1|s);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
// Every wall must hang from the window frame, or it would print as a loose island.
function anchored(r,m){const s=new Uint8Array(m*m),q=[];for(let x=0;x<m;x++)for(let y=0;y<m;y++)if(!r[x*m+y]&&(x==0||y==0||x==m-1||y==m-1)){s[x*m+y]=1;q.push([x,y])}
 while(q.length){const[x,y]=q.pop();for(let a=-1;a<2;a++)for(let b=-1;b<2;b++){const X=x+a,Y=y+b;if(X<0||Y<0||X>=m||Y>=m)continue;const k=X*m+Y;if(!r[k]&&!s[k]){s[k]=1;q.push([X,Y])}}}
 for(let k=0;k<m*m;k++)if(!r[k]&&!s[k])return false;return true}
function compile(p){const n=p.nx+p.ny,m=p.m,N=m**n,pw=Array.from({length:n},(_,i)=>m**i),ok=new Uint8Array(N).fill(1),d=new Uint8Array(n);
 for(let s=0;s<N;s++){for(let i=0;i<n;i++)d[i]=Math.floor(s/pw[i])%m;
  for(let i=0;ok[s]&&i<p.nx;i++)for(let j=0;j<p.ny;j++){const r=p.rule[i*p.ny+j];if(r&&!r[d[i]*m+d[p.nx+j]]){ok[s]=0;break}}}
 return{n,m,N,pw,ok}}
// One move is one push of one bar, any distance.
function bfs(g,src){const D=new Int16Array(g.N).fill(-1),P=new Int32Array(g.N).fill(-1),Q=new Int32Array(g.N);let h=0,t=0;for(const s of src)if(g.ok[s]&&D[s]<0){D[s]=0;Q[t++]=s}
 while(h<t){const s=Q[h++];for(let i=0;i<g.n;i++){const v=Math.floor(s/g.pw[i])%g.m;for(const e of[-1,1])for(let u=v+e,k=s+e*g.pw[i];u>=0&&u<g.m&&g.ok[k];u+=e,k+=e*g.pw[i])if(D[k]<0){D[k]=D[s]+1;P[k]=s;Q[t++]=k}}}
 return{D,P,Q,count:t,last:Q[t-1],max:t?D[Q[t-1]]:-1}}
const enc=(g,a)=>a.reduce((s,v,i)=>s+v*g.pw[i],0),dec=(g,s)=>g.pw.map(w=>Math.floor(s/w)%g.m);
module.exports={rng,anchored,compile,bfs,enc,dec};
if(typeof window!=='undefined')window.CrossCore=module.exports;
