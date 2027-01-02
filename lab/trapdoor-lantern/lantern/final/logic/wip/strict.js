"use strict";
// Strict difference between two boards: toggled tooth and rim sites, smallest over bar order, mirror, whole-lantern turn
// AND over every separate turn of each wheel (so the same hardware with another start pose or other markers counts as 0).
const pop=x=>{let c=0;while(x){x&=x-1;c++;}return c;};const ROT=(g,k)=>(g<<k|g>>6-k)&63,REV=g=>{let s=0;for(let q=0;q<6;q++)if(g>>q&1)s|=1<<(6-q)%6;return s;};
const RD=new Uint8Array(4096);for(let a=0;a<64;a++)for(let b=0;b<64;b++){let m=9;for(let k=0;k<6;k++)m=Math.min(m,pop(a^ROT(b,k)));RD[a*64+b]=m;}
const PERM=[[0,1,2],[1,2,0],[2,0,1],[0,2,1],[2,1,0],[1,0,2]];
const T=(h,i,p)=>h.teeth[i][p[0]]|h.teeth[i][p[1]]<<3|h.teeth[i][p[2]]<<6;
function pack(h){return PERM.map((p,k)=>({g:h.solid.map(x=>k<3?x:REV(x)),t:[0,1,2,3].map(i=>T(h,i,p))}));}
function dist(A,B){let m=99;const a=A[0];for(const b of B){let d=0;for(let i=0;i<4&&d<m;i++)d+=pop(a.t[i]^b.t[i])+RD[a.g[i]*64+b.g[i]];if(d<m)m=d;}return m;}
// Shape of a solution: how many moves each part makes on each floor (order inside a floor is often free). Smallest over bar order.
function shape(mv,per){const m=new Uint8Array(28);let k=0;for(let f=0;f<4;f++)for(let n=per[f];n--;k++)m[f*7+mv[k]]++;return m;}
function sdist(a,b){let best=99;for(const p of PERM){let d=0;for(let f=0;f<4;f++){for(let i=0;i<4;i++)d+=Math.abs(a[f*7+i]-b[f*7+i]);for(let j=0;j<3;j++)d+=Math.abs(a[f*7+4+j]-b[f*7+4+p[j]]);}if(d<best)best=d;}return best;}
// the same from a path of [state, floor] pairs
function shapeOf(path){const m=new Uint8Array(28);for(let q=0;q+1<path.length;q++){const s=path[q][0],t=path[q+1][0],b=s%27,c=(s-b)/27,b2=t%27,c2=(t-b2)/27;let p=0;if(b!==b2){for(let j=0,x=b,y=b2;j<3;j++,x=x/3|0,y=y/3|0)if(x%3!==y%3)p=4+j;}else for(let i=0,x=c,y=c2;i<4;i++,x=x/6|0,y=y/6|0)if(x%6!==y%6)p=i;m[path[q][1]*7+p]++;}return m;}
function novelty(path,Z,ms){if(!Z||!Z.length)return 0;const a=shapeOf(path);let m=ms;for(const b of Z){let w=0;for(let f=0;f<28&&w<m;f+=7)for(let i=0;i<4;i++)w+=Math.abs(a[f+i]-b[f+i]);if(w>=m)continue;
  for(const p of PERM){let d=w;for(let f=0;f<28;f+=7)for(let j=0;j<3;j++)d+=Math.abs(a[f+4+j]-b[f+4+p[j]]);if(d<m)m=d;}if(!m)break;}return ms-m;}
module.exports={pack,dist,shape,sdist,shapeOf,novelty};
if(require.main===module){const fs=require("fs"),R=fs.readFileSync(process.argv[2],"utf8").trim().split("\n").map(JSON.parse),P=R.map(x=>pack(x.h)),D=[];
  const S=R.map(x=>x.x?shape(x.x.mv,x.x.per):shape(x.mv,x.mn)),sn=S.map((a,i)=>Math.min(...S.map((b,j)=>i===j?99:sdist(a,b)))).sort((a,b)=>a-b),reps=[];for(const a of S)if(!reps.some(b=>sdist(a,b)<4))reps.push(a);console.log("solution shapes: nearest neighbour min/med/max",sn[0],sn[sn.length>>1],sn.at(-1),"same shape as another",sn.filter(x=>!x).length,"groups at least 4 apart",reps.length);const near=P.map(()=>99);for(let a=0;a<P.length;a++)for(let b=0;b<a;b++){const d=dist(P[a],P[b]);D.push(d);near[a]=Math.min(near[a],d);near[b]=Math.min(near[b],d);}
  D.sort((a,b)=>a-b);near.sort((a,b)=>a-b);console.log("boards",P.length,"same hardware pairs",D.filter(x=>!x).length,"pair distance min/med",D[0],D[D.length>>1],"nearest neighbour min/med/max",near[0],near[near.length>>1],near.at(-1));}
