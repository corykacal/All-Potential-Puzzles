"use strict";
// Tier 1 with "however you arrive" separation r between consecutive drops.
const G=require("./g2.js"),X=require("./exact.js"),S2=require("./s2.js");const {rng,T,offs,adj,adjAt}=G;const {rand,mutate,clone}=S2;
const SPEC=[{n:"Easy",lo:8,hi:10,a:2,b:3,cap:1000,r:2},{n:"Medium",lo:13,hi:16,a:2,b:5,cap:1000,r:2},{n:"Hard",lo:20,hi:24,a:3,b:8,cap:800,r:3},{n:"Expert",lo:28,hi:34,a:5,b:11,cap:600,r:4}];
let evals=0,M0=new Int32Array(G.CAP),M1=new Int32Array(G.CAP);const near=[new Uint8Array(6),new Uint8Array(6),new Uint8Array(6)];
function nearTable(r){const n=G.size;let A=M0,B=M1;for(let k=0;k<n;k++)A[k]=1<<offs[k*4+1]|64<<offs[k*4+2]|4096<<offs[k*4+3];
  for(let d=1;d<r;d++){for(let k=0;k<n;k++){let m=A[k];for(let e=adjAt[k],z=adjAt[k+1];e<z;e++)m|=A[adj[e]];B[k]=m;}[A,B]=[B,A];}
  for(let f=0;f<3;f++)near[f].fill(0);for(let k=0;k<n;k++){const m=A[k];near[0][offs[k*4]]|=m&63;near[1][offs[k*4+1]]|=m>>6&63;near[2][offs[k*4+2]]|=m>>12;}}
function judge1(h,sp,beam){evals++;if(!G.walls(h))return {c:99};if(!G.build(sp.cap))return {c:60};nearTable(sp.r);
  const mid=(sp.lo+sp.hi)/8;let best={c:98};const d=[0,0,0,0],inc=[0,0,0,0];
  const miss=x=>x<sp.a?2*(sp.a-x):x>sp.b?(x-sp.b):0;
  function go(f,t0,c0){const Tf=T[f].slice(),ban=f?near[f-1][d[f-1]]:1;
    if(f===3){for(let o=0;o<6;o++){const x=Tf[o];if(x===255)continue;const a=x-t0;let c=c0+miss(a)+(ban>>o&1?3:0)+Math.max(0,sp.lo-x)+Math.max(0,x-sp.hi);if(c<best.c){d[3]=o;inc[3]=a;best={c,d:d.slice(),inc:inc.slice(),tot:x,size:G.size};}}return;}
    const q=[];for(let o=f?0:1;o<6;o++){const x=Tf[o];if(x===255)continue;const a=x-t0,m=miss(a)+(f&&ban>>o&1?3:0);q.push([m+.01*Math.abs(a-mid),o,x,m]);}
    q.sort((a,b)=>a[0]-b[0]);
    for(let k=0;k<Math.min(beam[f],q.length);k++){const [,o,x,m]=q[k];if(c0+m>=best.c)break;d[f]=o;inc[f]=x-t0;G.stage(f+1,o);go(f+1,x,c0+m);if(best.c===0)return;}}
  go(0,0,0);return best;}
function climb(seed,lv,beam,budget,stale0,want,SP=SPEC){const sp=SP[lv],r=rng(seed*7919+lv),ri=n=>Math.floor(r()*n);let used=0;const out=[];
  while(used<budget){let A=rand(ri),a={c:1e9};for(let st=0;st<stale0&&used<budget;st++){used++;const B=a.c===1e9?A:mutate(A,r,ri),b=judge1(B,sp,beam);if(b.c<=a.c){if(b.c<a.c)st=0;A=B;a=b;if(a.c===0){out.push({h:clone(A),...a,used});if(out.length>=want)return out;break;}}}}
  return out;}
module.exports={SPEC,judge1,climb,near,nearTable};
if(require.main===module){const [lv,b0,b1,b2,budget,stale,from,to]=process.argv.slice(2).map(Number);
 let tt=0,fail=0;for(let s=from;s<=to;s++){evals=0;const t=process.hrtime.bigint();const o=climb(s,lv,[b0,b1,b2],budget,stale,1);const ms=Number(process.hrtime.bigint()-t)/1e6;tt+=ms;if(!o.length){fail++;console.log("s"+s,"FAIL",ms.toFixed(0)+"ms",evals);continue;}
  const x=o[0],mk=X.markers(x.d),q=X.solve(x.h,mk),w=X.spread(x.h,mk),tx=X.texture(x.h,q.path);
  console.log("s"+s,"inc",x.inc.join(","),"| hands",q.hands,"travel",q.travel,"ways",w.ways,"floor",w.mn.map((a,i)=>a+"-"+w.mx[i]).join(" "),"| size",x.size,"retr",tx.retr,"shut",tx.shut,"rev",tx.rev,"duet",tx.duet,"forced",tx.forced,"opt",(tx.opt.reduce((a,b)=>a+b)/tx.opt.length).toFixed(1),"share",tx.share.join(","),ms.toFixed(0)+"ms",evals);}
 console.log("mean ms",(tt/(to-from+1)).toFixed(0),"fails",fail);}
