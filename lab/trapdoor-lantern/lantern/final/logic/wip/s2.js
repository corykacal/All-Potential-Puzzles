"use strict";
const G=require("./g2.js"),X=require("./exact.js");const {rng,pop,T}=G;
const TOOTH=[0,1,2,4,3,5,6];
const SPEC=[{n:"Easy",lo:8,hi:10,a:2,b:3,cap:1200,big:1200},{n:"Medium",lo:13,hi:16,a:2,b:5,cap:1200},{n:"Hard",lo:20,hi:24,a:3,b:8,cap:900},{n:"Expert",lo:28,hi:34,a:5,b:11,cap:700}];
const clone=h=>({solid:h.solid.slice(),teeth:h.teeth.map(t=>t.slice())});
function rand(ri){const h={solid:[0,0,0,0].map(()=>{let g;do g=1+ri(62);while(pop(g)<2||pop(g)>5);return g;}),teeth:[0,0,0,0].map(()=>[0,0,0].map(()=>TOOTH[ri(7)]))};fix(h);return h;}
// start pose must be legal: a tooth at height 0 may not sit over a solid site at the bar
function fix(h){for(let i=0;i<4;i++)for(let j=0;j<3;j++)if(h.solid[i]>>(2*j)&1)h.teeth[i][j]&=6;}
function mutate(h,r,ri){const B=clone(h);for(let c=1+ri(2);c--;){const i=ri(4),x=r();
  if(x<.3){const g=B.solid[i]^1<<ri(6);if(pop(g)>=1&&pop(g)<=5)B.solid[i]=g;}
  else if(x<.42){const g=B.solid[i],k=1+ri(5);B.solid[i]=(g<<k|g>>6-k)&63;}
  else if(x<.9)B.teeth[i][ri(3)]=TOOTH[ri(7)];
  else {const a=ri(4);[B.solid[i],B.solid[a]]=[B.solid[a],B.solid[i]];[B.teeth[i],B.teeth[a]]=[B.teeth[a],B.teeth[i]];}}
  fix(B);return B;}
let evals=0;
function judge1(h,sp,beam,bound){evals++;if(!G.walls(h))return {c:99};if(!G.build(sp.cap))return {c:60};
  const mid=(sp.lo+sp.hi)/8;let best={c:98};const d=[0,0,0,0],inc=[0,0,0,0];
  const miss=x=>x<sp.a?2*(sp.a-x):x>sp.b?(x-sp.b):0;
  function go(f,t0,c0){const Tf=T[f].slice();
    if(f===3){for(let o=0;o<6;o++){const x=Tf[o];if(x===255)continue;const a=x-t0;let c=c0+miss(a)+Math.max(0,sp.lo-x)+Math.max(0,x-sp.hi);if(c<best.c){d[3]=o;inc[3]=a;best={c,d:d.slice(),inc:inc.slice(),tot:x,size:G.size};}}return;}
    const q=[];for(let o=f?0:1;o<6;o++){const x=Tf[o];if(x===255)continue;const a=x-t0,m=miss(a);q.push([m+.01*Math.abs(a-mid),o,x,m]);}
    q.sort((a,b)=>a[0]-b[0]);
    for(let k=0;k<Math.min(beam[f],q.length);k++){const [,o,x,m]=q[k];if(c0+m>=best.c)break;d[f]=o;inc[f]=x-t0;G.stage(f+1,o);go(f+1,x,c0+m);if(best.c===0)return;}}
  go(0,0,0);return best;}
function climb(seed,lv,beam,budget,stale0,want){const sp=SPEC[lv],r=rng(seed*7919+lv),ri=n=>Math.floor(r()*n);let used=0;const out=[];
  while(used<budget){let A=rand(ri),a={c:1e9};for(let st=0;st<stale0&&used<budget;st++){used++;const B=a.c===1e9?A:mutate(A,r,ri),b=judge1(B,sp,beam);if(b.c<=a.c){if(b.c<a.c)st=0;A=B;a=b;if(a.c===0){out.push({h:clone(A),...a,used});if(out.length>=want)return out;break;}}}}
  return out;}
module.exports={SPEC,judge1,climb,rand,mutate,clone,fix,TOOTH};
if(require.main===module){const [lv,b0,b1,b2,budget,stale,from,to]=process.argv.slice(2).map(Number);
 let tt=0,fail=0;for(let s=from;s<=to;s++){evals=0;const t=process.hrtime.bigint();const o=climb(s,lv,[b0,b1,b2],budget,stale,1);const ms=Number(process.hrtime.bigint()-t)/1e6;tt+=ms;if(!o.length){fail++;console.log("s"+s,"FAIL",ms.toFixed(0)+"ms",evals);continue;}
  const x=o[0],mk=X.markers(x.d),q=X.solve(x.h,mk),w=X.spread(x.h,mk),tx=X.texture(x.h,q.path);
  console.log("s"+s,"inc",x.inc.join(","),"| hands",q.hands,"travel",q.travel,"ways",w.ways,"floor",w.mn.map((a,i)=>a+"-"+w.mx[i]).join(" "),"| size",x.size,"retr",tx.retr,"shut",tx.shut,"rev",tx.rev,"duet",tx.duet,"forced",tx.forced,"opt",(tx.opt.reduce((a,b)=>a+b)/tx.opt.length).toFixed(1),"share",tx.share.join(","),ms.toFixed(0)+"ms",evals);}
 console.log("mean ms",(tt/(to-from+1)).toFixed(0),"fails",fail);}
