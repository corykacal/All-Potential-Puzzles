"use strict";
// Start each round from a known good board with a large part knocked out, then climb back. Compare success rate and distance moved.
const G=require("./g2.js"),S9=require("./s9.js"),R=require("./rich.js"),S5=require("./s5.js"),S2=require("./s2.js"),X=require("./strict.js");const {rng,pop}=G;const TOOTH=[0,1,2,4,3,5,6];
const bitdiff=(a,b)=>{let d=0;for(let i=0;i<4;i++){d+=pop(a.solid[i]^b.solid[i]);for(let j=0;j<3;j++)d+=pop(a.teeth[i][j]^b.teeth[i][j]);}return d;};
const cp=h=>({solid:h.solid.slice(),teeth:h.teeth.map(t=>t.slice())});
function mut(h,r,ri){const B=cp(h);for(let c=1+ri(2);c--;){const i=ri(4),x=r();
  if(x<.3){const g=B.solid[i]^1<<ri(6),n=pop(g);if(n>=1&&n<=5)B.solid[i]=g;}else if(x<.42){const g=B.solid[i],k=1+ri(5);B.solid[i]=(g<<k|g>>6-k)&63;}else B.teeth[i][ri(3)]=TOOTH[ri(7)];}S2.fix(B);return B;}
// modes: 0 from scratch, 1 kick of n crossings/rims, 2 one whole wheel replaced, 3 wheels taken from two boards
function start(P,mode,n,r,ri){const a=P[ri(P.length)],B=cp(a.h);
  if(mode===0)return {h:S2.rand(ri),mn:a.mn};
  if(mode===1)for(let k=0;k<n;k++){const i=ri(4);if(r()<.25){let g;do g=1+ri(62);while(pop(g)<2||pop(g)>5);B.solid[i]=g;}else B.teeth[i][ri(3)]=TOOTH[ri(7)];}
  if(mode===2)for(let k=0;k<n;k++){const i=ri(4);let g;do g=1+ri(62);while(pop(g)<2||pop(g)>5);B.solid[i]=g;for(let j=0;j<3;j++)B.teeth[i][j]=TOOTH[ri(7)];}
  if(mode===3){const b=P[ri(P.length)].h,m=1+ri(14);for(let i=0;i<4;i++)if(m>>i&1){B.solid[i]=b.solid[i];B.teeth[i]=b.teeth[i].slice();}}
  S2.fix(B);return {h:B,mn:a.mn,from:a};}
function run(P,lv,seed,o){const sp={...S9.SPEC[lv],...(o.sp||{})},r=rng(seed*7919+lv),ri=n=>Math.floor(r()*n);let used=0,rest=0;
  while(used<o.budget){rest++;const q=start(P,o.mode,o.n,r,ri);let A=q.h,a={c:98},want=q.mn;
    for(let st=0;st<o.stale&&used<o.budget;st++){used++;const B=a.c>=98?(st?start(P,o.mode,o.n,r,ri).h:A):mut(A,r,ri),b=S9.evaluate(B,sp,want,o.beam,a.c+(a.c>=20?o.heat1:o.heat2)*r()*r(),o.leaves);if(!b)continue;if(b.c<a.c)st=0;
      if(b.start){A=R.rebase(B,b.start);const wc=(b.start/27)|0,g=i=>G.DIG[wc*4+i];b.ch=b.ch.map((o,f)=>((f<3?o-g(f)+g(f+1):o-g(3))+12)%6);}else A=B;a=b;
      if(a.c<=0){const y=S5.full(A,a.ch,sp,ri);if(y.c===0&&!(sp.avoid&&X.novelty(y.p0||[],[],4))&&!(sp.avoid&&sp.avoid.some(q=>X.sdist(X.shape(y.x.mv,y.x.per),q)<(sp.ms||4))))return {...y,ch:a.ch,used,rest,from:q.from};A=y.h;a={c:Math.max(.01,y.c||1),ch:a.ch};}}}
  return {used,rest};}
module.exports={run,bitdiff,start,mut,cp};
if(require.main===module){const fs=require("fs"),lv=+process.argv[2],P=fs.readFileSync(process.argv[3],"utf8").trim().split("\n").map(JSON.parse),secs=+process.argv[4],o=JSON.parse(process.argv[5]);
  let hit=0,t0=Date.now(),s=0,ev=0;const ds=[];while(Date.now()-t0<secs*1000){const z=run(P,lv,++s,o);ev+=z.used;if(z.h){hit++;ds.push(Math.min(...P.map(x=>bitdiff(x.h,z.h))));}}
  const T=(Date.now()-t0)/1000;ds.sort((a,b)=>a-b);console.log(JSON.stringify(o),"seeds",s,"hit",hit,"rate/s",(hit/T).toFixed(2),"evals/s",(ev/T).toFixed(0),"nearest pool board (bits) min/med/max",ds[0],ds[ds.length>>1],ds.at(-1));}
