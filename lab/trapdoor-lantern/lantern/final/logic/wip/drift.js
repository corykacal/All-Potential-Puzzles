"use strict";
// Seeded neutral drift from a known good board: keep mutating, accept only boards that still meet every target.
const G=require("./g2.js"),E=require("./g4.js"),S9=require("./s9.js"),R=require("./rich.js"),S5=require("./s5.js"),S2=require("./s2.js");const {rng,pop}=G;
const bitdiff=(a,b)=>{let d=0;for(let i=0;i<4;i++){d+=pop(a.solid[i]^b.solid[i]);for(let j=0;j<3;j++)d+=pop(a.teeth[i][j]^b.teeth[i][j]);}return d;};
const TOOTH=[0,1,2,4,3,5,6];
function mut(h,r,ri){const B={solid:h.solid.slice(),teeth:h.teeth.map(t=>t.slice())};for(let c=1+ri(2);c--;){const i=ri(4),x=r();
  if(x<.3){const g=B.solid[i]^1<<ri(6),n=pop(g);if(n>=1&&n<=5)B.solid[i]=g;}else if(x<.42){const g=B.solid[i],k=1+ri(5);B.solid[i]=(g<<k|g>>6-k)&63;}else B.teeth[i][ri(3)]=TOOTH[ri(7)];}S2.fix(B);return B;}
function drift(core,lv,seed,budget,sp0={}){const sp={...S9.SPEC[lv],...sp0},r=rng(seed),ri=n=>Math.floor(r()*n);let A=core.h,want=core.mn,acc=0,pass=0,far=0,last=null;
  for(let k=0;k<budget;k++){const B=mut(A,r,ri),b=S9.evaluate(B,sp,want,[1,1,1,2],0,12);if(!b)continue;pass++;let P=B,ch=b.ch;if(b.start){P=R.rebase(B,b.start);const wc=(b.start/27)|0,g=i=>G.DIG[wc*4+i];ch=ch.map((o,f)=>((f<3?o-g(f)+g(f+1):o-g(3))+12)%6);}
    const y=S5.full(P,ch,sp,ri);if(y.c>0)continue;A=y.h;want=y.R.mn;acc++;last=y;far=bitdiff(A,core.h);}
  return {acc,pass,far,last,A};}
module.exports={drift,bitdiff,mut};
if(require.main===module){const fs=require("fs"),lv=+process.argv[2],P=fs.readFileSync(process.argv[3],"utf8").trim().split("\n").map(JSON.parse),budget=+process.argv[4];
  for(let k=0;k<Math.min(+process.argv[5]||8,P.length);k++){const t=Date.now(),z=drift(P[k*3%P.length],lv,k+1,budget);console.log("core",k,"passed",z.pass,"accepted",z.acc,"bits moved",z.far,z.last?"hands "+z.last.H+" floors "+z.last.R.mn.join()+" was "+P[k*3%P.length].mn.join():"",(Date.now()-t)+"ms");}}
