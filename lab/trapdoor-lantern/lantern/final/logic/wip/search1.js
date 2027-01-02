"use strict";
const F=require("./fast.js");const {rng,pop,T,CNT}=F;
const TOOTH=[0,1,2,4,3,5,6];
function rim(ri){let g;do g=1+ri(62);while(pop(g)<2);return g;}
function rand(ri){return {solid:[0,0,0,0].map(()=>rim(ri)),teeth:[0,0,0,0].map(()=>[0,0,0].map(()=>TOOTH[ri(7)]))};}
function clone(h){return {solid:h.solid.slice(),teeth:h.teeth.map(t=>t.slice())};}
function mutate(h,r,ri){const B=clone(h);for(let c=1+ri(2);c--;){const i=ri(4),x=r();
  if(x<.3){const g=B.solid[i]^1<<ri(6);if(pop(g)>=1&&pop(g)<=5)B.solid[i]=g;}
  else if(x<.42){const g=B.solid[i],k=1+ri(5);B.solid[i]=(g<<k|g>>6-k)&63;}
  else if(x<.9)B.teeth[i][ri(3)]=TOOTH[ri(7)];
  else {const a=ri(4);[B.solid[i],B.solid[a]]=[B.solid[a],B.solid[i]];[B.teeth[i],B.teeth[a]]=[B.teeth[a],B.teeth[i]];}}return B;}
let evals=0,stages=0;
// beam over markers: returns best capped score
function evalHW(h,cap,min,beam){evals++;F.setWalls(h);if(F.HOT[0]&~F.Wall[0])return {v:-1};
  F.stage(0,0,255);stages++;const size=CNT[0];let best={v:-1,size};const d=[0,0,0,0],inc=[0,0,0,0];
  function go(f,t0,v){ // stage f computed, arrival at floor f = t0
    const c=[];for(let o=0;o<6;o++){const x=T[f][o];if(x===255)continue;const a=x-t0;if(f===0&&o===0)continue;c.push([Math.min(a,cap)-(a<min?2*(min-a):0)-(a>cap?.5*(a-cap):0),o,x]);}
    c.sort((a,b)=>b[0]-a[0]);
    if(!c.length){if(v>best.v)best={v,d:d.slice(0,f),inc:inc.slice(0,f),size};return;}
    if(f===3){const [a,o,x]=c[0];d[3]=o;inc[3]=x-t0;if(v+a>best.v)best={v:v+a,d:d.slice(),inc:inc.slice(),size,tot:x};return;}
    const keep=f?T[f].slice():null;
    for(let q=0;q<Math.min(beam[f],c.length);q++){const [a,o,x]=c[q];d[f]=o;inc[f]=x-t0;
      F.stage(f+1,o,250,f?d[f-1]:-1);stages++;go(f+1,x,v+a);}}
  go(0,0,0);return best;}
function climb(seed,cap,min,beam,budget,stale0){const r=rng(seed),ri=n=>Math.floor(r()*n);let top={v:-1};let used=0;
  while(used<budget){let A=rand(ri),a={v:-1};for(let st=0;st<stale0&&used<budget;st++){used++;const B=a.v<0?rand(ri):mutate(A,r,ri),b=evalHW(B,cap,min,beam);if(b.v>=a.v){if(b.v>a.v)st=0;A=B;a=b;if(a.v>top.v)top={...a,h:clone(A)};}}}
  return top;}
module.exports={evalHW,climb,rand,mutate,clone,rim};
if(require.main===module){
 const [cap,min,b0,b1,b2,budget,stale]=process.argv.slice(2).map(Number);
 for(let s=1;s<=8;s++){evals=stages=0;const t=Date.now();const x=climb(s,cap,min,[b0,b1,b2],budget,stale);console.log("seed",s,"score",x.v,"tot",x.tot,"inc",x.inc&&x.inc.join(","),"size",x.size,(Date.now()-t)+"ms","evals",evals,"stages",stages);}}
