"use strict";
const E=require("./g4.js"),G=require("./g2.js"),S2=require("./s2.js");const {rng}=G,{rand,mutate}=S2;
const SPEC=[
 {n:"Easy",lo:8,hi:10,a:2,b:4,cap:1000,r:2,use:0,retr:.1,rev:0,forced:2,shut:.4,one:.7,opts:2},
 {n:"Medium",lo:13,hi:16,a:2,b:6,cap:1000,r:2,use:1,retr:.1,rev:1,forced:2,shut:.4,one:.6,opts:2},
 {n:"Hard",lo:20,hi:24,a:3,b:9,cap:800,r:3,use:1,retr:.1,rev:1,forced:2,shut:.4,one:.6,opts:2},
 {n:"Expert",lo:28,hi:34,a:4,b:12,cap:600,r:3,use:2,retr:.1,rev:1,forced:2,shut:.4,one:.6,opts:2}];
function search(seed,lv,o){const sp={...SPEC[lv],...(o.sp||{})},r=rng(seed*7919+lv),ri=n=>Math.floor(r()*n);let used=0,best=null,rest=0;const beam=[2,1,1];
  while(used<o.budget){rest++;let A=rand(ri),a={c:1e9};
    for(let st=0;st<o.stale1&&used<o.budget&&a.c>0;st++){used++;const B=a.c===1e9?A:mutate(A,r,ri),b=E.tier1(B,sp,beam);if(b.c<=a.c){if(b.c<a.c)st=0;A=B;a=b;}}
    if(a.c>0)continue;
    let H=E.exact(A,a.d),P=E.prune(A,a.d,H,ri),z=E.tier2(P,a.d,sp);z.h=P;if(!best||z.c<best.c)best=z;
    for(let st=0;st<o.stale2&&used<o.budget&&z.c>0;st++){used++;const B=mutate(z.h,r,ri),b=E.tier1(B,sp,beam);if(b.c>0)continue;
      H=E.exact(B,b.d);P=E.prune(B,b.d,H,ri);const y=E.tier2(P,b.d,sp);if(y.c<=z.c){if(y.c<z.c)st=0;y.h=P;z=y;if(z.c<best.c)best=z;}}
    if(z.c===0)break;}
  return {...best,used,rest};}
module.exports={SPEC,search};
if(require.main===module){const [lv,from,to,budget,stale1,stale2]=process.argv.slice(2).map(Number);let ok=0,tt=0;const all=[];
 for(let s=from;s<=to;s++){for(const k in E.ST)E.ST[k]=0;const t=process.hrtime.bigint(),z=search(s,lv,{budget,stale1,stale2}),ms=Number(process.hrtime.bigint()-t)/1e6;tt+=ms;all.push(ms);if(!z.h){console.log("s"+s,"NONE",ms.toFixed(0));continue;}if(z.c===0)ok++;
  console.log("s"+s,"cost",z.c.toFixed(2),"hands",z.H,"clicks",z.clicks,"floors",z.R.mn.map((a,i)=>a+"-"+z.R.mx[i]).join(" "),"sep",z.sep,"| retr",z.x.retr,"rev",z.x.rev,"forced",z.x.forced,"shut",z.x.shut,"one",z.x.one,"opts",z.x.opts.toFixed(1),"share",z.x.share.join(","),"|",ms.toFixed(0)+"ms","used",z.used,"rest",z.rest,JSON.stringify(E.ST));}
 all.sort((a,b)=>a-b);console.log("ok",ok,"of",to-from+1,"mean",(tt/(to-from+1)).toFixed(0),"median",all[all.length>>1].toFixed(0),"max",all.at(-1).toFixed(0));}
