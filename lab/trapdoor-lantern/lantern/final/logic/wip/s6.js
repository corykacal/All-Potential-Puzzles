"use strict";
const E=require("./g4.js"),G=require("./g2.js"),S2=require("./s2.js"),DL=require("./del.js"),R=require("./rich.js"),{tier1}=require("./t1.js"),S5=require("./s5.js");const {rng}=G,{rand,mutate}=S2,{pre,full}=S5;
const SPEC=[
 {n:"Easy",lo:8,hi:10,a:2,b:4,cap:400,r:2,use:0,retr:.1,rev:2,forced:2,shut:.4,one:.7,opts:2},
 {n:"Medium",lo:13,hi:16,a:2,b:6,cap:300,r:2,use:1,retr:.1,rev:1,forced:2,shut:.4,one:.6,opts:2},
 {n:"Hard",lo:20,hi:24,a:3,b:9,cap:300,r:3,use:1,retr:.1,rev:1,forced:2,shut:.4,one:.6,opts:2},
 {n:"Expert",lo:28,hi:34,a:4,b:12,cap:300,r:3,use:2,retr:.1,rev:1,forced:2,shut:.4,one:.6,opts:2}];
const ST={t1:0,first:0,loc:0,pre:0,prune:0};
function wish(sp,ri){const want=[0,0,0,0];for(let q=0;q<60;q++){const tot=sp.lo+ri(sp.hi-sp.lo+1),m=Math.floor(.4*tot);let left=tot;for(let f=0;f<3;f++){want[f]=sp.a+ri(m-sp.a+1);left-=want[f];}want[3]=left;if(left>=sp.a&&left<=m)break;}return want;}
function search(seed,lv,o){const sp={...SPEC[lv],...(o.sp||{})},r=rng(seed*7919+lv),ri=n=>Math.floor(r()*n);let used=0,best=null,rest=0,log=[];const beam=[2,1,1];
  while(used<o.budget){rest++;let A=null,a={c:98};const want=wish(sp,ri);
    for(let st=0;st<o.stale1&&used<o.budget&&a.c>0;st++){used++;ST.t1++;const B=a.c>=98?rand(ri):mutate(A,r,ri),lim=a.c+o.heat1*r()*r(),b=tier1(B,sp,want,beam,lim);if(b.c<=lim){if(b.c<a.c)st=0;A=B;a=b;}}
    if(a.c>0)continue;ST.first++;
    G.walls(A);G.build(2400);const starts=[];for(let k=0;k<G.size;k++)if(G.node[k]%27===0)starts.push(G.node[k]);
    let list=[];for(const s of starts){const h=R.rebase(A,s);for(const x of R.chains(h,sp)){list.push(pre(h,x.d,sp));used+=3;}}
    list.sort((a,b)=>a.c-b.c);let z=null;for(const x of list.slice(0,o.top)){const y=full(x.h,x.d,sp,ri);used+=10;if(!z||y.c<z.c)z=y;if(z.c===0)break;}
    if(!z)continue;if(!best||z.c<best.c)best=z;const c0=z.c;
    for(let st=0;st<o.stale2&&used<o.budget&&z.c>0;st++){used++;ST.loc++;const B=mutate(z.h,r,ri),b=tier1(B,sp,z.R.mn,beam,0);if(b.c>0)continue;used+=3;
      const x=pre(B,b.d,sp),lim=z.c+o.heat2*r()*r();if(x.c>lim)continue;used+=10;const y=full(B,b.d,sp,ri);if(y.c<=lim){if(y.c<z.c)st=0;z=y;if(z.c<best.c)best=z;}}
    log.push(c0.toFixed(1)+">"+z.c.toFixed(1));
    if(z.c===0)break;}
  return {...best,used,rest,log};}
module.exports={SPEC,search,ST};
if(require.main===module){const [lv,from,to,budget,stale1,stale2,top,heat1,heat2]=process.argv.slice(2).map(Number);let ok=0,tt=0;const all=[],quiet=process.argv[11];
 for(let s=from;s<=to;s++){for(const k in ST)ST[k]=0;const t=process.hrtime.bigint(),z=search(s,lv,{budget,stale1,stale2,top,heat1,heat2}),ms=Number(process.hrtime.bigint()-t)/1e6;tt+=ms;all.push(ms);if(!z.h){if(!quiet)console.log("s"+s,"NONE",ms.toFixed(0));continue;}if(z.c===0)ok++;
  if(!quiet)console.log("s"+s,"cost",z.c.toFixed(2),"hands",z.H,"clicks",z.clicks,"floors",z.R.mn.map((a,i)=>a+"-"+z.R.mx[i]).join(" "),"sep",z.sep,"| retr",z.x.retr,"rev",z.x.rev,"forced",z.x.forced,"shut",z.x.shut,"one",z.x.one,"opts",z.x.opts.toFixed(1),"share",z.x.share.join(","),"|",ms.toFixed(0)+"ms","used",z.used,"rest",z.rest,z.log.join(" "));}
 all.sort((a,b)=>a-b);console.log(SPEC[lv].n,process.argv.slice(5,11).join(" "),"ok",ok,"of",to-from+1,"mean",(tt/(to-from+1)).toFixed(0),"median",all[all.length>>1].toFixed(0),"max",all.at(-1).toFixed(0));}
