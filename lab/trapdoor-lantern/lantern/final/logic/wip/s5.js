"use strict";
const E=require("./g4.js"),G=require("./g2.js"),S2=require("./s2.js"),DL=require("./del.js"),R=require("./rich.js");const {rng,T}=G,{rand,mutate}=S2;
const SPEC=[
 {n:"Easy",lo:8,hi:10,a:2,b:4,cap:1000,r:2,use:1,retr:.1,rev:2,forced:2,shut:.4,one:.7,opts:2},
 {n:"Medium",lo:13,hi:16,a:2,b:6,cap:1000,r:2,use:1,retr:.1,rev:1,forced:2,shut:.4,one:.6,opts:2},
 {n:"Hard",lo:20,hi:24,a:3,b:9,cap:800,r:3,use:1,retr:.1,rev:1,forced:2,shut:.4,one:.6,opts:2},
 {n:"Expert",lo:28,hi:34,a:4,b:12,cap:600,r:3,use:2,retr:.1,rev:1,forced:2,shut:.4,one:.6,opts:2}];
const ST={t1:0,pre:0,prune:0,scan:0};
const over=(x,m)=>Math.max(0,x-m);
function tier1(h,sp,want,beam){ST.t1++;if(!G.walls(h))return {c:99};if(!G.build(sp.cap))return {c:60};E.nearTable(sp.r);
  let best={c:98};const d=[0,0,0,0],inc=[0,0,0,0];
  const miss=x=>x<sp.a?2*(sp.a-x):x>sp.b?(x-sp.b):0;
  function go(f,t0,c0){const Tf=T[f].slice(),ban=f?E.near[f-1][d[f-1]]:1;
    if(f===3){for(let o=0;o<6;o++){const x=Tf[o];if(x===255)continue;const a=x-t0,c=c0+miss(a)+(ban>>o&1?3:0)+Math.max(0,sp.lo-x)+Math.max(0,x-sp.hi)+(x-t0===want[3]?0:.001);if(c<best.c){d[3]=o;inc[3]=a;best={c,d:d.slice(),inc:inc.slice(),tot:x,size:G.size};}}return;}
    const q=[];for(let o=f?0:1;o<6;o++){const x=Tf[o];if(x===255)continue;const a=x-t0,m=miss(a)+(f&&ban>>o&1?3:0);q.push([m+.01*Math.abs(a-want[f]),o,x,m]);}
    q.sort((a,b)=>a[0]-b[0]);
    for(let k=0;k<Math.min(beam[f],q.length);k++){const [,o,x,m]=q[k];if(c0+m>=best.c)break;d[f]=o;inc[f]=x-t0;G.stage(f+1,o);go(f+1,x,c0+m);if(best.c<.01)return;}}
  go(0,0,0);if(best.c<.01)best.c=0;return best;}
function pre(h,d,sp){ST.pre++;const H=E.exact(h,d),p=E.path(),F=E.floorRange(H),x=E.texture(p);let c=4*over(sp.lo,H)+4*over(H,sp.hi);
  for(let f=0;f<4;f++)c+=2*over(sp.a,F.mn[f])+1.5*over(F.mx[f],Math.floor(.4*H));
  for(let q=0;q<7;q++)c+=over(sp.use,x.share[q]);
  c+=12*over(x.retr/H,sp.retr)+over(x.rev,sp.rev)+6*over(x.shut/H,sp.shut)+5*over(x.one/H,sp.one);
  return {c,H,R:F,x,d,h,clicks:E.exact.clicks,p};}
function full(h,d,sp,ri){const H=E.exact(h,d);ST.prune++;const P=DL.prune(h,d,H,ri),y=pre(P,d,sp);const sep=E.broken(P,d,sp);y.sep=sep;y.c+=3*sep+.6*over(y.x.forced,sp.forced)+over(sp.opts,y.x.opts);
  for(let j=0;j<3;j++)if(!P.teeth.some(t=>t[j]))y.c+=3;for(let i=0;i<4;i++)if(!P.solid[i]||P.teeth[i].every(t=>!t))y.c+=3;return y;}
function search(seed,lv,o){const sp={...SPEC[lv],...(o.sp||{})},r=rng(seed*7919+lv),ri=n=>Math.floor(r()*n);let used=0,best=null,rest=0;const beam=o.beam||[2,1,1];
  while(used<o.budget){rest++;let A=rand(ri),a={c:1e9};
    // a wished-for split, different every round
    const tot=sp.lo+ri(sp.hi-sp.lo+1),want=[0,0,0,0];for(let q=0;q<50;q++){let left=tot;for(let f=0;f<3;f++){want[f]=sp.a+ri(Math.min(sp.b,Math.floor(.4*tot))-sp.a+1);left-=want[f];}want[3]=left;if(left>=sp.a&&left<=.4*tot)break;}
    for(let st=0;st<o.stale1&&used<o.budget&&a.c>0;st++){used++;const B=a.c===1e9?A:mutate(A,r,ri),b=tier1(B,sp,want,beam);if(b.c<=a.c){if(b.c<a.c)st=0;A=B;a=b;}}
    if(a.c>0)continue;
    // other starts and markers on the same hardware
    G.walls(A);G.build(2400);const starts=[];for(let k=0;k<G.size;k++)if(G.node[k]%27===0)starts.push(G.node[k]);
    let list=[];for(const s of starts){const h=R.rebase(A,s);for(const x of R.chains(h,sp)){ST.scan++;list.push(pre(h,x.d,sp));}}
    list.sort((a,b)=>a.c-b.c);let z=null;for(const x of list.slice(0,o.top)){const y=full(x.h,x.d,sp,ri);if(!z||y.c<z.c)z=y;if(z.c===0)break;}
    if(!z)continue;if(!best||z.c<best.c)best=z;
    for(let st=0;st<o.stale2&&used<o.budget&&z.c>0;st++){used++;const B=mutate(z.h,r,ri),w2=z.R.mn,b=tier1(B,sp,w2,beam);if(b.c>0)continue;
      const x=pre(B,b.d,sp);if(x.c>z.c)continue;const y=full(B,b.d,sp,ri);if(y.c<=z.c){if(y.c<z.c)st=0;z=y;if(z.c<best.c)best=z;}}
    if(z.c===0)break;}
  return {...best,used,rest};}
module.exports={SPEC,search,tier1,pre,full,ST};
if(require.main===module){const [lv,from,to,budget,stale1,stale2,top]=process.argv.slice(2).map(Number);let ok=0,tt=0;const all=[];
 for(let s=from;s<=to;s++){for(const k in ST)ST[k]=0;const t=process.hrtime.bigint(),z=search(s,lv,{budget,stale1,stale2,top}),ms=Number(process.hrtime.bigint()-t)/1e6;tt+=ms;all.push(ms);if(!z.h){console.log("s"+s,"NONE",ms.toFixed(0));continue;}if(z.c===0)ok++;
  console.log("s"+s,"cost",z.c.toFixed(2),"hands",z.H,"clicks",z.clicks,"floors",z.R.mn.map((a,i)=>a+"-"+z.R.mx[i]).join(" "),"sep",z.sep,"| retr",z.x.retr,"rev",z.x.rev,"forced",z.x.forced,"shut",z.x.shut,"one",z.x.one,"opts",z.x.opts.toFixed(1),"share",z.x.share.join(","),"|",ms.toFixed(0)+"ms","used",z.used,"rest",z.rest,JSON.stringify(ST));}
 all.sort((a,b)=>a-b);console.log("ok",ok,"of",to-from+1,"mean",(tt/(to-from+1)).toFixed(0),"median",all[all.length>>1].toFixed(0),"max",all.at(-1).toFixed(0));}
