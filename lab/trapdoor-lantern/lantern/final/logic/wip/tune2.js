const S5=require("./s5.js"),G=require("./g2.js"),S2=require("./s2.js"),{tier1}=require("./t1.js");const {rng}=G,{rand,mutate}=S2;
function run(lv,stale,heat,beam,cap,secs,seed0){const sp={...S5.SPEC[lv],cap};let succ=0,ev=0,rest=0;const t0=Date.now();const r=rng(seed0),ri=n=>Math.floor(r()*n);
  while(Date.now()-t0<secs*1000){rest++;let A=rand(ri),a={c:98};const tot=sp.lo+ri(sp.hi-sp.lo+1),want=[tot/4,tot/4,tot/4,tot/4];
    for(let st=0;st<stale;st++){ev++;const B=a.c>=98?rand(ri):mutate(A,r,ri),lim=a.c+heat*r()*r(),b=tier1(B,sp,want,beam,lim);if(b.c<=lim){if(b.c<a.c)st=0;A=B;a=b;}if(a.c===0){succ++;break;}}}
  return {succ,perSec:(succ/secs).toFixed(2),ev,us:(secs*1e6/ev).toFixed(0),rest};}
const lv=+process.argv[2],secs=+process.argv[3];
for(const [stale,heat,beam,cap] of [[800,2,[2,1,1],600],[800,2,[2,1,1],300],[1500,2,[2,1,1],300],[1500,3,[2,1,1],300],[800,3,[2,1,1],300],[800,2,[1,1,1],300],[800,2,[2,2,1],300],[3000,2,[2,1,1],300],[3000,4,[2,1,1],300]])
  console.log("stale",stale,"heat",heat,"beam",beam.join(""),"cap",cap,JSON.stringify(run(lv,stale,heat,beam,cap,secs,12345)));
