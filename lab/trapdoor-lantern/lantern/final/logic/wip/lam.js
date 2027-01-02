// successes per second for a config: node lam.js engine level secs '{"stale":..}' '{"retr":..}'
const S=require(process.argv[2]),lv=+process.argv[3],secs=+process.argv[4],o={budget:1e9,stale:800,heat1:3,heat2:2,leaves:12,beam:[1,1,1,2],h0:0,h1:0,flip:0,tie:0,...JSON.parse(process.argv[5]||"{}")},sp=JSON.parse(process.argv[6]||"{}");
const t0=Date.now();let n=0,s=0,ev=0;const ms=[];const keys=new Set();
while(Date.now()-t0<secs*1000){s++;const t=Date.now(),z=S.search(1000+s,lv,{...o,budget:o.cap||1e9,sp});if(z.h&&z.c===0){n++;ms.push(Date.now()-t);}}
const el=(Date.now()-t0)/1000;console.log(S.SPEC[lv].n.padEnd(6),"rate",(n/el).toFixed(2)+"/s","solved",n,"seeds",s,process.argv[5]||"",process.argv[6]||"");
