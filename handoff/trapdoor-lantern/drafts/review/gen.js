const G=require('/tmp/w_review/copy/logic/lantern_c.js'),fs=require('fs');
const lv=+process.argv[2],a=+process.argv[3],b=+process.argv[4],out=process.argv[5];
fs.writeFileSync(out,'');
for(let s=a;s<=b;s++){const t=Date.now();let L;try{L=G.generate(s,lv);const g=Date.now()-t;const R=G.report(L);L.report=R;L.ms=g;}catch(e){L={seed:s,level:lv,error:e.message,ms:Date.now()-t}}fs.appendFileSync(out,JSON.stringify(L)+'\n');}
