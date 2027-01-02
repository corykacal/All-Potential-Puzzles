// distribution of texture numbers over tier-1 successes
const S3=require("./s3.js"),X=require("./exact.js");
const [lv,r,lo,hi,a,b,cap,n,budget]=process.argv.slice(2).map(Number);
const SP=S3.SPEC.map(x=>({...x}));Object.assign(SP[lv],{r,lo,hi,a,b,cap});
const rows=[];let t0=Date.now(),fails=0;
for(let s=1;s<=n;s++){const o=S3.climb(s,lv,[2,1,1],budget,300,1,SP);if(!o.length){fails++;continue;}const x=o[0],mk=X.markers(x.d),q=X.solve(x.h,mk),w=X.spread(x.h,mk),tx=X.texture(x.h,q.path);
 const one=q.path.slice(1).filter((p,i)=>{const z=q.path[i];for(let k=0;k<7;k++)if(p[k]!==z[k]){const d=Math.abs(p[k]-z[k]);return d===1||(k<4&&d===5);}}).length;
 const teeth=x.h.teeth.flat().reduce((a,b)=>a+S3.pop?0:0,0);
 rows.push({hands:q.hands,size:x.size,ways:Math.log2(w.ways),minF:Math.min(...w.mn),maxShare:Math.max(...w.mx)/q.hands,retr:tx.retr/q.hands,shut:tx.shut/q.hands,rev:tx.rev,duet:tx.duet,forced:tx.forced,opt:tx.opt.reduce((a,b)=>a+b)/tx.opt.length,minPart:Math.min(...tx.share),one:one/q.hands});}
console.log("n",rows.length,"fails",fails,"mean ms",((Date.now()-t0)/n).toFixed(0));
for(const k of Object.keys(rows[0])){const v=rows.map(x=>x[k]).sort((a,b)=>a-b),p=q=>v[Math.min(v.length-1,Math.floor(q*v.length))];console.log(k.padEnd(9),[0,.1,.25,.5,.75,.9,1].map(q=>p(q).toFixed(2).padStart(8)).join(""));}
