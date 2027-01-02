const E=require("./g4.js"),D=require("./del.js"),G=require("./g2.js"),S2=require("./s2.js"),S4=require("./s4.js");const {rng}=G;
for(const lv of [1,2,3]){const sp=S4.SPEC[lv];let n=0,bad=0,t1=0n,t2=0n;const r=rng(77+lv),ri=n=>Math.floor(r()*n);let A=S2.rand(ri),a={c:1e9};
 for(let q=0;q<60000&&n<60;q++){const B=a.c===1e9?A:S2.mutate(A,r,ri),b=E.tier1(B,sp,[2,1,1]);if(b.c<=a.c){A=B;a=b;}if(a.c===0){n++;const H=E.exact(A,a.d);const sd=ri(1e9);const r1=rng(sd),r2=rng(sd);
   let t=process.hrtime.bigint();const P=E.prune(A,a.d,H,n=>Math.floor(r1()*n));t1+=process.hrtime.bigint()-t;t=process.hrtime.bigint();const R=D.prune(A,a.d,H,n=>Math.floor(r2()*n));t2+=process.hrtime.bigint()-t;
   if(JSON.stringify(P)!==JSON.stringify(R)){bad++;if(bad<3)console.log("DIFF",JSON.stringify(A),a.d,H);}A=S2.rand(ri);a={c:1e9};}}
 console.log(sp.n,{n,bad,oldUs:Number(t1)/n/1000,newUs:Number(t2)/n/1000});}
