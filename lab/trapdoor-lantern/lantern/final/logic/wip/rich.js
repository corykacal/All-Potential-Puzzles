// For hardware found by tier 1: how many (start, chain) pairs on the SAME hardware also satisfy tier 1?
const E=require("./g4.js"),G=require("./g2.js"),S2=require("./s2.js"),S4=require("./s4.js");const {rng,T}=G,{rand,mutate}=S2;
const lv=+process.argv[2],n=+process.argv[3];const sp=S4.SPEC[lv];
function rebase(h,s){ // new start = state s (bars must be 0): rotate rims so that wheel positions become 0
  const wc=(s/27)|0,B=E.clone(h);for(let i=0;i<4;i++){const w=G.DIG[wc*4+i];/* solid at site (s-w) -> new index: site q under new zero: (q) = old (q-w) */B.solid[i]=0;for(let q=0;q<6;q++)if(h.solid[i]>>((q-w+6)%6)&1)B.solid[i]|=1<<q;}return B;}
function chains(h,sp,cap){ // all tier-1 chains for this start
  const out=[];if(!G.walls(h)||!G.build(sp.cap))return out;E.nearTable(sp.r);const d=[0,0,0,0],inc=[0,0,0,0];
  (function go(f,t0){const Tf=T[f].slice(),ban=f?E.near[f-1][d[f-1]]:1;for(let o=f?0:1;o<6;o++){const x=Tf[o];if(x===255||ban>>o&1)continue;const a=x-t0;if(a<sp.a||a>sp.b)continue;d[f]=o;inc[f]=a;
    if(f===3){if(x>=sp.lo&&x<=sp.hi)out.push({d:d.slice(),inc:inc.slice(),tot:x});}else if(x+ (3-f)*sp.a<=sp.hi&&x+(3-f)*sp.b>=sp.lo){G.stage(f+1,o);go(f+1,x);}}})(0,0);return out;}
module.exports={rebase,chains};
if(require.main===module)for(let s=1;s<=n;s++){const r=rng(s*7919+lv),ri=n=>Math.floor(r()*n);let A=rand(ri),a={c:1e9},used=0;while(a.c>0&&used<60000){used++;const B=a.c===1e9?A:mutate(A,r,ri),b=E.tier1(B,sp,[2,1,1]);if(b.c<=a.c){A=B;a=b;}if(used%3000===0){A=rand(ri);a={c:1e9};}}
  if(a.c>0){console.log(s,"none");continue;}
  G.walls(A);G.build(2400);const starts=[];for(let k=0;k<G.size;k++)if(G.node[k]%27===0)starts.push(G.node[k]);const t=Date.now();let tot=0,good=0,best=99,pr=[];
  for(const st of starts){const h=rebase(A,st),c=chains(h,sp);tot+=c.length;for(const x of c){const y=E.tier2(h,x.d,sp);if(y.c<best)best=y.c;if(y.c<1)good++;}}
  console.log("s"+s,"used",used,"size",a.size,"starts",starts.length,"tier1 pairs",tot,"tier2<1",good,"best",best.toFixed(2),(Date.now()-t)+"ms");}
