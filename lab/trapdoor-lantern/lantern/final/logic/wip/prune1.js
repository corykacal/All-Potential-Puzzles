const S3=require("./s3.js"),X=require("./exact.js"),G=require("./g2.js");
const [lv,r,lo,hi,a,b,cap,n,budget]=process.argv.slice(2).map(Number);
const SP=S3.SPEC.map(x=>({...x}));Object.assign(SP[lv],{r,lo,hi,a,b,cap});
const clone=h=>({solid:h.solid.slice(),teeth:h.teeth.map(t=>t.slice())});
function feats(h){const o=[];for(let i=0;i<4;i++){for(let j=0;j<3;j++)for(let b=0;b<3;b++)if(h.teeth[i][j]>>b&1)o.push([0,i,j,b]);for(let s=0;s<6;s++)if(h.solid[i]>>s&1)o.push([1,i,s]);}return o;}
function del(h,x){const B=clone(h);if(x[0]===0)B.teeth[x[1]][x[2]]&=~(1<<x[3]);else B.solid[x[1]]&=~(1<<x[2]);return B;}
function prune(h,mk){const H=X.solve(h,mk).hands;let n=0;for(let go=true;go;){go=false;for(const x of feats(h)){const B=del(h,x),q=X.solve(B,mk);if(q&&q.hands===H){h=B;go=true;n++;break;}}}return [h,n];}
module.exports={feats,del,prune,clone};
if(require.main===module){let ok=0,tot=0,tms=0;
for(let s=1;s<=n;s++){const o=S3.climb(s,lv,[2,1,1],budget,300,1,SP);if(!o.length)continue;const x=o[0],mk=X.markers(x.d),q=X.solve(x.h,mk),w=X.spread(x.h,mk),tx=X.texture(x.h,q.path);const f0=feats(x.h).length;
 const t=Date.now();const [h2,cut]=prune(x.h,mk);tms+=Date.now()-t;const q2=X.solve(h2,mk),w2=X.spread(h2,mk),t2=X.texture(h2,q2.path);tot++;
 G.walls(h2);const sz=G.build(2400);S3.nearTable(r);const sep=[0,1,2].map(f=>S3.near[f][x.d[f]]>>x.d[f+1]&1);
 const good=!sep.includes(1)&&Math.max(...w2.mx)<=.4*q2.hands&&Math.min(...w2.mn)>=a-1;if(good)ok++;
 console.log("s"+s,"feat",f0,"cut",cut,"size",x.size,"->",sz,"sep broken",sep.join(""),"floors",w.mn.map((a,i)=>a+"-"+w.mx[i]).join(" "),"->",w2.mn.map((a,i)=>a+"-"+w2.mx[i]).join(" "),"retr",tx.retr,"->",t2.retr,"forced",tx.forced,"->",t2.forced,"ways",w.ways,w2.ways,good?"OK":"");}
console.log({tot,ok,msPrune:tms/tot});}
