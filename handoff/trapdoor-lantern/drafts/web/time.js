const fs=require("fs"),C="/home/user/work/lantern/final/cad/";
const S=require(C+"solids.js"),H=require(C+"housing.js");
(async()=>{const L=JSON.parse(fs.readFileSync(process.argv[2]));let t=performance.now();const K=await S.kernel();console.log("load",(performance.now()-t).toFixed(0));
const f={base:()=>H.base(K,L),roof:()=>H.roof(K,L),door:()=>H.door(K,L),core:()=>S.core(K,L),ring:()=>S.ring(K,L),core_flex:()=>S.core(K,L,true),ring_flex:()=>S.ring(K,L,true)};
for(let i=0;i<4;i++){f["wheel"+i]=()=>S.wheel(K,L,i);f["wheel"+i+"_flex"]=()=>S.wheel(K,L,i,true);}for(let j=0;j<3;j++)f["bar"+j]=()=>S.bar(K,L,j);
let T=0;for(const n in f){t=performance.now();const m=f[n]();const t1=performance.now();const v=m.numTri();const t2=performance.now();S.stl(m);const t3=performance.now();T+=t3-t;console.log(n.padEnd(12),"make",(t1-t).toFixed(0),"eval",(t2-t1).toFixed(0),"stl",(t3-t2).toFixed(0),"tri",v,"vol",m.volume().toFixed(0),"heap",((K.W.HEAPU8||K.W.HEAPF64)?.buffer.byteLength/1e6|0));}console.log("total",T.toFixed(0));})();
