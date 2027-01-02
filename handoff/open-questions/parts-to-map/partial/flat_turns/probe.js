const {load,rigOf}=require(process.env.HOME+"/work/repo/lab/engine/load.js");
const t=Date.now();
try{
const r=load(process.argv[2],{seed:+(process.argv[3]||42),level:+(process.argv[4]||0),size:+(process.argv[5]||1)});
const res=r.result, rig=rigOf(res);
console.log(process.argv[2],r.id,Date.now()-t,"ms",res.metric,res.secondary,"rig",!!rig, rig&&Object.keys(rig).join());
for(const p of res.parts){const v=p.v,f=p.f;let sl=0,nz=0,ax=0;const zs=new Set(v.map(q=>q[2].toFixed(3)));
 for(const [a,b,c] of f){const A=v[a],B=v[b],C=v[c];const u=[0,1,2].map(i=>B[i]-A[i]),w=[0,1,2].map(i=>C[i]-A[i]);const n=[u[1]*w[2]-u[2]*w[1],u[2]*w[0]-u[0]*w[2],u[0]*w[1]-u[1]*w[0]];const L=Math.hypot(...n);const m=n.map(x=>Math.abs(x/L));const k=m.filter(x=>x>1e-4).length;if(k===1)ax++;else if(m[2]<1e-4||m[2]>1-1e-6)nz++;else sl++;}
 console.log("  ",p.name,f.length,"faces; axis",ax,"upright",nz,"slant",sl,"levels",zs.size);}
if(rig)console.log("  start",JSON.stringify(rig.start).slice(0,200),"solution",rig.solution&&rig.solution.length);
}catch(e){console.log(process.argv[2],"ERR",e.message)}
