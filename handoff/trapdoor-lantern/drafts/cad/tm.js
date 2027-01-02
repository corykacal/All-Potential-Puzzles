const S=require("/tmp/w_cad/lantern/final/cad/solids.js"),H=require("/tmp/w_cad/lantern/final/cad/housing.js"),L=JSON.parse(require("fs").readFileSync(process.argv[2]));
(async()=>{const K=await S.kernel();let t=Date.now();const T=(n,f)=>{const m=f();m.volume();console.log(n,Date.now()-t,"ms",m.numTri());t=Date.now();};
T("base",()=>H.base(K,L));T("door",()=>H.door(K,L));T("roof",()=>H.roof(K,L));T("core",()=>S.core(K,L));T("ring",()=>S.ring(K,L));T("wheel",()=>S.wheel(K,L,0));T("wheelf",()=>S.wheel(K,L,0,true));T("bar",()=>S.bar(K,L,0));})()
