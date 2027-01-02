// how long does a 45 degree bevel on the wheel outline take?
const S=require("/tmp/w_cad/lantern/final/cad/solids.js"),fs=require("fs");
(async()=>{const K=await S.kernel(),D=S.D; const L=JSON.parse(fs.readFileSync("/home/user/work/lantern/final/logic/layouts/seed9_medium.json"));
 let t=Date.now(); const w=S.wheel(K,L,0); console.log("wheel",Date.now()-t,w.numTri());
 t=Date.now(); let out=K.soft(S.rimOutline(K,L.solid[0]),1,.8); for (let a=3;a<360;a+=6) out=out.subtract(K.circle(2.6,(D.rimR+2.15)*Math.cos(S.rad(a)),(D.rimR+2.15)*Math.sin(S.rad(a)))); out=K.soft(out,.3); console.log("verts",out.numVert());
 const b=K.bevel(out,0,5.25,0,.4); console.log("bevel",Date.now()-t,b.numTri(),b.volume());
 const o2=out.offset(-.4,"Round",2,32).simplify(.01); console.log(o2.numVert());
})();
