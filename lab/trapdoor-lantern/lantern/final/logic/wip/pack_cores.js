"use strict";
// node pack_cores.js [PER_LEVEL] : put the solved boards of the four pools into the generator and write ../lantern_c.js
const fs=require("fs"),path=require("path"),X=require("./strict.js"),src=fs.readFileSync(path.join(__dirname,"lantern_src.js"),"utf8"),n=+process.argv[2]||48,oc=x=>""+(x>>3)+(x&7);
const api=require("./lantern_src.js"),out=[];
["e2.pool","m2.pool","h2.pool","x2.pool"].forEach((f,lv)=>{const L=[],Q=[];let bad=0,close=0,all=0;for(const l of fs.readFileSync(path.join(__dirname,f),"utf8").trim().split("\n")){const x=JSON.parse(l);all++;const y=api.judge(x.h,x.d,api.LEVELS[lv]);if(y.c!==0){bad++;continue;}const p=X.pack(x.h);if(Q.some(q=>X.dist(p,q)<8)){close++;continue;}Q.push(p);if(L.length<n)L.push(x.h.solid.map(oc).join("")+x.h.teeth.flat().join("")+x.d.join(""));}
  console.log(api.LEVELS[lv].name,"pool",all,"rejected by judge",bad,"too close",close,"kept",L.length);out.push(L);});
const txt="[\n"+out.map(L=>"  [" + L.map((s,i)=>(i%5===0&&i?"\n   ":"")+'"'+s+'"').join(", ")+"]").join(",\n")+"]";
const a=src.indexOf("/*CORES*/"),b=src.indexOf("/*END*/");fs.writeFileSync(path.join(__dirname,"..","lantern_c.js"),src.slice(0,a)+txt+src.slice(b+7));
