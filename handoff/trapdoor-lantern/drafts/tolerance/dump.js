const C="/home/user/work/lantern/final/cad",{kit}=require(C+"/build.js"),{stl}=require(C+"/solids.js"),fs=require("fs");
(async()=>{const L=JSON.parse(fs.readFileSync(process.argv[2]));const{P,F}=await kit(L);for(const[n,m]of[...Object.entries(P),...Object.entries(F)])fs.writeFileSync(process.argv[3]+"/"+n+".stl",stl(m));console.log("ok");})();
