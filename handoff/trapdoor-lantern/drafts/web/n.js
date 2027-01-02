const B=require("/home/user/work/lantern/final/web/builder.js"),fs=require("fs");
(async()=>{for(const f of ["seed9_medium","seed9_medium","seed1_expert","seed2_hard"]){const L=JSON.parse(fs.readFileSync("/home/user/work/lantern/final/logic/layouts/"+f+".json"));
const r=await B.build(L,{wasm:"/home/user/work/node_modules/manifold-3d/manifold.wasm",clearance:1});console.log(f,r.ms,r.unused,r.parts.map(p=>p.name+":"+p.ms+":"+p.volume.toFixed(1)).join(" "),process.memoryUsage().rss/1e6|0);fs.writeFileSync("/tmp/w_web/"+f+".zip",B.pack(r));}
console.log(require("child_process").execSync("python3 -m zipfile -t /tmp/w_web/seed9_medium.zip; python3 -m zipfile -l /tmp/w_web/seed9_medium.zip")+"");})();
