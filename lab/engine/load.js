// Load one puzzle engine by folder or website id, and read its rig.
"use strict";
const fs=require("node:fs"),path=require("node:path");
const root=path.resolve(__dirname,"../..");
for (const f of ["geometry","core","solid","rig"]) require(path.join(root,"docs",f+".js"));
require(path.join(root,"classics/lib/check.js"));

function load(folder,{seed=42,level=1,size=1,set={}}={}) {
  const before=new Set(Object.keys(PuzzleLab.engines));
  let id=path.basename(folder);
  const dir=path.resolve(folder);
  // Windows ignores case, so "relay" also names the folder Relay. Ask for the engine itself.
  if (fs.existsSync(path.join(dir,id+".js"))) {
    for (const f of [id+"-mesh.js",id+".js"]) if (fs.existsSync(path.join(dir,f))) require(path.join(dir,f));
  } else {
    // A puzzle already on the website needs the page's own scripts, in order.
    const page=fs.readFileSync(path.join(root,"docs/index.html"),"utf8");
    for (const [,f] of page.matchAll(/<script defer src="([^"]+)"/g)) {
      if (f==="play-steps.js") break;
      require(path.join(root,"docs",f));
    }
  }
  const made=Object.keys(PuzzleLab.engines).filter(k=>!before.has(k));
  const name=PuzzleLab.engines[id]?id:made[0];
  if (!name) throw Error("No engine registered by "+folder);
  return {id:name,engine:PuzzleLab.engines[name],result:PuzzleLab.generate(name,level,size,seed,set,"none")};
}
// The rig is the moving model of one generated puzzle. See README.md.
const rigOf=result=>typeof result.rig==="function"?result.rig():result.rig||null;

function motion(p) {
  if (!p) return {m:[1,0,0,0,1,0,0,0,1],t:[0,0,0]};
  if (p.matrix) return {m:p.matrix.flat(),t:p.t||[0,0,0]};
  const {rotate=0,pivot=[0,0,0],axis=[0,0,1],dx=0,dy=0,dz=0}=p,len=Math.hypot(...axis),[x,y,z]=axis.map(a=>a/len);
  const c=Math.cos(rotate),s=Math.sin(rotate),k=1-c,o=[pivot[0],pivot[1],pivot[2]||0];
  const m=[c+x*x*k,x*y*k-z*s,x*z*k+y*s,y*x*k+z*s,c+y*y*k,y*z*k-x*s,z*x*k-y*s,z*y*k+x*s,c+z*z*k];
  const r=[0,1,2].map(i=>m[3*i]*o[0]+m[3*i+1]*o[1]+m[3*i+2]*o[2]);
  return {m,t:[dx,dy,dz].map((d,i)=>o[i]-r[i]+d)};
}
// Shared command line: FOLDER [seed] --level N --size N --set k=v --anything value
function argumentsOf(argv) {
  const plain=[],opt={},set={};
  for (let i=0;i<argv.length;i++) {
    if (!argv[i].startsWith("--")) { plain.push(argv[i]); continue; }
    const key=argv[i].slice(2),value=argv[++i];
    if (value===undefined) throw Error("Option --"+key+" needs a value");
    if (key==="set") { const [k,v]=value.split("="); set[k]=v!=="" && !isNaN(v)?+v:v; } else opt[key]=value;
  }
  if (!plain.length) throw Error("Name a puzzle folder or a website puzzle id first");
  return {folder:plain[0],seed:+(plain[1]??42),level:+(opt.level??1),size:+(opt.size??1),set,opt};
}
module.exports={load,rigOf,motion,arguments:argumentsOf,root};
