// Picture of the real parts at their assembled poses, through headless Blender.
//
// node classics/lib/render.js <puzzle folder> [seed] [options]
//   --level N         engine difficulty, 0 to 3 (default 1)
//   --size N          engine size, 0 to 2 (default 1)
//   --set name=value  engine parameter, repeatable
//   --tilt D --roll D --yaw D   tip toward the viewer (90 looks straight down),
//                     lean in the picture, spin on the table. Degrees
//   --hide A,B        leave parts out. A name ending in * matches a prefix
//   --lift A=20,B=35  raise parts by millimetres
//   --coat A=yellow   toy colour: tray blue yellow red teal sky green purple pink
//                     orange white, or ink or #rrggbb. Default is part.color as the
//                     website shows it, through `paints` in docs/viewer.js
//   --paint A@14=teal coat the level faces at that height (mm) above the part's base
//   --title T --status T   window title and the line below the picture
//   --spread X        exploded view factor, as in PuzzleGeometry.assemble
//   --out FILE --width W --height H --samples N
// Meshes go through stdin. One plain render in the system temp folder is deleted.
// House rule: trays are dark slate blue, yellow is what moves first.
"use strict";
const fs=require("node:fs"),os=require("node:os"),path=require("node:path");
const {spawnSync}=require("node:child_process");
const root=path.resolve(__dirname,"../..");
require("./check.js");

function load(folder) {
  for (const f of ["geometry","core"]) require(path.join(root,"docs",f+".js"));
  require("./solid.js"); require("./check.js");
  const dir=path.resolve(folder), id=path.basename(dir);
  const before=new Set(Object.keys(PuzzleLab.engines));
  // The engine may require its own files. Otherwise load meshes first.
  const files=fs.readdirSync(dir).filter(f=>f.endsWith(".js") && !/^(test|check|measure|search)/.test(f));
  const main=id+".js", mesh=id+"-mesh.js";
  for (const f of [mesh,main]) if (files.includes(f)) require(path.join(dir,f));
  const made=Object.keys(PuzzleLab.engines).filter(k=>!before.has(k));
  const name=PuzzleLab.engines[id]?id:made[0];
  if (!name) throw Error(path.join(dir,main)+" did not register an engine");
  return name;
}
const matches=(name,pattern)=>pattern.endsWith("*")?name.startsWith(pattern.slice(0,-1)):name===pattern;

// parts: {name,v,f,color} already posed, or engine parts with center and size.
// coat: {name:colour}. paint: [{part,z,coat}], z measured from the part's base.
function render({parts,out,title="",status="",tilt=52,roll=0,yaw=-22,hide=[],lift={},coat={},paint=[],
    spread=0,width=1400,height=1050,samples=40}) {
  for (const p of [...hide,...Object.keys(lift),...Object.keys(coat),...paint.map(m=>m.part)])
    if (!parts.some(({name})=>matches(name,p)))
      throw Error("No part named "+p+". Parts: "+parts.map(x=>x.name).join(", "));
  const pick=(table,name)=>Object.entries(table).findLast(([k])=>matches(name,k))?.[1];
  const posed=parts.filter(({name})=>!hide.some(p=>matches(name,p))).map(p=>{
    const q=spread?PuzzleGeometry.assemble(p,spread):PuzzleCheck.world(p), up=+(pick(lift,p.name)||0);
    const base=p.v.reduce((n,a)=>Math.min(n,a[2]),Infinity);
    const marks=paint.filter(m=>matches(p.name,m.part)).map(m=>{
      const faces=p.f.flatMap((t,i)=>t.every(k=>Math.abs(p.v[k][2]-base-m.z)<.001)?[i]:[]);
      if (!faces.length) throw Error(p.name+" has no level faces "+m.z+" mm above its base");
      return {coat:m.coat,faces};
    });
    return {coat:pick(coat,p.name)||p.color||"#528fb5",marks,v:q.v.map(([x,y,z])=>[x,y,z+up]),f:p.f};
  });
  if (!posed.length) throw Error("Nothing left to render");
  const blender=process.env.BLENDER||(process.platform==="win32"
    ?"C:/Program Files/Blender Foundation/Blender 5.2/blender.exe":"blender");
  const run=spawnSync(blender,["-b","--factory-startup","-noaudio","-t","3","--python-exit-code","1",
    "--python",path.join(__dirname,"render_parts.py")],{
    input:JSON.stringify({parts:posed,out:path.resolve(out),title,status,tilt,roll,yaw,width,height,samples}),
    encoding:"utf8",maxBuffer:1e8,windowsHide:true,
    env:{...process.env,PYTHONDONTWRITEBYTECODE:"1"}
  });
  if (run.error) throw run.error;
  if (run.status!==0) throw Error("Blender failed:\n"+(run.stdout+run.stderr).slice(-3000));
  return {out:path.resolve(out),bytes:fs.statSync(out).size,parts:posed.length};
}

const numbers=["level","size","yaw","tilt","roll","spread","width","height","samples"];
const texts=["set","hide","lift","coat","paint","title","status","out"];
function main(argv) {
  const plain=[],opt={},set={};
  for (let i=0;i<argv.length;i++) {
    if (!argv[i].startsWith("--")) { plain.push(argv[i]); continue; }
    const key=argv[i].slice(2), value=argv[++i];
    if (![...numbers,...texts].includes(key) || value===undefined || numbers.includes(key) && !Number.isFinite(+value))
      throw Error("Unknown or incomplete option --"+key);
    if (key==="set") { const [k,v]=value.split("="); set[k]=isNaN(v)?v:+v; }
    else opt[key]=numbers.includes(key)?+value:value;
  }
  if (!plain.length) throw Error("Name a puzzle folder. Options are listed at the top of render.js");
  const split=(text,key)=>(text?.split(",")||[]).map(s=>{
    const i=s.lastIndexOf("=");
    if (i<1) throw Error("Write --"+key+" as part=value");
    return [s.slice(0,i),s.slice(i+1)];
  });
  const id=load(plain[0]), {level=1,size=1,...rest}=opt;
  const result=PuzzleLab.generate(id,level,size,+(plain[1]??42),set,"none");
  const engine=PuzzleLab.engines[id];
  const done=render({title:engine.title||id,status:engine.subtitle||"",...rest,parts:result.parts,
    out:opt.out||path.join(plain[0],"picture.png"),hide:opt.hide?.split(",")||[],
    lift:Object.fromEntries(split(opt.lift,"lift")),coat:Object.fromEntries(split(opt.coat,"coat")),
    paint:split(opt.paint,"paint").map(([k,coat])=>{
      const i=k.lastIndexOf("@");
      if (i<1 || isNaN(k.slice(i+1))) throw Error("Write --paint as part@height=colour");
      return {part:k.slice(0,i),z:+k.slice(i+1),coat};
    })});
  console.log(done.out+"  "+(done.bytes/1024).toFixed(0)+" KB, "+done.parts+" parts");
}
if (require.main===module) {
  try { os.setPriority(os.constants.priority.PRIORITY_BELOW_NORMAL); } catch {}
  try { main(process.argv.slice(2)); } catch (e) { console.error(e.message); process.exitCode=1; }
} else module.exports={render,load};
