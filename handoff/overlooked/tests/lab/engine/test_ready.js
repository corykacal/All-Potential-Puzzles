// Every workbench puzzle must still print and still move after a change to the shared tools.
//   node lab/engine/test_ready.js             all of them, a few minutes
//   node lab/engine/test_ready.js dome gears  only these
// check.js asks far more, but somebody has to start it for each puzzle. This asks the
// questions that decide whether a print is wasted: does every part print without supports,
// is the whole solution free of collisions, and does plastic stop a few wrong moves?
"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {load,rigOf,root}=require("./load.js"),{faults}=require("./print.js"),{play}=require("./fit.js");

// A puzzle is a folder with ID.js and ID-mesh.js, where ID is the name of the folder.
const unfinished={"lab/landslide":"its README lists the parts that are still to be built"};
const homes=["lab","lab/engine","lab/flush-drawers","classics"].flatMap(d=>fs.readdirSync(path.join(root,d)).map(n=>d+"/"+n))
  .filter(d=>["",  "-mesh"].every(s=>fs.existsSync(path.join(root,d,path.basename(d)+s+".js"))));
const only=process.argv.slice(2),folders=homes.filter(d=>!unfinished[d] && (!only.length || only.some(x=>path.basename(d)===x)));
assert.ok(folders.length>=(only.length||17),"found only "+folders);

const shape=p=>p.size.map(x=>x.toFixed(3))+":"+p.f.length+":"+p.name.replace(/[\s\d]+$/,"");
function wrong(result,rig=rigOf(result)) {
  const bad=[],seen=new Set();
  for (const p of result.parts) if (!seen.has(shape(p))) { seen.add(shape(p)); for (const f of faults(p).faults) bad.push(p.name+": "+f.kind+" "+f.size+" "+f.note); }
  if (rig) {
    const way=play(result.parts,rig,{walks:0}),stops=play(result.parts,{...rig,solution:[],moves:()=>[],blocked:s=>(rig.blocked?.(s)||[]).slice(0,8)},{walks:1});
    assert.ok(way.solution>0,"no solution to replay");
    bad.push(...[...way.faults,...stops.faults].map(f=>f.kind+": "+f.text));
  }
  return bad;
}
let failed=0;
for (const d of folders) {
  const t=Date.now(); let bad;
  try { bad=wrong(load(path.join(root,d),{seed:42,level:0}).result); } catch (e) { bad=[e.message]; }
  console.log((bad.length?"FAIL":"ok  ")+" "+d+"  "+((Date.now()-t)/1000).toFixed(1)+" s"); for (const x of bad.slice(0,5)) console.log("       "+x);
  failed+=bad.length>0;
}
for (const [d,why] of Object.entries(unfinished)) console.log("left out "+d+": "+why);

// The checks must be able to fail: a wall in the way, and a part printed on its head.
if (!only.length) {
  const {result}=load(path.join(root,"lab/engine/stopper"),{seed:42,level:0}),rig=rigOf(result);
  const box=result.parts.find(p=>p.name==="Box"),high=box.size[2],over={...box,v:box.v.map(([x,y,z])=>[x,-y,high-z])};
  assert.ok(faults(over).faults.length,"a box printed on its head was not noticed");
  const still=rig.solution[0],free=rig.moves(rig.start).find(m=>m.id===still);
  assert.ok(play(result.parts,{...rig,solution:[],moves:()=>[],blocked:()=>[free]},{walks:1}).faults.some(f=>f.kind==="cheat"),"a free move that should be blocked was not noticed");
}
console.log(folders.length-failed+" of "+folders.length+" puzzles print and move.");
process.exitCode=failed?1:0;
