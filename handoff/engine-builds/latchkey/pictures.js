// Draws start.png and win.png from one camera. Run: node lab/engine/latchkey/pictures.js [seed] [level] [one]
"use strict";
const fs=require("node:fs"),path=require("node:path"),{load,rigOf}=require("../load.js"),{picture,move}=require("../look.js");
const [seed=42,level=1,one=0,out=__dirname]=process.argv.slice(2),{result}=load(__dirname,{seed:+seed,level:+level}),rig=rigOf(result),base=result.parts.map(p=>globalThis.PuzzleCheck.world(p));
const scene=pose=>base.filter(p=>pose[p.name]!==false).map(p=>move(p,pose[p.name])),start=scene(rig.show.start),win=scene(rig.show.out);
// Points of the other scene, with no faces, make both pictures share one frame.
const ghost=parts=>({name:"frame",color:"#ffffff",v:parts.flatMap(p=>p.v),f:[]});
for (const [name,parts,other] of [["start",start,win],["win",win,start]]) fs.writeFileSync(path.join(out,name+".png"),picture([{parts:[...parts,ghost(other)]}],{one:!!+one,width:900,tilt:+(process.env.TILT||50),yaw:+(process.env.YAW||-20)}));
