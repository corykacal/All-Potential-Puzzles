// The optional clear pane for the lid of Moonlock.
//
//   node lab/engine/moonlock/pane.js [thickness in mm, 0.8 if left out]
//
// Writes pane.stl to print in clear filament, and pane.svg to cut from clear sheet up to
// 1 mm thick. Cut or print at 100 %. The puzzle works without it.
"use strict";
const fs=require("node:fs"),path=require("node:path"),{load}=require("../load.js"); load(__dirname,{seed:42,level:1});
const shape=globalThis.MoonlockMesh.paneShape(),high=Math.min(1,Math.max(.4,+process.argv[2]||.8));
const part=PuzzleGeometry.part("Pane",PuzzleSolid.stack([{region:shape,z0:0,z1:high}]),"#ffffff",[0,0,high/2]);
fs.writeFileSync(path.join(__dirname,"pane.stl"),Buffer.from(PuzzleGeometry.stl([part])));
const box=PuzzleGeometry.bounds(part.v).size,[w,h]=box;
fs.writeFileSync(path.join(__dirname,"pane.svg"),'<svg xmlns="http://www.w3.org/2000/svg" width="'+(w+2).toFixed(2)+'mm" height="'+(h+2).toFixed(2)+'mm" viewBox="'+[-w/2-1,-h/2-1,w+2,h+2].map(x=>x.toFixed(2)).join(" ")+'"><path d="'+shape.map(l=>"M"+l.map(([x,y])=>x.toFixed(3)+" "+y.toFixed(3)).join("L")+"Z").join("")+'" fill="none" stroke="red" stroke-width="0.1"/></svg>\n');
console.log("pane "+box.map(x=>x.toFixed(1)).join(" x ")+" mm");
