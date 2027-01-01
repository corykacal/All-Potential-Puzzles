// A worked Relay for the readme's animation. Poses come from the Workshop's own player.
"use strict";
require("./page.js");

// The three-crossing layout that the Workshop builds at Medium, seed 42.
const result=PuzzleLab.generate("relay",1,1,42,{},"none");
const captions=["Free the ring","Slide in through a gap","Swing around the middle","Slide out through the next gap",
  "Slide out through the last gap","Free!"];
if (result.walkthrough.length!==captions.length) throw Error("The sample layout changed. Update its captions");
const frames=[];
const add=(step,t)=>{
  const {center,rotate}=PuzzleMotion.pose(result,step,t)[1];
  frames.push({step,center,rotate});
};
add(0,1);
[9,14,8,8,7].forEach((n,i)=>{ for (let k=1;k<=n;k++) add(i+1,k/n); });
const [frame,ring]=result.walkthrough[0].parts;
const flat=PuzzleGeometry.assemble(frame);
process.stdout.write(JSON.stringify({captions,frames,frame:{v:flat.v,f:flat.f},
  ring:{v:ring.v.map(p=>p.map((x,i)=>x-ring.size[i]/2)),f:ring.f}}));
