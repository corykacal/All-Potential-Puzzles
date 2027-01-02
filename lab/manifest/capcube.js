// A cube cut into twelve turning caps, drawn at a start and solved.
//
//   node lab/manifest/capcube.js OUT.png [PATTERN]
//
// PATTERN 0, 1 or 2 picks one of the three deepest sets of teeth that search.js
// found on twelve dials. A cap turns only while no neighbour leans a tooth into
// it. This is a picture of generated parts, not a finished puzzle.
"use strict";
const fs=require("fs"),path=require("path"),root=path.join(__dirname,"../..");
for (const f of ["core","geometry","solid","rig"]) require(root+"/docs/"+f+".js");
const K=require(root+"/lab/engine/look.js"); require(root+"/lab/engine/check.js");
const M=require("./mold.js"),W=require("./web.js"),Q=require("./picture.js"),S=require("./search.js"),all=require("./capcube.json");
const half=40,web=W.solid("dodecahedron");
function puzzle(k) { const b=all[k],s=S.solve(web,b.teeth,null,b.win),far=s.from.depth,at=[...s.from.codes].filter((c,i)=>s.from.far[i]===far); return {win:b.win,tables:s.game.tables,turns:far,positions:s.from.size,start:s.game.state(at[7%at.length])}; }
module.exports={puzzle,count:all.length};
if (require.main===module) {
  const out=process.argv[2],p=puzzle(+process.argv[3]||0); if (!out) { console.log("node lab/manifest/capcube.js OUT.png [PATTERN]"); process.exit(1); }
  // The cube stands askew to the dials, so every cap carries a different piece.
  const turn=M.times(M.about(W.unit([1,2,3]),.5),M.about(W.unit([3,-1,1]),.35)),faces=Q.cube(half,turn),lay=W.ball(web);
  const marks=lay.sites.map((s,i)=>({figure:h=>({...Q.pieceOf(faces,s.axis,h),turn:p.win[i]*2*Math.PI/5})})),kit=M.ballKit(lay,p.tables,marks,{radius:half,core:27,turn:M.back(turn)});
  const show=s=>{ const at=kit.pose(s); return {parts:kit.parts.map(q=>({...K.move(PuzzleCheck.world(q),at[q.name]),color:/Cap/.test(q.name)?"#eeaa3d":"#394e61"}))}; };
  fs.writeFileSync(out,K.picture([show(p.start),show(p.win)],{tilt:28,yaw:-32,width:480}));
  console.log(out+": "+p.turns+" turns from the start, "+p.start.filter((v,i)=>v!==p.win[i]).length+" of 12 caps turned away");
}
