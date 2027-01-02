// Pass the actual workshop solids to Blender on stdout. No intermediate STLs.
// node art/icon_models.js comb relay     or no names for every puzzle
"use strict";
require("./page.js");

const G=PuzzleGeometry, {forms}=PuzzleForms, engines=PuzzleLab.engines;
// A family with several physical versions gets one picture for each version.
const all=Object.keys(engines).flatMap(id=>Object.keys(forms[id]||{[id]:0}));
// Most puzzles show their starting position, or the goal beneath its cover.
function rest({checker,parts,walkthrough}) {
  return checker?[...walkthrough.at(-1).parts,{...parts[checker.index],center:checker.center}]:walkthrough[0].parts;
}
// These show the move itself.
const poses={
  // The finished picture, lying in its tray. Every snake starts as the same brick.
  snake(r) { return SnakeMesh.pose(r.parts,r.entry,r.recipe.params,'tray'); },
  // Lift one tile along its two posts.
  comb(r) {
    return r.walkthrough[0].parts.map((p,i)=>i===6?{...p,center:p.center.map((x,d)=>x+(d===2?41:0))}:p);
  },
  // Slide the two interlocked pairs part of the way together.
  blocks(r) { return PuzzleMotion.pose(r,r.walkthrough.length-1,.42); },
  // The six seated turns. Each separate gauge is used on its own.
  toggles(r) { return r.parts.slice(0,7); },
  // Fan the loose plates above the tray in their print pose, which gives nothing away.
  blackout(r) {
    const [tray,...plates]=r.parts, width=plates[0].size[0], rim=tray.center[2]+tray.size[2]/2;
    return [tray,...plates.map((p,i)=>({...p,rotate:-.1*(i+1),invert:false,
      center:[tray.center[0],tray.center[1]+.025*i*width,rim+(.12+.18*i)*width]}))];
  },
  // Three tiles in the middle of a flip.
  quilt(r) {
    const move={axis:"R",mask:2};
    const next=QuiltMotion.frame(r.parts,r.layout,QuiltSearch.step(r.layout,0,move),"",move);
    return QuiltMotion.pose({walkthrough:[r.walkthrough[0],next]},1,.39);
  }
};
const levels={corners:0,sliders:0,blocks:3}, settings={posts:{board:"7 × 7"}};

const names=process.argv.slice(2);
for (const id of names) if (!all.includes(id)) throw Error("Choose from "+all.join(", "));
process.stdout.write(JSON.stringify((names.length?names:all).map(id=>{
  const family=Object.keys(forms).find(k=>Object.hasOwn(forms[k],id));
  const result=PuzzleLab.generate(family||id,levels[id]??1,1,42,settings[id]||{},"none",family&&id);
  const {title,subtitle}=engines[family||id];
  const pieces=(poses[id]||rest)(result);
  // Only the first version of a family gets a card in the readme.
  const first=!family || Object.keys(forms[family])[0]===id;
  return {id,title,first,goal:family==="ferry"?"Move the gap":subtitle,parts:pieces.map(piece=>{
    const {v,f,color}=G.assemble(piece);
    return {v:v.map(p=>p.map(x=>+x.toFixed(4))),f,color};
  })};
})));
