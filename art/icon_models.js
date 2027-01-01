// Pass the actual workshop solids to Blender on stdout. No intermediate STLs.
"use strict";
const single=process.argv[2];
const setup={
  comb:["geometry","lettering","engrave","core","labels","comb"],
  toggles:["geometry","lettering","engrave","core","toggles"],
  posts:["geometry","reset","core","forms","breakwater"],
  roll:["geometry","core","roll"],
  loop:["geometry","core","loop-mesh","loop"],
  quilt:["geometry","core","quilt-search","quilt-mesh","quilt-motion","quilt"],
  blackout:["geometry","core","blackout-mesh","blackout"],
  tilt:["geometry","core","tilt-mesh","tilt"]
};
if (single && !Object.hasOwn(setup,single)) throw Error("Unknown stand-alone icon");
const sheet=["geometry","reset","core","ferry","corners","grips","gates",
  "forms","sliders","dials","fastener","blocks","breakwater","wire","relay-motion","relay"];
for (const file of single?setup[single]:sheet)
  require("../docs/"+file+".js");

// Keep the two retired slots so existing CSS coordinates remain valid.
const versions=single?[single]:["corners","grips","gate","sliders","dials","posts",null,null,"blocks","relay"];
const illustrations=versions.map(id=>{
  if (!id) return {id,parts:[]};
  const family=Object.keys(globalThis.PuzzleForms?.forms||{}).find(k=>Object.hasOwn(PuzzleForms.forms[k],id));
  const form=family?id:undefined;
  const params=id==="posts"?{board:"7 × 7"}:{};
  const result=PuzzleLab.generate(family||id,["corners","sliders"].includes(id)?0:1,1,42,params,"none",form);
  const {checker,walkthrough}=result;
  let pieces;
  if (id==="blackout") {
    // Fan the loose masks just above the rim. Keep the holes in their
    // original print pose rather than giving away a winning alignment.
    const [tray,...plates]=result.parts, width=plates[0].size[0];
    const rim=tray.center[2]+tray.size[2]/2;
    pieces=[tray,...plates.map((p,i)=>({
      ...p,rotate:-.10*(i+1),invert:false,
      center:[tray.center[0],tray.center[1]+.025*i*width,rim+(.12+.18*i)*width]
    }))];
  } else if (id==="quilt") {
    // Show the actual mid-flip solids across the center row.
    const move={axis:"R",mask:2};
    const after=QuiltMotion.frame(result.parts,result.layout,QuiltSearch.step(result.layout,0,move),"",move);
    pieces=QuiltMotion.pose({walkthrough:[walkthrough[0],after]},1,.39);
  } else if (id==="toggles") {
    // Show the six seated turns. The separate gauges are used one at a time.
    pieces=result.parts.slice(0,7);
  } else if (checker) {
    pieces=walkthrough.at(-1).parts.slice();
    pieces.push({...result.parts[checker.index],center:checker.center});
  } else {
    pieces=walkthrough[id==="blocks"?walkthrough.length-1:0].parts;
  }
  const parts=pieces.map(piece=>{
    const {v,f,color}=PuzzleGeometry.assemble(piece);
    return {v:v.map(point=>point.map(x=>+x.toFixed(4))),f,color};
  });
  return {id,parts};
});
process.stdout.write(JSON.stringify(illustrations));
