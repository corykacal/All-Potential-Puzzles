// Pass the actual workshop solids to Blender on stdout. No intermediate STLs.
"use strict";
for (const file of ["geometry","core","ferry","corners","cargo","gates","harbor","switches",
  "forms","sliders","dials","fastener","blocks","breakwater","wire","relay-motion","relay"])
  require("../docs/"+file+".js");

const versions=["corners","freight","gate","sliders","dials","harbor","switches","canopy","blocks","relay"];
const illustrations=versions.map(id=>{
  const family=Object.keys(PuzzleForms.forms).find(k=>Object.hasOwn(PuzzleForms.forms[k],id));
  const form=family?id:undefined;
  const result=PuzzleLab.generate(family||id,["corners","sliders"].includes(id)?0:1,1,42,{},"none",form);
  const {checker,walkthrough}=result;
  const pieces=checker?walkthrough.at(-1).parts.filter(p=>p.name!=="Small puck"):
    walkthrough[id==="blocks"?walkthrough.length-1:0].parts.slice();
  if (checker) pieces.push({...result.parts[checker.index],center:checker.center});
  const parts=pieces.map(piece=>{
    const {v,f,color}=PuzzleGeometry.assemble(piece);
    return {v:v.map(point=>point.map(x=>+x.toFixed(4))),f,color};
  });
  return {id,parts};
});
process.stdout.write(JSON.stringify(illustrations));
