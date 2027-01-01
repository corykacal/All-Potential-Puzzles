// Printable files from the same parts the page shows. In memory unless a path is given.
//
//   const {stl,threeMF,save}=require("./export.js")
//   stl(parts) threeMF(parts)   Uint8Array of one laid-out plate in print pose
//   save(parts,"kit.3mf")       writes .stl or .3mf by extension, returns the size
//
// Every part passes PuzzleGeometry.check on the way, so a leak throws here.
// Pass engine parts from generate(), not assembled ones.
"use strict";
require("../../docs/geometry.js"); require("../../docs/three-mf.js");
const plate=parts=>PuzzleGeometry.plate(parts);
const stl=parts=>new Uint8Array(PuzzleGeometry.stl(plate(parts)));
const threeMF=parts=>puzzle3mf(plate(parts));
function save(parts,file) {
  const kind=/\.(stl|3mf)$/i.exec(file)?.[1].toLowerCase();
  if (!kind) throw Error("Name a .stl or .3mf file");
  const bytes=kind==="stl"?stl(parts):threeMF(parts);
  require("node:fs").writeFileSync(file,bytes);
  return bytes.length;
}
module.exports={stl,threeMF,save};
