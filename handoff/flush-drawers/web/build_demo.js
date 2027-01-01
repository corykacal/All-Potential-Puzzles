// node build_demo.js <docs folder>  Rebuilds demo.html from demo.src.html and the live scripts.
"use strict";
const fs=require("node:fs"),path=require("node:path");
function page(docs) {
  const find=name=>[__dirname,docs].map(d=>path.join(d,name)).find(fs.existsSync);
  const scripts=["core.js","crossed.js","flush.js","drawers.js"].map(n=>fs.readFileSync(find(n),"utf8").trim()).join("\n");
  const header="data:image/png;base64,"+fs.readFileSync(find("workshop-header.png")).toString("base64");
  return fs.readFileSync(path.join(__dirname,"demo.src.html"),"utf8")
    .replace("{{HEADER}}",()=>header).replace("{{SCRIPTS}}",()=>scripts);
}
module.exports=page;
if (require.main===module) fs.writeFileSync(path.join(__dirname,"demo.html"),page(process.argv[2]||__dirname));
