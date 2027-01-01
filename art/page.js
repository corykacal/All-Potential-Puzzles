// Load the page's own scripts in the page's order, up to the first that needs a browser.
"use strict";
const fs=require("node:fs"), path=require("node:path"), docs=path.join(__dirname,"../docs");
const page=fs.readFileSync(path.join(docs,"index.html"),"utf8");
for (const [,file] of page.matchAll(/<script defer src="([^"]+)"/g)) {
  if (file==="viewer.js") break;
  require(path.join(docs,file));
}
