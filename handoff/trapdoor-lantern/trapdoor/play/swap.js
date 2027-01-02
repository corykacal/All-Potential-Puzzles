// Put ../logic/trapdoor.js (or the file named) into index.html, unchanged.
"use strict";
const fs = require("fs"), path = require("path"), page = path.join(__dirname,"index.html");
const code = fs.readFileSync(process.argv[2] || path.join(__dirname,"../logic/trapdoor.js"),"utf8");
if (/<\/script/i.test(code)) throw Error("The generator contains a closing script tag");
const html = fs.readFileSync(page,"utf8"), open = '<script id="trapdoor-js">\n';
const a = html.indexOf(open)+open.length, b = html.indexOf("</script>",a);
fs.writeFileSync(page, html.slice(0,a)+code.replace(/\n?$/,"\n")+html.slice(b));
