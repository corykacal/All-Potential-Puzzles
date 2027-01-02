// Put Loom into a copy of the website: node install.js <docs folder> [--tests <repository root>]
// Copies the puzzle's own files and adds whole lines to shared ones, each next to a line that stays.
// All places are looked up before anything is written, and a second run changes nothing.
"use strict";
const fs=require("node:fs"), path=require("node:path");

// In docs/ every file finds the others as globals, also when a test loads the page in Node.
const byName=text=>{
  const from='typeof require === "function" ? require("../flush-drawers/rules.js") : globalThis.CrossedRules';
  if (!text.includes(from)) throw Error("rules.js: the line that loads the shared rules has changed. Nothing was written.");
  return text.replace(from,"globalThis.CrossedRules");
};
const own=[ // [file here, name in docs, how the text changes]
  ["../../flush-drawers/rules.js","crossed-rules.js"], ["../rules.js","loom-rules.js",byName], ["../loom-mesh.js","loom-mesh.js"],
  ["../loom.js","loom-cards.js"], ["../fish.js","loom-fish.js"], ["loom-art.js"], ["loom-page.js"], ["loom-play.js"], ["loom.css"],
  ["icon.png","icons/loom.png"]
];
const after="after", before="before", script=f=>'  <script defer src="'+f+'.js"></script>';
// [file, unique text of this edit, where, the line to stand next to, new lines]
const edits=[
  ["index.html",'href="loom.css"',after,/^  <link rel="stylesheet" href="rig-play\.css">$/,'  <link rel="stylesheet" href="loom.css">'],
  // Drawers brings the same rules file. Whoever comes first loads it.
  ["index.html",'src="crossed-rules.js"',after,/^  <script defer src="keybunch\.js"><\/script>$/,script("crossed-rules")],
  ["index.html",'src="loom-page.js"',before,/^  <script defer src="play-steps\.js"><\/script>$/,
    ["loom-rules","loom-mesh","loom-cards","loom-fish","loom-art","loom-page"].map(script).join("\n")],
  ["index.html",'src="loom-play.js"',before,/^  <script defer src="workshop\.js"><\/script>$/,script("loom-play")],
  ["workshop.js",'family==="loom"',after,/^        family=id; toggleRule="Restricted";.*level=.*;/,'        if (family==="loom") level=0; // the first fish is an easy one'],
  ["workshop.css","[data-icon=loom]",after,/^\[data-icon=keybunch\]\{/,'[data-icon=loom]{--icon:url("icons/loom.png")}']
];
// The repository's own tests list every family. Used with --tests only.
const tests=[
  ["test_play_steps.js",'check("loom")',before,/^assert\.deepEqual\(covered,/,
    'assert.match(check("loom"),/by its head.*Slide a float.*another lane.*whole fish is out/);']
];

// Work the edits out in memory. `read` gives the text of a shared file.
function patch(list,read) {
  const files=new Map(), done=[];
  for (const [file,key,where,line,text] of list) {
    if (!files.has(file)) {
      const source=read(file), eol=source.includes("\r\n")?"\r\n":"\n";
      files.set(file,{eol,rows:source.split(eol),changed:false});
    }
    const entry=files.get(file), {rows}=entry;
    if (rows.some(row=>row.includes(key))) continue;
    const at=rows.map((row,i)=>line.test(row)?i:-1).filter(i=>i>=0);
    if (at.length!==1) throw Error(file+": expected one line like "+line+", found "+at.length+". No shared file was changed.");
    rows.splice(at[0]+(where===after?1:0),0,...text.split("\n"));
    entry.changed=true; done.push(file+": "+key);
  }
  return {done,texts:new Map([...files].filter(([,f])=>f.changed).map(([name,f])=>[name,f.rows.join(f.eol)]))};
}
// The puzzle's own files as they go into docs/. A picture that is not there yet is left out.
function files() {
  return own.filter(([from])=>!/\.png$/.test(from) || fs.existsSync(path.join(__dirname,from))).map(([from,to=from,change])=>{
    const data=fs.readFileSync(path.join(__dirname,from));
    return [to,change?Buffer.from(change(data.toString("utf8"))):data];
  });
}
function install(docs,root) {
  const parts=[[docs,edits],...(root?[[root,tests]]:[])].map(([folder,list])=>({folder,...patch(list,f=>fs.readFileSync(path.join(folder,f),"utf8"))}));
  const copies=files(), done=parts.flatMap(p=>p.done);
  for (const p of parts) for (const [file,text] of p.texts) fs.writeFileSync(path.join(p.folder,file),text);
  for (const [to,data] of copies) {
    const target=path.join(docs,to);
    if (fs.existsSync(target) && fs.readFileSync(target).equals(data)) continue;
    fs.mkdirSync(path.dirname(target),{recursive:true});
    fs.writeFileSync(target,data);
    done.push(to);
  }
  return done;
}
module.exports={install,patch,files,own,edits,tests};
if (require.main===module) {
  const [docs,flag,root]=process.argv.slice(2);
  if (!docs || !fs.existsSync(path.join(docs,"index.html")) || (flag && (flag!=="--tests" || !root))) {
    console.error("Usage: node install.js <docs folder> [--tests <repository root>]");
    process.exit(1);
  }
  const done=install(docs,root);
  console.log(done.length?done.join("\n"):"Nothing to change.");
}
