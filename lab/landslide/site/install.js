// Put Landslide into a copy of the website: node install.js <docs folder>
// Copies its own files and adds whole lines next to lines that stay as they are, so it can run
// before or after other installers. A second run changes nothing.
"use strict";
const fs=require("node:fs"), path=require("node:path");

const own=[ // [file here, name in docs]
  ["../rules.js","landslide-rules.js"],["../landslide-mesh.js","landslide-mesh.js"],["../landslide.js","landslide.js"],
  ["landslide-page.js"],["landslide-play.js"],["landslide-page.css"],
  ["icon.png","icons/landslide.png"] // skipped until it exists
];
const side=(key,arrow,name,sign)=>'            <button data-side="'+key+'" aria-label="Tip the '+name+' side down" title="Tip '+name+'" aria-keyshortcuts="'+arrow+'">'+sign+"</button>";
// [file, unique text of this edit, where, the line to stand next to, new lines]
const edits=[
  ["index.html",'href="landslide-page.css"',"after",/^  <link rel="stylesheet" href="play\.css">$/,'  <link rel="stylesheet" href="landslide-page.css">'],
  ["index.html",'src="landslide-page.js"',"after",/^  <script defer src="stopper\.js"><\/script>$/,
    ["landslide-rules","landslide-mesh","landslide","landslide-page"].map(f=>'  <script defer src="'+f+'.js"></script>').join("\n")],
  ["index.html",'src="landslide-play.js"',"after",/^  <script defer src="quilt-play\.js"><\/script>$/,'  <script defer src="landslide-play.js"></script>'],
  ["index.html",'id="landslidePanel"',"before",/^        <div id="quiltPanel" hidden>$/,
    ['        <div id="landslidePanel" hidden>','          <div id="landslidePad" role="group" aria-label="Tip one side down">',
      side("B","ArrowUp","back","↑"),side("L","ArrowLeft","left","←"),side("R","ArrowRight","right","→"),side("F","ArrowDown","front","↓"),
      '          </div>','          <div id="landslideActions">','            <strong id="landslideCount"></strong>',
      '            <button id="landslideReset">Start over</button>','            <button id="landslideHint">Hint</button>',
      '            <button id="landslideNext">Next board</button>','            <button id="landslidePhone" aria-pressed="false" hidden>Tilt the phone</button>',
      '          </div>','        </div>'].join("\n")],
  ["workshop.js","new LandslidePlay","after",/^  const quiltPlay=new QuiltPlay\(/,"  const landslidePlay=new LandslidePlay(player,viewer);"],
  ["workshop.js","landslidePlay.render","after",/^    if \(tiltPlay\.render\(result,view\).*\) return;$/,"    if (landslidePlay.render(result,view)) return;"],
  ["motion.js",'family==="landslide"',"before",/^    if \(recipe\.family==="dials"\) return dials\(/,'    if (recipe.family==="landslide") return PuzzleLab.engines.landslide.pose(result,step,t);'],
  ["diagrams.js",'family==="landslide"',"after",/^    const family=r\.recipe\.family;$/,'    if (family==="landslide") {LandslidePage.show(r,container);return;}'],
  ["challenge-pdf.js",'family==="landslide"',"before",/^    if \(family==="blackout" && svgs\.length!==2\)/,
    '    if (family==="landslide" && svgs.length!==2) throw Error("Landslide needs both Start and Win diagrams. Regenerate the challenge sheet.");']
];

function patch(folder,list) {
  // Find every place first, so that a failure leaves all files as they were.
  const files=new Map(), done=[];
  for (const [file,key,where,line,text] of list) {
    const name=path.join(folder,file);
    if (!files.has(name)) {
      const source=fs.readFileSync(name,"utf8"), eol=source.includes("\r\n")?"\r\n":"\n";
      files.set(name,{eol,rows:source.split(eol)});
    }
    const {rows}=files.get(name);
    if (rows.some(row=>row.includes(key))) continue;
    const at=rows.map((row,i)=>line.test(row)?i:-1).filter(i=>i>=0);
    if (at.length!==1) throw Error(file+": expected one line like "+line+", found "+at.length+". No shared file was changed.");
    rows.splice(at[0]+(where==="after"?1:0),0,...text.split("\n"));
    done.push([name,file+": "+key]);
  }
  for (const name of new Set(done.map(d=>d[0]))) fs.writeFileSync(name,files.get(name).rows.join(files.get(name).eol));
  return done.map(d=>d[1]);
}
/** In docs the rules have another name, and the page has loaded them already. */
const content=from=>{
  const data=fs.readFileSync(path.join(__dirname,from));
  return from==="../landslide.js"?Buffer.from(data.toString().replace('{ require("./rules.js");','{ if (!globalThis.Landslide) require("./landslide-rules.js");')):data;
};
function install(docs) {
  const done=patch(docs,edits);
  for (const [from,to=from] of own) {
    const target=path.join(docs,to);
    if (/\.png$/.test(from) && !fs.existsSync(path.join(__dirname,from))) continue;
    const data=content(from);
    if (fs.existsSync(target) && fs.readFileSync(target).equals(data)) continue;
    fs.writeFileSync(target,data); done.push(to);
  }
  return done;
}
module.exports={install,own,edits};
if (require.main===module) {
  const docs=process.argv[2];
  if (!docs || !fs.existsSync(path.join(docs,"index.html"))) { console.error("Usage: node install.js <docs folder>"); process.exit(1); }
  const done=install(docs);
  console.log(done.length?done.join("\n"):"Nothing to change.");
}
