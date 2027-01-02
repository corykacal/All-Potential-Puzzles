// Put Snake into a copy of the website: node install.js <docs folder> [--tests <repository root>]
// Copies the family's own files and adds lines to shared ones, each next to a
// line that stays as it is. So it can run before or after other installers, a
// second run changes nothing, and a line it does not recognise stops it.
"use strict";
const fs=require("node:fs"), path=require("node:path");

// The drawing panel searches in a worker built from scripts on the page. These
// two are wrapped in a function, so that it can read their source.
const wrap=text=>"(globalThis.SnakeCode??=[]).push(function() {\n"+text.trimEnd()+"\n});\nSnakeCode.at(-1)();\n";
const own=[ // [file here, name in docs, change]
  ["../../shape-snake/snake.js","snake-search.js",wrap],
  ["../../shape-snake/snake-motion.js","snake-motion.js",wrap],
  ["../../shape-snake/snake-mesh.js","snake-mesh.js"],
  ["snake-catalog.js"],["snake.js"],["snake-pictures.js"],["snake-play.js"],["snake.css"],["icons/snake.png"]
];
const after="after", before="before", script=f=>'  <script defer src="'+f+'.js"></script>';
// [file, unique text of this edit, where, the line to stand next to, new lines]
const edits=[
  ["index.html",'href="snake.css"',after,/^  <link rel="stylesheet" href="play\.css">$/,'  <link rel="stylesheet" href="snake.css">'],
  ["index.html",'src="snake.js"',after,/^  <script defer src="quilt\.js"><\/script>$/,
    ["snake-search","snake-mesh","snake-motion","snake-catalog","snake","snake-pictures"].map(script).join("\n")],
  ["index.html",'src="snake-play.js"',after,/^  <script defer src="quilt-play\.js"><\/script>$/,script("snake-play")],
  // A new picture shows at once what it is, in the Win view.
  ["workshop.js","new SnakePlay",after,/^  const quiltPlay=new QuiltPlay\(/,
    '  const snakePlay=new SnakePlay(()=>{if (!["exploded","plate"].includes(view)) view="win";fields(read("printFields"));resetView();schedule(20);});'],
  ["workshop.js",'if (family==="snake") { viewer',after,/^    if \(family==="quilt"\) \{ viewer\.yaw/,
    '    if (family==="snake") { viewer.yaw=engines.snake.view.yaw;viewer.pitch=engines.snake.view.tilt; }'],
  ["workshop.js",'    snake:engines',after,/^  const notes=\{$/,
    '    snake:engines.snake.page.note,'],
  ["workshop.js","snakePlay.params",after,/^    return \{\.\.\.read\("fields"\),\.\.\.read\("printFields"\),$/,
    '      ...(family==="snake"?snakePlay.params:{}),'],
  ["workshop.js","snakePlay.panel",after,/^    if \(family==="breakwater"\) values=\{\.\.\.values,mode:dotMode\};$/,
    '    values={...values,...snakePlay.panel(family==="snake")};'],
  ["workshop.js","snakePlay.levels",after,/^      family==="quilt" && p\.target!=="By difficulty";$/,
    '    if (family==="snake") snakePlay.levels(level);'],
  ["workshop.js",'family==="snake"?r.info',before,/^      \(l\.side\|\|5\)\+" × "\+\(l\.side\|\|5\)/,'      family==="snake"?r.info:'],
  ["workshop.js",'family==="snake"?r.kitNote',before,/^      family==="comb"\?"Reuse the tray\./,'      family==="snake"?r.kitNote:'],
  ["workshop.js","r.scoreNote",before,/^    if \(r\.difficultyNote && expert\)/,
    '    if (r.scoreNote) $("scoreNote").textContent=r.scoreNote;'],
  ["workshop.js","engines.snake.exploded",before,/^      view==="exploded"\?\(family==="blocks"/,
    '      view==="exploded" && family==="snake"?engines.snake.exploded(result):'],
  ["workshop.js","snakePlay.restore",after,/^    \$\("printSettings"\)\.open=/,
    '    if (family==="snake") {snakePlay.restore(r.recipe.params);expert=false;}'],
  ["workshop.js",'?"Red cubes":',before,/^    r\.parts\.forEach\(\(p,i\)=>\$\("parts"\)\.add\(new Option\(p\.name,i\)\)\);$/,
    '    if (family==="snake") for (const c of ["red","blue"]) $("parts").add(new Option((c==="red"?"Red cubes":"Blue cubes")+" · "+r.parts.filter(p=>p.name.endsWith(c)).length+" parts",c));'],
  ["workshop.js",'["red","blue"].includes(key)',before,/^    return key==="-1"\?result\.plate:\[result\.parts\[Number\(key\)\]\];$/,
    '    if (["red","blue"].includes(key)) return G.plate(result.parts.filter(p=>p.name.endsWith(key)));'],
  ["player.js","engines.snake.bounds",after,/^    measure\(result\) \{$/,
    '      if (this.family==="snake") return PuzzleLab.engines.snake.bounds(result);'],
  ["player.js","engines.snake.shade",after,/^        if \(i && !samePose\(prior\.parts\[j\],frame\.parts\[j\]\)\) mesh\.color=brighten/,
    '        if (this.family==="snake") mesh.color=PuzzleLab.engines.snake.shade(this.result,i,t,j);'],
  ["motion.js",'family==="snake"',after,/^    const \{walkthrough,recipe\}=result;$/,
    '    if (recipe.family==="snake") return PuzzleLab.engines.snake.pose(result,step,t);'],
  ["labels.js","engines.snake.identify",after,/^    if \(family==="blackout"\) return BlackoutMesh\.identify\(result,recipe\);$/,
    '    if (family==="snake") return PuzzleLab.engines.snake.identify(result,recipe);'],
  ["play-steps.js",'case "snake"',before,/^      case "sliders": return \[$/,
'      case "snake": return PuzzleLab.engines.snake.page.steps(result);'],
  ["diagrams.js",'family==="snake"',after,/^    const family=r\.recipe\.family;$/,
    '    if (family==="snake") {SnakePictures.show(r,container);return;}'],
  ["challenge-pdf.js",'family==="snake"',before,/^    if \(family==="blackout" && svgs\.length!==2\)/,
    '    if (family==="snake" && svgs.length!==2) throw Error("Snake needs both Start and Win pictures. Regenerate the challenge sheet.");'],
  ["workshop.css","[data-icon=snake]",after,/^\[data-icon=quilt\]\{/,'[data-icon=snake]{--icon:url("icons/snake.png")}']
];
// The repository's own tests list every family, and the icon shows the finished
// heart in its tray instead of the brick. Used with --tests only.
const tests=[
  ["art/icon_models.js","  snake(r)",after,/^const poses=\{$/,
    "  // The finished picture, lying in its tray. Every snake starts as the same brick.\n  snake(r) { return SnakeMesh.pose(r.parts,r.entry,r.recipe.params,'tray'); },"],
  ["art/render_workshop_icons.py",'"snake": (',after,/^ANGLES = \{/,'    "snake": (52, 0, -15),'],
  ["test_play_steps.js",'check("snake")',before,/^assert\.deepEqual\(covered,/,
    'assert.match(check("snake"),/solid brick, 4 × 3 × 3.*stays on the cord.*pull that joint one cube apart.*Win when all 36 cubes make the heart/);'],
  ["test_pdf.js",'["snake"',after,/^  jobs\.push\(\["toggles",undefined,\{rule:"Shell"\}\]\);$/,
    '  jobs.push(["snake"],["snake",undefined,{shape:"Giraffe"}],["snake",undefined,{shape:"Chair"}]);']
];

function patch(folder,list) {
  // Look at every place first, so that a failure leaves all files as they were.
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
    rows.splice(at[0]+(where===after?1:0),0,...text.split("\n"));
    done.push([name,file+": "+key]);
  }
  for (const name of new Set(done.map(d=>d[0]))) fs.writeFileSync(name,files.get(name).rows.join(files.get(name).eol));
  return done.map(d=>d[1]);
}
function install(docs,root) {
  // Shared files first. If one of them has changed, nothing is copied.
  const done=[...patch(docs,edits),...(root?patch(root,tests):[])];
  for (const [from,to=from,change] of own) {
    let data=fs.readFileSync(path.join(__dirname,from));
    if (change) data=Buffer.from(change(data.toString("utf8")));
    const target=path.join(docs,to);
    if (fs.existsSync(target) && fs.readFileSync(target).equals(data)) continue;
    fs.mkdirSync(path.dirname(target),{recursive:true});
    fs.writeFileSync(target,data);
    done.push(to);
  }
  return done;
}
module.exports={install,own,edits,tests};
if (require.main===module) {
  const [docs,flag,root]=process.argv.slice(2);
  if (!docs || !fs.existsSync(path.join(docs,"index.html")) || (flag && (flag!=="--tests" || !root))) {
    console.error("Usage: node install.js <docs folder> [--tests <repository root>]");
    process.exit(1);
  }
  const done=install(docs,root);
  console.log(done.length?done.join("\n"):"Nothing to change.");
}
