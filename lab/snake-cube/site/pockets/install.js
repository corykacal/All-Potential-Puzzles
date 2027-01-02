// Put Pockets into a copy of the website: node install.js <docs folder> [--tests <repository root>]
// Copies the family's own files and adds a few lines to shared ones. The edits
// insert whole lines next to a line that stays as it is. One edit, in
// tilt-play.js, extends a condition. So the script can run before or after other
// installers, and a second run changes nothing.
"use strict";
const fs=require("node:fs"), path=require("node:path");

const own=[ // [file here, name in docs]
  ["../../pockets/pockets.js","pockets-game.js"],
  ["../../pockets/pockets-shapes.js","pockets-shapes.js"],
  ["../../pockets/pockets-mesh.js","pockets-mesh.js"],
  ["pockets.js"],["pockets-art.js"],["pockets-play.js"],["pockets.css"],
  ["../../pictures/icon-pockets.png","icons/pockets.png"] // from pockets/render_pockets.py, skipped until it exists
];
const after="after", before="before";
// [file, unique text of this edit, where, the line to stand next to, new lines]
const edits=[
  ["index.html",'href="pockets.css"',after,/^  <link rel="stylesheet" href="play\.css">$/,
    '  <link rel="stylesheet" href="pockets.css">'],
  ["index.html",'src="pockets.js"',after,/^  <script defer src="quilt\.js"><\/script>$/,
    ["pockets-game","pockets-shapes","pockets-mesh","pockets","pockets-art"].map(f=>'  <script defer src="'+f+'.js"></script>').join("\n")],
  ["index.html",'src="pockets-play.js"',after,/^  <script defer src="quilt-play\.js"><\/script>$/,
    '  <script defer src="pockets-play.js"></script>'],
  ["index.html",'id="pocketsPanel"',before,/^        <div id="quiltPanel" hidden>$/,
`        <div id="pocketsPanel" hidden>
          <div id="pocketsPad" role="group" aria-label="Roll the cube. Each arrow shows the side that lands.">
            <button id="pocketsLeft" aria-label="Turn the cube left on the star" title="Turn left" aria-keyshortcuts="Shift+ArrowLeft"><svg viewBox="0 0 24 24" aria-hidden="true"><path fill="none" stroke="currentColor" stroke-width="2.5" d="M5 4v6h6M5.6 9.6A7.5 7.5 0 1 1 5 15"/></svg></button>
            <button data-way="0" aria-keyshortcuts="ArrowUp"></button>
            <button id="pocketsRight" aria-label="Turn the cube right on the star" title="Turn right" aria-keyshortcuts="Shift+ArrowRight"><svg viewBox="0 0 24 24" aria-hidden="true"><path fill="none" stroke="currentColor" stroke-width="2.5" d="M19 4v6h-6M18.4 9.6A7.5 7.5 0 1 0 19 15"/></svg></button>
            <button data-way="3" aria-keyshortcuts="ArrowLeft"></button>
            <div id="pocketsTop" role="img"></div>
            <button data-way="1" aria-keyshortcuts="ArrowRight"></button>
            <div id="pocketsUnder" role="img"></div>
            <button data-way="2" aria-keyshortcuts="ArrowDown"></button>
          </div>
          <div id="pocketsSide">
            <strong id="pocketsCount"></strong>
            <ul id="pocketsRow" aria-label="Pockets"></ul>
            <div id="pocketsActions">
              <button id="pocketsUndo" aria-keyshortcuts="Control+Z">Undo</button>
              <button id="pocketsHint">Hint</button>
              <button id="pocketsRestart">Restart</button>
            </div>
          </div>
          <p id="pocketsBoard" class="access"></p>
        </div>`],
  ["workshop.js","new PocketsPlay",after,/^  const quiltPlay=new QuiltPlay\(/,
    "  const pocketsPlay=new PocketsPlay(player,viewer);"],
  ["workshop.js",'if (family==="pockets") { viewer',after,/^    if \(family==="quilt"\) \{ viewer\.yaw/,
    '    if (family==="pockets") { viewer.yaw=.28;viewer.pitch=1.02;viewer.factor=1.24; }'],
  ["workshop.js","    pockets:\"",after,/^  const notes=\{$/,
    '    pockets:"Choose the fewest rolls a solution needs, the number of posts and the size of the board. A new seed only moves the pegs and posts.",'],
  ["workshop.js","pocketsPlay.render",after,/^    const playingQuilt=quiltPlay\.render\(/,
    "    const playingPockets=pocketsPlay.render(result,view);"],
  ["workshop.js","if (playingPockets) return;",after,/^    if \(tiltPlay\.render\(result,view\).*\) return;$/,
    "    if (playingPockets) return;"],
  // Never hide the Try it tab here, not even for a moment: it would lose focus.
  ["tilt-play.js",'family!=="pockets"',"extend",/data-val="try"\]'\)\.hidden=.*;$/,' && r.recipe.family!=="pockets"'],
  ["workshop.js",'family==="pockets"?l.side',before,/^      family==="quilt"\?l\.rows/,
    '      family==="pockets"?l.side+" × "+l.side+" board · 6 pegs · "+engines.pockets.posts(l)+(engines.pockets.posts(l)===1?" post":" posts"):'],
  ["workshop.js","engines.pockets.paint(r)",before,/^    if \(family==="tilt"\) \{$/,
    '    if (family==="pockets") engines.pockets.paint(r);'],
  ["motion.js",'family==="pockets"',before,/^    if \(recipe\.family==="dials"\) return dials\(/,
    '    if (recipe.family==="pockets") return PuzzleLab.engines.pockets.pose(result,step,t);'],
  ["player.js",'family==="pockets"',after,/^    measure\(result\) \{$/,
    '      if (this.family==="pockets") return PuzzleLab.engines.pockets.bounds(result);'],
  ["labels.js",'family==="pockets"',before,/^    \} else if \(family==="roll"\) \{$/,
    '    } else if (family==="pockets") {\n      lines.push("START ON THE STAR","ROLL OVER THE EDGES","FILL ALL SIX");'],
  ["play-steps.js",'case "pockets"',before,/^      case "sliders": return \[$/,
`      case "pockets": return [
        "Copy Start: pegs and posts on the board. Put the cube on the star, star pocket down, any way round. It clicks in.",
        "Roll the cube over one edge onto the next square. Never lift it or slide it. Posts block the way.",
        "To take a peg, land its own empty pocket on it. No other side fits there. A bare square takes any side.",
        "Roll back whenever you like. Win when all six pockets are full and the cube is whole."
      ];`],
  ["diagrams.js",'family==="pockets"',after,/^    const family=r\.recipe\.family;$/,
    '    if (family==="pockets") {PocketsArt.show(r,container);return;}'],
  ["challenge-pdf.js",'family==="pockets"',before,/^    if \(family==="blackout" && svgs\.length!==2\)/,
    '    if (family==="pockets" && svgs.length!==2) throw Error("Pockets needs both Start and Win diagrams. Regenerate the challenge sheet.");'],
  ["workshop.css","[data-icon=pockets]",after,/^\[data-icon=quilt\]\{/,
    '[data-icon=pockets]{--icon:url("icons/pockets.png")}']
];
// The repository's own tests list every family. Used with --tests only.
const tests=[
  ["test_play_steps.js",'check("pockets")',before,/^assert\.deepEqual\(covered,/,
    'assert.match(check("pockets"),/star pocket down, any way round.*over one edge.*own empty pocket.*bare square.*all six pockets are full/);'],
  ["test_kits.js",'check("pockets"',after,/^check\("roll",undefined,2\);$/,
    'check("pockets",undefined,12);'],
  ["test_pdf.js",'["pockets"',after,/^  jobs\.push\(\["toggles",undefined,\{rule:"Shell"\}\]\);$/,
    '  jobs.push(["pockets"],["pockets",undefined,{side:5}]);']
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
    if (where==="extend") rows[at[0]]=rows[at[0]].replace(/;$/,()=>text+";");
    else rows.splice(at[0]+(where===after?1:0),0,...text.split("\n"));
    done.push([name,file+": "+key]);
  }
  for (const name of new Set(done.map(d=>d[0]))) fs.writeFileSync(name,files.get(name).rows.join(files.get(name).eol));
  return done.map(d=>d[1]);
}
function install(docs,root) {
  // Shared files first. If one of them has changed, nothing is copied.
  const done=[...patch(docs,edits),...(root?patch(root,tests):[])];
  for (const [from,to=from] of own) {
    const source=path.join(__dirname,from), target=path.join(docs,to);
    if (/\.png$/.test(from) && !fs.existsSync(source)) continue;
    const data=fs.readFileSync(source);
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
