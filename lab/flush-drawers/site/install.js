// Put Drawers into a copy of the website: node install.js <docs folder> [--tests <repository root>]
// Copies the puzzle's own files and adds a few lines to shared ones. Each edit inserts
// whole lines next to a line that stays, except one that replaces a line of workshop.js.
// All places are looked up before anything is written, and a second run changes nothing.
"use strict";
const fs = require("node:fs"), path = require("node:path");

const own = [ // [file here, name in docs, how the text changes]
  ["../rules.js", "crossed-rules.js"], ["../window.js", "crossed-window.js"],
  ["../kits-drawers.json", "drawers-kits.js", s => "// Made by install.js from the stored kits.\nglobalThis.DrawersKits = " + s.trim() + ";\n"],
  ["../drawers-parts.js", "drawers-parts.js"], ["drawers.js"], ["drawers-play.js"], ["drawers.css"],
  ["icon.png", "icons/drawers.png"]
];
const after = "after", before = "before", instead = "instead";
// [file, unique text of this edit, where, the line to stand next to, new lines]
const edits = [
  ["index.html", 'href="drawers.css"', after, /^  <link rel="stylesheet" href="rig-play\.css">$/, '  <link rel="stylesheet" href="drawers.css">'],
  ["index.html", 'src="drawers.js"', after, /^  <script defer src="keybunch\.js"><\/script>$/,
    ["crossed-rules", "crossed-window", "drawers-kits", "drawers-parts", "drawers"].map(f => '  <script defer src="' + f + '.js"></script>').join("\n")],
  ["index.html", 'src="drawers-play.js"', after, /^  <script defer src="rig-play\.js"><\/script>$/, '  <script defer src="drawers-play.js"></script>'],
  ["workshop.js", "new DrawersPlay(", after, /^  const rigPlay=new RigPlay\(player,viewer\);$/, "  const drawersPlay=new DrawersPlay(player,viewer);"],
  // Drawers has its own way to play, so the shared list of moves stays away from it.
  ["workshop.js", "drawersPlay.render(", instead, /^    const playingRig=rigPlay\.render\(result,view\);$/,
    '    const playingDrawers=drawersPlay.render(result,view);\n    const playingRig=rigPlay.render(result,playingDrawers?"own":view) || playingDrawers;'],
  ["workshop.css", "[data-icon=drawers]", after, /^\[data-icon=keybunch\]\{/, '[data-icon=drawers]{--icon:url("icons/drawers.png")}']
];
// The repository's own tests list every family. Used with --tests only.
const tests = [
  ["test_play_steps.js", 'check("drawers")', before, /^assert\.deepEqual\(covered,/,
    'assert.match(check("drawers"),/three drawers shut.*one bar or one drawer.*pin has met a wall.*lift out the ruby/);']
];

function patch(folder, list) {
  const files = new Map(), done = [];
  for (const [file, key, where, line, text] of list) {
    const name = path.join(folder, file);
    if (!files.has(name)) {
      const source = fs.readFileSync(name, "utf8"), eol = source.includes("\r\n") ? "\r\n" : "\n";
      files.set(name, {eol, rows: source.split(eol)});
    }
    const {rows} = files.get(name);
    if (rows.some(row => row.includes(key))) continue;
    const at = rows.map((row, i) => line.test(row) ? i : -1).filter(i => i >= 0);
    if (at.length !== 1) throw Error(file + ": expected one line like " + line + ", found " + at.length + ". No shared file was changed.");
    rows.splice(at[0] + (where === after ? 1 : 0), where === instead ? 1 : 0, ...text.split("\n"));
    done.push([name, file + ": " + key]);
  }
  return {done: done.map(d => d[1]), write: () => { for (const name of new Set(done.map(d => d[0]))) fs.writeFileSync(name, files.get(name).rows.join(files.get(name).eol)); }};
}
function install(docs, root) {
  const shared = [patch(docs, edits), ...(root ? [patch(root, tests)] : [])], done = shared.flatMap(s => s.done);
  for (const s of shared) s.write();
  for (const [from, to = from, change] of own) {
    const source = path.join(__dirname, from), target = path.join(docs, to), data = change ? Buffer.from(change(fs.readFileSync(source, "utf8"))) : fs.readFileSync(source);
    if (fs.existsSync(target) && fs.readFileSync(target).equals(data)) continue;
    fs.mkdirSync(path.dirname(target), {recursive: true});
    fs.writeFileSync(target, data);
    done.push(to);
  }
  return done;
}
module.exports = {install, own, edits, tests};
if (require.main === module) {
  const [docs, flag, root] = process.argv.slice(2);
  if (!docs || !fs.existsSync(path.join(docs, "index.html")) || (flag && (flag !== "--tests" || !root))) {
    console.error("Usage: node install.js <docs folder> [--tests <repository root>]");
    process.exit(1);
  }
  const done = install(docs, root);
  console.log(done.length ? done.join("\n") : "Nothing to change.");
}
