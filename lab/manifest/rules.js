// A list of rules in, a tray with sliders, one bar and a card out.
//
//   node lab/manifest/rules.js FILE [--out KIT.3mf] [--picture LOOK.png]
//
//   # Three switches. A moves when B is far, whatever C does.
//   A 2
//   B 2
//   C 3
//   A 0-1 when B=1
//   C 1-2 when A=0,1 B=0
//   off B 0-1 when A=1
//
// The first lines name the sliders and how many places each has. Every other
// line is a rule: one slider moves between two neighbouring places while the
// named sliders stand at one of the listed places. `off` gives the tray the
// dock for a rule but leaves the card closed there. All sliders start at place 0
// and the bar comes off when all stand at their last place.
//
// It prints how the puzzle plays and compares the free space of the parts with
// the rules. That check keeps the bar level. A real bar can lean, so read the
// limits in punchcard/README.md before printing.
(() => {
"use strict";
const fs=require("fs"),path=require("path"),root=path.join(__dirname,"../..");
for (const f of ["core","geometry","solid","rig"]) require(root+"/docs/"+f+".js");
require("./punchcard/punchcard.js"); const exact=require("./punchcard/exact.js"),{pushes,solve,wander,decode,rigFor}=Punchcard,M=PunchcardMesh;

function read(text) {
  const names=[],places=[],docks=[],open=[];
  text.split(/\r?\n/).forEach((raw,k)=>{
    const line=raw.replace(/#.*/,"").trim(),no=m=>{ throw Error("Line "+(k+1)+", \""+line+"\": "+m); }; if (!line) return;
    const size=line.match(/^(\w+)\s+(\d+)$/),rule=line.match(/^(off\s+)?(\w+)\s+(\d+)-(\d+)(?:\s+when\s+(.+))?$/);
    if (size) {
      if (docks.length) no("name all sliders before the first rule");
      if (names.includes(size[1])) no("this slider is named twice");
      if (+size[2]<2) no("a slider needs at least two places");
      names.push(size[1]); places.push(+size[2]); return;
    }
    if (/>|->/.test(line)) no("the bar lets a slider go both ways, so a rule cannot be one-way");
    if (!rule) no("expected a slider like \"A 2\" or a rule like \"A 0-1 when B=1\", with one moving slider");
    const at=n=>{ const i=names.indexOf(n); if (i<0) no("no slider is called "+n); return i; },free=at(rule[2]),from=+rule[3],to=+rule[4],need=places.map((m,i)=>i===free?null:Array.from({length:m},(_,v)=>v)),named=new Set();
    if (Math.max(from,to)>=places[free]) no(rule[2]+" has places 0 to "+(places[free]-1));
    if (Math.abs(from-to)!==1) no("one push goes to the next place. Write a longer move as several rules");
    for (const c of rule[5]?rule[5].trim().split(/\s+/):[]) {
      const m=c.match(/^(\w+)=(\d+(?:,\d+)*)$/); if (!m) no("cannot read \""+c+"\""); const i=at(m[1]);
      if (i===free) no(m[1]+" is the slider that moves"); if (named.has(i)) no(m[1]+" appears twice"); named.add(i);
      need[i]=[...new Set(m[2].split(",").map(Number))].sort((a,b)=>a-b); if (need[i].at(-1)>=places[i]) no(m[1]+" has places 0 to "+(places[i]-1));
    }
    docks.push({free,from:Math.min(from,to),to:Math.max(from,to),need}); open.push(rule[1]?0:1);
  });
  if (names.length<2) throw Error("The tray needs at least two sliders");
  if (!docks.length) throw Error("There is no rule yet");
  return {names,spec:{places,docks},open};
}
// What each dock joins in the plastic, next to what its rule says.
function differences(spec,slack=.5) {
  const many=spec.places.reduce((a,b)=>a*b,1),str=u=>decode(spec,u).join(" "),r=exact(M.plan(spec),{slack}),out=[];
  const room=g=>[...r.rooms.get(g)].join(" / ").replace(/,/g," "),key=a=>a.sort().join(" ~ ");
  if (r.rooms.size!==many) out.push("with the bar up the sliders have "+r.rooms.size+" resting states, not "+many);
  spec.docks.forEach((d,e)=>{
    const want=new Set(); for (let u=0;u<many;u++) for (const [,v] of pushes(spec,spec.docks.map((_,i)=>+(i===e)),u)) want.add([u,v].sort((a,b)=>a-b).join());
    const have=r.docks[e]; if (have.length!==want.size || have.some(g=>g.length!==2)) out.push("dock "+(e+1)+" joins "+have.length+" groups of positions, not "+want.size+" pairs");
  });
  if (r.off.length!==1) out.push("the bar comes off at "+r.off.length+" positions, not one");
  return out;
}
function play({names,spec,open}) {
  const r=solve(spec,open),many=spec.places.reduce((a,b)=>a*b,1);
  return {length:r.length,reach:r.reach,many,blind:r.path && r.reach<=600?wander(spec,open):null,steps:(r.path||[]).map(s=>names[spec.docks[s.dock].free]+" to "+decode(spec,s.to)[spec.docks[s.dock].free])};
}
function build({spec,open}) { const plan=M.plan(spec); return {plan,parts:M.parts(plan,open),rig:rigFor(spec,open,plan)}; }
module.exports={read,play,differences,build};

if (require.main===module) {
  const [file,...rest]=process.argv.slice(2),opt=k=>{ const i=rest.indexOf("--"+k); return i<0?null:rest[i+1]; };
  if (!file) { console.log("node lab/manifest/rules.js FILE [--out KIT.3mf] [--picture LOOK.png]"); process.exit(1); }
  let list; try { list=read(fs.readFileSync(file,"utf8")); } catch (e) { console.error(e.message); process.exit(1); }
  const p=play(list);
  console.log(list.names.length+" sliders, "+list.spec.docks.length+" docks, "+list.open.filter(Boolean).length+" holes in the card");
  console.log(p.length===undefined?"No solution. The bar can reach "+p.reach+" of "+p.many+" positions.":"Fewest pushes "+p.length+": "+p.steps.join(", ")+".\nReaches "+p.reach+" of "+p.many+" positions, and every push can be undone, so there are no dead ends."+(p.blind?" Blind play takes about "+Math.round(p.blind)+" pushes.":""));
  const bad=differences(list.spec); console.log(bad.length?"The parts do NOT follow the rules: "+bad.join("; "):"With a level bar the parts follow the rules exactly, also with the bar 0.5 mm thinner on each side.");
  if (bad.length) process.exitCode=1;
  else if (opt("out") || opt("picture")) {
    const k=build(list),G=globalThis.PuzzleGeometry;
    if (opt("out")) { require(root+"/docs/three-mf.js"); const plate=G.plate(k.parts),size=[0,1,2].map(a=>{ let m=0; for (const q of plate) for (const v of q.v) m=Math.max(m,v[a]); return Math.ceil(m); });
      fs.writeFileSync(opt("out"),Buffer.from(globalThis.puzzle3mf(plate))); console.log(opt("out")+": "+plate.length+" parts on a plate of "+size[0]+" x "+size[1]+" mm. Look at it, but do not print it yet: the bar can lean past a stop once the parts are about 0.4 mm lower than drawn."); }
    if (opt("picture")) { const K=require(root+"/lab/engine/look.js"); require(root+"/lab/engine/check.js");
      fs.writeFileSync(opt("picture"),K.picture(["start","win"].map(n=>({parts:k.parts.map(q=>K.move(PuzzleCheck.world(q),k.rig.show[n][q.name]))})),{tilt:38,yaw:-28,width:480})); console.log(opt("picture")); }
  }
}
})();
