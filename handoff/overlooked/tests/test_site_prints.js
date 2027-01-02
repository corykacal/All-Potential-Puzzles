// Every puzzle on the website must come off the printer as its sheet says.
//   node test_site_prints.js
// For each puzzle on offer, at all four levels and with the gaps the page picks for an
// untested printer, slices every part as it lies on the plate. Looks for parts that need
// supports the sheet does not ask for, thin walls, parts that hang over the bed or float
// above it, and parts that touch on the plate and would print as one.
"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {load,rigOf}=require("./lab/engine/load.js"),{faults}=require("./lab/engine/print.js"),{play}=require("./lab/engine/fit.js");
load("relay");                                       // Loads every script of the page.
const retired=new Set(JSON.parse(fs.readFileSync(path.join(__dirname,"docs/workshop.js"),"utf8").match(/retired=new Set\((\[.*?\])\)/)[1]));
const offered=Object.keys(PuzzleLab.engines).filter(id=>!retired.has(id));
assert.ok(offered.length>=7 && offered.includes("relay"),"found only "+offered);
// The cones of the dots on the sides of the die lean 51 degrees over less than 1 mm. The screw
// thread in the cap of Dials is cut at 45 degrees and its corners come out at 48.5.
const lean={roll:53,dials:49};

const ends=v=>[0,1,2].map(i=>v.reduce(([a,b],p)=>[Math.min(a,p[i]),Math.max(b,p[i])],[Infinity,-Infinity]));
// What is wrong with one part. With supports only walls, bed contact and size count.
function problems(part,options={},supports=false) {
  return faults(part,options).faults.filter(f=>!supports || ["thin","bed","size"].includes(f.kind)).map(f=>part.name+": "+f.kind+" "+f.size+" "+f.note);
}
// Parts of one plate that float, sink or stand closer than 1 mm. Round parts may nest, so this
// looks for a straight gap between two outlines in any of 360 directions.
const around=Array.from({length:360},(_,i)=>[Math.cos(i*Math.PI/180),Math.sin(i*Math.PI/180)]);
function crowded(plate) {
  const bad=[],reach=plate.map(p=>around.map(([a,b])=>p.v.reduce((m,q)=>Math.max(m,a*q[0]+b*q[1]),-Infinity)));
  plate.forEach((p,i)=>{
    const low=ends(p.v)[2][0]; if (Math.abs(low)>1e-6) bad.push(p.name+" starts at height "+low.toFixed(3));
    for (let j=0;j<i;j++) if (!around.some((_,k)=>-reach[i][(k+180)%360]-reach[j][k]>=1)) bad.push(p.name+" touches "+plate[j].name);
  });
  return bad;
}

const sliced=new Map(); let parts=0;
for (const family of offered) for (const level of [0,1,2,3]) {
  const gaps=PrintFit.fit(family,PuzzleLab.engines[family].defaults(level,1)).settings;
  const r=PuzzleLab.generate(family,level,1,42,gaps,"none"),name=family+" level "+level;
  const supports=/\bsupports? (beneath|under|below)|removable supports?/i.test(r.print) && !/\bno supports\b/i.test(r.print);
  for (const plate of r.plates) {
    assert.deepEqual(crowded(plate),[],name);
    if (r.bed) for (const [a,b] of ends(plate.flatMap(p=>p.v)).slice(0,2)) assert.ok(b-a<=r.bed+1e-3,name+" hangs over its bed");
  }
  assert.equal(r.plates.flat().length,r.parts.length,name+" lost a part");
  for (const p of r.parts) {
    const key=JSON.stringify([supports,family,p.v.map(q=>q.map(x=>Math.round(x*1e3))),p.f]);
    if (!sliced.has(key)) { sliced.set(key,problems(p,{lean:lean[family]??48},supports)); parts++; }
    assert.deepEqual(sliced.get(key),[],name);
  }
  // The puzzles that carry their own moves: legal ones run free, blocked ones are stopped.
  const rig=rigOf(r);
  if (rig && level<2) { const q=play(r.parts,rig,{walks:1,length:6,limit:30,seed:1}); assert.deepEqual(q.faults,[],name); assert.ok(q.legal>0 && q.blocked>0,name); }
}

// The checks must be able to fail.
const good=PuzzleLab.generate("stopper",0,1,42,{},"none"),block=good.parts.find(p=>!/Box|Floor/.test(p.name)),n=block.v.length,high=ends(block.v)[2][1];
const floating={...block,v:[...block.v,...block.v.map(([x,y,z])=>[x,y,z+high+5])],f:[...block.f,...block.f.map(t=>t.map(i=>i+n))]};
assert.ok(problems(floating).some(x=>/island|overhang|bridge/.test(x)),"a block in mid air was not noticed");
const [a,b]=good.plate,shift=[0,1].map(k=>ends(a.v)[k][0]-ends(b.v)[k][0]);
assert.ok(crowded([a,{...b,v:b.v.map(([x,y,z])=>[x+shift[0],y+shift[1],z])}]).length,"two parts in one place were not noticed");
assert.ok(crowded([{...a,v:a.v.map(([x,y,z])=>[x,y,z+.3])}]).length,"a part above the bed was not noticed");
console.log(offered.length+" puzzles at four levels: "+parts+" different parts print as their sheets say, and no plate is crowded.");
