// node test_play_steps.js — use the actual workshop engines, entirely in memory.
"use strict";
const assert=require("node:assert/strict");
const html=require("node:fs").readFileSync("./docs/index.html","utf8");
for (const [,file] of html.matchAll(/<script[^>]+src="([\w-]+\.js)"/g)) {
  if (file==="viewer.js") break;
  require("./docs/"+file);
}
const covered=new Set();
function check(family,form,params={},mark="none",legacy=false) {
  const result=PuzzleLab.generate(family,1,1,42,params,mark,form,legacy);
  covered.add(family);
  // A challenge sheet should still work when the answer is unavailable.
  for (const key of ["solution","path","walkthrough"])
    Object.defineProperty(result,key,{get(){throw Error("Play steps read "+key);}});
  const steps=playSteps(result);
  assert.equal(steps.length,4);
  for (const step of steps) {
    assert.ok(step && step.length<=135,step);
    assert.doesNotMatch(step,/^\d+[.)]|[\n<>]|undefined|NaN/);
  }
  assert.match(steps.at(-1),/win/i);
  return steps.join(" ");
}

const gap=check("ferry","corners");
assert.match(gap,/top left.*bottom right/);
assert.doesNotMatch(gap,/key|lift/i);
for (const form of ["grips","gate"]) for (const kit of ["Ferry","Generated"]) {
  const text=check("ferry",form,{kit});
  assert.match(text,/round hole.*Lift out P.*flip P/);
  assert.equal(/\blid\b/.test(text),form==="gate");
  assert.equal(text.includes("Match every piece"),kit==="Generated");
}
const fixed=rule=>check("breakwater","posts",{mode:"Fixed dot",rule});
for (const rule of ["Free","Protected"]) {
  const text=fixed(rule);
  assert.match(text,/V-notch.*center.*quarter turn.*one edge open/);
  assert.equal(text.includes("touch no open edge"),rule==="Protected");
  assert.doesNotMatch(text,/puck|lift the dot/i);
}
const moving=check("breakwater","posts",{mode:"Moving dot"});
assert.match(moving,/quarter turn.*lift the dot.*slide one domino.*new gap/i);
assert.doesNotMatch(moving,/puck|open edge|edge open/i);
for (const rule of ["Open","Shell","Restricted"]) {
  const text=check("toggles",undefined,{rule});
  assert.match(text,/toward you.*same pocket.*at least one peg on.*six turns.*away from you/);
  assert.equal(text.includes("exactly one on"),rule==="Restricted");
  assert.equal(text.includes("at least one peg off"),rule==="Shell");
}
assert.match(check("sliders"),/raised grip.*along its length.*inside the tray/);
assert.match(check("blocks"),/4 × 4 × 2.*straight line.*six faces/);
assert.match(check("blocks",undefined,{assembly:"Custom box",width:5,depth:4,height:3,count:5}),/5 pieces.*5 × 4 × 3/);
assert.match(check("dials"),/notches.*round hole.*small cap onto the pin.*gates together.*between the horns/);
assert.match(check("comb"),/plain letters up.*at most four.*underlined letters/);
for (const sweeps of ["Single","Neighbors"]) {
  const text=check("quilt",undefined,{sweeps,cols:4});
  assert.match(text,/tray notch.*top edge, left.*row.*column.*top to bottom.*bottom-left and top-right.*own square.*Win.*\d+ sweeps/);
  assert.equal(text.includes("two neighboring rows or two neighboring columns"),sweeps==="Neighbors");
}
assert.match(check("loop"),/handle at its dot.*one knob a quarter turn.*straight at crossings.*undo.*two handles.*flags.*four.*dots/);
const roll=check("roll");
assert.match(roll,/one-dot.*1 on top.*Any side.*bridge.*roll back.*six-dot.*6 on top/);
assert.doesNotMatch(roll,/notch|facing you/);
assert.match(check("tilt"),/one puck on each circle.*whole tray.*diagonal.*wall.*nudge.*four flags at once/);
assert.match(check("roll",undefined,{},"none",true),/single notch.*bridge.*roll back.*three notches.*on top.*facing you/);
assert.match(check("tilt",undefined,{},"none",true),/V-notch.*one puck in each maze.*solid dots.*whole tray.*diagonally.*wall.*nudge.*four pucks.*rings.*same time/);
assert.match(check("blackout"),/3 loose plates.*flip.*straight through.*no hole/i);
assert.match(check("relay"),/outer two rails.*facing the center.*whole ring is free/);
assert.match(check("relay",undefined,{},"name"),/reset map.*at the dot/);
assert.match(check("snake"),/solid brick, 4 × 3 × 3.*stays on the cord.*pull that joint one cube apart.*Win when all 36 cubes make the heart/);
assert.match(check("stopper"),/hole.*under the lid.*level with the white rim/);
assert.match(check("keybunch"),/gold key.*one at a time.*in your hand/);
assert.deepEqual(covered,new Set(Object.keys(PuzzleLab.engines)));
console.log("Four spoiler-free play steps checked for all "+covered.size+" families and their rule variants.");
