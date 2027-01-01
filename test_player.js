// Step the real player with a deterministic browser clock and no disk output.
"use strict";
const assert=require("node:assert/strict");
const buttons={}, pending=new Map();
let id=0, now=1000;
global.performance={now:()=>now};
global.requestAnimationFrame=fn=>{pending.set(++id,fn);return id;};
global.cancelAnimationFrame=i=>pending.delete(i);
global.matchMedia=()=>({matches:false});
global.document={
  addEventListener(){},
  getElementById(key) {
    return buttons[key]??={classList:{add(){},remove(){},toggle(){}}};
  }
};
for (const file of ["geometry","core","breakwater","motion","viewer","player"]) require("./docs/"+file+".js");
const result=PuzzleLab.generate("breakwater");
const player=new SolutionPlayer({set(){}});
function step(ms) {
  now+=ms;
  const callbacks=[...pending.values()];
  pending.clear();
  for (const fn of callbacks) fn(now);
}
player.start(result);
buttons.play.onclick();
step(90);
assert.ok(player.cursor>0 && player.cursor<1);
buttons.next.onclick();
assert.equal(player.cursor,1);
assert.equal(pending.size,0);
buttons.next.onclick();
buttons.next.onclick();
assert.equal(player.cursor,3);
buttons.previous.onclick();
assert.equal(player.cursor,2);
step(600);
assert.equal(player.cursor,2);
buttons.next.onclick();
step(100);
assert.ok(player.cursor>2 && player.cursor<3);
buttons.next.onclick();
assert.equal(player.cursor,3);
for (let i=4;i<=player.last;i++) {
  buttons.next.onclick();
  assert.equal(player.cursor,i);
}
assert.equal(buttons.next.textContent,"Restart");
buttons.next.onclick();
assert.equal(player.cursor,0);
assert.equal(buttons.previous.disabled,true);
assert.equal(pending.size,0);
console.log("Rapid stepping, in-flight snapping, direction changes and restart passed.");

// Tilt practice accepts the next input at the previous move's destination.
// Switching to the guide must preserve both that position and the camera.
for (const file of ["tilt-mesh","tilt","tilt-play"]) require("./docs/"+file+".js");
const get=document.getElementById;
get("tiltPad").children=Array.from("URDL",edge=>({
  dataset:{edge},textContent:edge,classList:{add(){},remove(){}}
}));
get("views").querySelector=()=>get("try");
get("preview").addEventListener=(_,fn)=>{buttons.preview.key=fn;};
for (const id of ["tiltFromStart","tiltFromHere"]) get(id).setAttribute=()=>{};
const trial=new TiltPlay(player), original=PuzzleLab.generate("tilt"), tilt=PuzzleLab.engines.tilt.forLayout(original.layout);
assert.equal(trial.render(original,"try"),true);
const frame=player.frame;
trial.edges[1].onclick();
step(80);
assert.ok(player.cursor>0 && player.cursor<1);
buttons.preview.key({key:"ArrowUp",preventDefault(){}});
assert.equal(pending.size,1);
assert.strictEqual(player.frame,frame);
const reached=tilt.slide(tilt.slide(original.layout.start,"R"),"U");
assert.deepEqual(trial.position,reached);
buttons.tiltHint.onclick();
assert.equal(pending.size,0);
assert.equal(buttons.instruction.textContent,"Try lowering the "+tilt.solve(reached)[0].toLowerCase()+" edge.");
assert.equal(trial.render(original,"solve"),true);
assert.deepEqual(player.steps[0].state,reached);
assert.strictEqual(player.frame,frame);
assert.deepEqual(player.steps.at(-1).state,original.layout.goal);
buttons.tiltFromStart.onclick();
assert.deepEqual(player.steps[0].state,original.layout.start);
trial.render(original,"try");
assert.deepEqual(trial.position,reached);
buttons.tiltRestart.onclick();
assert.deepEqual(trial.position,original.layout.start);
trial.render(PuzzleLab.generate("tilt",1,0),"try");
assert.notStrictEqual(player.frame,frame);
assert.equal(trial.render(result,"start"),false);
assert.ok(buttons.try.hidden && buttons.tiltPanel.hidden && buttons.tiltOrigin.hidden);
console.log("Tilt practice, position hints, camera, recovery guide and restart passed.");

// A turn splitting Loop cannot enter the undo history. A rapid sequence
// of legal clicks advances from the last accepted stop, even while the
// previous knob is moving or an invalid attempt is turning back.
for (const file of ["lettering","engrave","toggles","loop-mesh","loop","turn-play"]) require("./docs/"+file+".js");
document.createElement=()=>({setAttribute(){},classList:{add(){},remove(){}}});
get("turnTargets").replaceChildren=get("turnTargets").setAttribute=()=>{};
const game=PuzzleLab.generate("loop",3), controller=new TurnPlay(player,player.viewer);
const recipe=JSON.stringify(game.recipe);
assert.equal(controller.render(game,"try"),true);
const wrong=controller.cells.findIndex(i=>(game.layout.start^game.layout.goal)&(1<<i));
controller.buttons[wrong].onclick();
step(80);
assert.ok(player.running);
assert.equal(controller.state,game.layout.start);
assert.equal(controller.history.length,0);
assert.match(buttons.instruction.textContent,/two loops/);
for (const i of game.path) {
  controller.buttons[controller.cells.indexOf(i)].onclick();
  step(80);
  assert.equal(pending.size,1);
}
assert.equal(controller.state,game.layout.goal);
assert.equal(buttons.turnHint.disabled,true);
assert.match(buttons.instruction.textContent,/You win/);
buttons.turnUndo.onclick();
buttons.turnHint.onclick();
assert.equal(pending.size,0);
assert.equal(controller.history.length,9);
buttons.turnRestart.onclick();
assert.equal(controller.state,game.layout.start);
assert.equal(controller.history.length,0);
assert.equal(JSON.stringify(game.recipe),recipe);
assert.equal(controller.render(result,"start"),false);
assert.equal(buttons.turnTargets.hidden,true);
assert.equal(player.viewer.onProject,null);
console.log("Loop rejected turns, rapid play, undo, hint and restart passed.");

// All same-size tiles can be tapped, including the ones that would break
// the rule. Failed turns should explain why and leave no trace in history.
for (const [rule,bad,warning] of [["Restricted",[3],/each gets just one/],
    ["Open",[0,1,2],/middle empty/],["Shell",[3,4,5],/facing out/]]) {
  const r=PuzzleLab.generate("toggles",1,1,42,{rule});
  const original=JSON.stringify(r.recipe);
  assert.ok(controller.render(r,"try"));
  assert.equal(controller.history.length,0);
  for (const i of bad) { controller.buttons[i].onclick(); step(55); }
  assert.match(buttons.instruction.textContent,warning);
  assert.deepEqual(controller.history,bad.slice(0,-1));
  assert.equal(player.steps[0].state,player.steps.at(-1).state);
  buttons.turnRestart.onclick();
  for (const i of r.path) {
    const before=controller.state;
    controller.buttons[i].onclick();
    assert.equal(before^(1<<i),controller.state);
    const mid=PuzzleMotion.pose(player.result,1,.5);
    assert.equal(mid.length,7);
    assert.deepEqual(mid.filter(p=>p.center[2]>14).map(p=>p.name),[r.parts[i+1].name]);
    step(80);
    if (controller.history.length===1) {
      controller.buttons[i].onclick();
      assert.match(buttons.instruction.textContent,/already points away/);
      assert.equal(controller.history.length,1);
      controller.render(r,"solve");
      controller.render(r,"try");
      assert.equal(controller.state,before^(1<<i));
    }
  }
  assert.match(buttons.instruction.textContent,/You win/);
  buttons.turnUndo.onclick();
  buttons.turnHint.onclick();
  assert.equal(controller.history.length,5);
  assert.match(buttons.instruction.textContent,/highlighted tile/);
  assert.equal(JSON.stringify(r.recipe),original);
}
assert.equal(controller.render(result,"start"),false);
assert.equal(player.viewer.onProject,null);
console.log("All three Toggles rules, rejection, one-tile poses, resume, rapid play and hints passed.");

for (const file of ["quilt-search","quilt-mesh","quilt-motion","quilt","quilt-play"])
  require("./docs/"+file+".js");
const practice=new QuiltPlay(player);
get("diagrams").querySelector=()=>({cloneNode:()=>({setAttribute(){},getAttribute:()=>"Win"})});
get("quiltGoal").replaceChildren=()=>{};
for (const id of ["quiltRows","quiltCols"]) {
  get(id).replaceChildren=()=>{};
  get(id).append=()=>{};
}
for (const cols of [3,4]) for (const sweeps of ["Neighbors","Single"]) {
  const r=PuzzleLab.generate("quilt",3,1,42,{cols,sweeps}), original=JSON.stringify(r.recipe);
  assert.ok(practice.render(r,"try"));
  const frame=player.frame;
  assert.equal(practice.buttons.size,sweeps==="Single"?cols+3:2*cols+4);
  practice.buttons.get("Column 2").onclick();
  step(60);
  assert.ok(player.running);
  const state=practice.state;
  buttons.quiltHint.onclick();
  assert.equal(pending.size,0);
  practice.render(r,"win");
  practice.render(r,"try");
  assert.equal(practice.state,state);
  buttons.quiltUndo.onclick();
  assert.equal(practice.state,0);
  for (const move of r.path) {
    practice.buttons.get(PuzzleLab.engines.quilt.name(move)).onclick();
    step(55);
    assert.strictEqual(player.frame,frame);
    assert.equal(pending.size,1);
  }
  assert.equal(practice.state,r.layout.goal);
  assert.match(buttons.instruction.textContent,/You win! Shortest/);
  assert.ok(buttons.quiltHint.disabled);
  buttons.quiltUndo.onclick();
  buttons.quiltHint.onclick();
  assert.equal(buttons.instruction.textContent,PuzzleLab.engines.quilt.action(r.path.at(-1)));
  buttons.quiltRestart.onclick();
  assert.equal(practice.state,0);
  assert.equal(practice.history.length,0);
  assert.equal(JSON.stringify(r.recipe),original);
}
assert.equal(practice.render(result,"try"),false);
assert.ok(buttons.quiltPanel.hidden);
console.log("Quilt hints, rapid sweeps, undo, resume, camera, restart and recipe isolation passed.");
