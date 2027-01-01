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
for (const file of ["loop-mesh","loop","loop-play"]) require("./docs/"+file+".js");
document.createElement=()=>({setAttribute(){},classList:{add(){},remove(){}}});
get("loopTargets").replaceChildren=()=>{};
const game=PuzzleLab.generate("loop",3), controller=new LoopPlay(player,player.viewer);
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
assert.equal(buttons.loopHint.disabled,true);
assert.match(buttons.instruction.textContent,/You win/);
buttons.loopUndo.onclick();
buttons.loopHint.onclick();
assert.equal(pending.size,0);
assert.equal(controller.history.length,9);
buttons.loopRestart.onclick();
assert.equal(controller.state,game.layout.start);
assert.equal(controller.history.length,0);
assert.equal(JSON.stringify(game.recipe),recipe);
assert.equal(controller.render(result,"start"),false);
assert.equal(buttons.loopTargets.hidden,true);
assert.equal(player.viewer.onProject,null);
console.log("Loop rejected turns, rapid play, undo, hint and restart passed.");
