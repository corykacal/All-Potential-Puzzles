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
