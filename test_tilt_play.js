// node test_tilt_play.js. Follow a different edge, then recover with just
// the pucks' observed positions. The printable challenge must stay intact.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","core","tilt-mesh","tilt"]) require("./docs/"+name);
const {generate}=PuzzleLab;
for (const size of [0,1,2]) {
  const r=generate("tilt",3,size,42,{},"none");
  const {start,goal}=r.layout;
  const tilt=PuzzleLab.engines.tilt.forLayout(r.layout);
  const original=JSON.stringify([r.recipe,r.path,r.parts.map(p=>p.center),r.solution]);
  const replay=tilt.preview(r,start);
  assert.deepEqual(replay.path,r.path);
  for (const [i,f] of replay.walkthrough.entries())
    assert.deepEqual(f.parts.map(p=>p.center),r.walkthrough[i].parts.map(p=>p.center));
  assert.doesNotMatch(tilt.preview(r,start,[]).walkthrough[0].caption,/win/);
  for (const d of "URDL") {
    const trial=tilt.preview(r,start,[d]);
    const [first,stop]=trial.walkthrough;
    assert.deepEqual(first.state,start);
    assert.deepEqual(stop.state,tilt.slide(start,d));
    assert.equal(tilt.isSettled(stop.state),true);
    assert.strictEqual(stop.parts[0],r.parts[0]);
    stop.parts.forEach((p,i)=>assert.strictEqual(p.v,r.parts[i].v));
    const repeated=tilt.preview(r,stop.state,[d]);
    assert.match(repeated.walkthrough[1].caption,/blocked/);
    assert.deepEqual(repeated.walkthrough[1].state,stop.state);
    for (const step of [0,.5,1]) for (const p of PuzzleLab.engines.tilt.pose(repeated,1,step))
      assert.ok(p.center.every(Number.isFinite));
    const recovery=tilt.preview(r,stop.state);
    assert.deepEqual(recovery.walkthrough[0].parts.map(p=>p.center),stop.parts.map(p=>p.center));
    for (const [i,dir] of recovery.path.entries()) {
      const here=recovery.walkthrough[i].state;
      assert.equal(tilt.solve(here).length,recovery.path.length-i);
      assert.deepEqual(tilt.slide(here,dir),recovery.walkthrough[i+1].state);
    }
    const win=recovery.walkthrough.at(-1);
    assert.deepEqual(win.state,goal);
    assert.match(win.caption,/You win/);
    assert.deepEqual(tilt.preview(r,goal).path,[]);
  }
  for (const bad of [null,[],[0,0,0,0],[99,...goal.slice(1)],goal.map(String)]) {
    assert.equal(tilt.isSettled(bad),false);
    assert.throws(()=>tilt.preview(r,bad),/settled/);
  }
  assert.throws(()=>tilt.preview(r,start,["NE"]),/edge/);
  assert.equal(JSON.stringify([r.recipe,r.path,r.parts.map(p=>p.center),r.solution]),original);
}
console.log("Tilt practice, blocked moves, position recovery and original challenge passed.");
