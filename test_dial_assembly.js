// Run node test_dial_assembly.js from the repository root. No files are written.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","lettering","engrave","labels","core","dials","fastener","motion","dial-assembly","viewer"])
  require("./docs/"+name+".js");
const G=PuzzleGeometry, eps=1e-7;
const bottom=p=>p.center[2]-p.size[2]/2, top=p=>p.center[2]+p.size[2]/2;

function verify(params,mark) {
  const game=PuzzleLab.generate("dials",1,1,42,params,mark,undefined,true);
  const home=game.walkthrough[0].parts, n=game.layout.tracks.length;
  const [shaft,cap,pin]=home.slice(n), {pitch,length,axialPlay}=game.recipe.fastener;
  const poses=home.map(p=>[...p.center,p.rotate,p.invert]);
  const replay=DialAssembly.reassemble(game), steps=replay.walkthrough;
  assert.ok(replay.assembly && !game.assembly && game.walkthrough!==steps);
  assert.ok(steps.at(-1).parts===home);
  assert.match(steps[0].caption,/first bend.*clockwise/i);
  const start=steps[0].parts;
  assert.ok(bottom(start[n-1])>top(shaft));
  assert.ok(bottom(start[n+2])>top(start[n+1]));
  assert.ok(start[n+1].f!==cap.f); // temporary highlight is local to replay
  assert.deepEqual(start[n+1].f,cap.f);

  // test_fastener.js checks the fit of the meshes. Here verify every moving
  // part follows that same axis, stays upright and approaches in order.
  const order=G.range(n).reverse().concat(n+1,n+1,n+2);
  assert.equal(steps.length,order.length+1);
  let last=start;
  for (let step=1;step<steps.length;step++) {
    const i=order[step-1], before=steps[step-1].parts, after=steps[step].parts;
    assert.ok(PuzzleMotion.pose(replay,step,0)===before);
    assert.ok(PuzzleMotion.pose(replay,step,1)===after);
    assert.ok(bottom(after[i])<bottom(before[i]));
    if (i<n) assert.ok(after[i]===home[i]);
    for (let sample=1;sample<=96;sample++) {
      const parts=PuzzleMotion.pose(replay,step,sample/96);
      parts.forEach((p,j)=>{
        assert.ok(p.v===home[j].v && p.invert===home[j].invert);
        assert.ok(p.center[0]===home[j].center[0] && p.center[1]===home[j].center[1]);
        if (j!==n+1) assert.equal(p.rotate,home[j].rotate);
        if (j!==i) assert.equal(p.center[2],before[j].center[2]);
      });
      assert.ok(parts[n]===shaft);
      assert.ok(bottom(parts[i])<bottom(last[i]));
      for (let j=1;j<n;j++) assert.ok(top(parts[j])<=bottom(parts[j-1])+eps);
      const lid=parts[n+1], peg=parts[n+2], dz=bottom(lid)-bottom(cap);
      assert.ok(bottom(lid)>=top(parts[0])+axialPlay-eps);
      assert.ok(dz>=-eps && lid.rotate<=last[n+1].rotate+eps);
      // Hold the starting phase until the stud enters the bore. Unwrapped
      // rotation then follows the right-hand helix to the flat shoulder.
      const turns=(lid.rotate-cap.rotate)/G.tau;
      assert.ok(Math.abs(turns*pitch-Math.min(length,dz))<eps);
      if (i!==n+2) assert.ok(bottom(peg)>top(lid));
      else assert.ok(Math.abs(dz)<eps && bottom(peg)>=bottom(pin)-eps);
      last=parts;
    }
  }
  assert.deepEqual(home.map(p=>[...p.center,p.rotate,p.invert]),poses);
  assert.ok(PuzzleMotion.pose(game,1,0)===home);
}

verify({profile:"Nested",discs:2,pairs:1,levels:5,thickness:2},"none");
verify({profile:"Research 57"},"name");
verify({profile:"Nested",discs:6,pairs:1,levels:13,thickness:4,play:.15,diameter:3.8},"specs");
// The branching design puts the pin up first and closes it with its own cap.
for (const level of [0,3]) {
  const game=PuzzleLab.generate("dials",level,1,42), home=game.walkthrough[0].parts, n=game.layout.tracks.length;
  const replay=DialAssembly.reassemble(game), steps=replay.walkthrough, {pitch}=game.recipe.fastener;
  assert.deepEqual(home.slice(n).map(p=>p.name),["Spindle","Cap","Pin cap","Pin"]);
  assert.equal(steps.length,n+5);
  assert.ok(steps.at(-1).parts===home);
  const hub=home[n].center[2]-home[n].size[2]/2;
  for (let step=0;step<steps.length;step++) for (let k=0;k<=24;k++) {
    const parts=DialAssembly.pose(replay,step,k/24), pin=parts.at(-1), lid=parts.at(-2);
    for (let j=1;j<n;j++) assert.ok(top(parts[j])<=bottom(parts[j-1])+eps);
    // The foot stays between the base and the lowest disc.
    assert.ok(bottom(pin)>=-eps && bottom(pin)+2.4<=5.4+eps && hub<=eps);
    assert.ok(bottom(lid)>=top(parts[0])-eps);
    if (step===steps.length-1) {
      const dz=lid.center[2]-home.at(-2).center[2], turns=(lid.rotate-home.at(-2).rotate)/G.tau;
      assert.ok(Math.abs(turns*pitch-dz)<eps);
    }
  }
}
console.log("Dials stack order, helical cap motion, pin insertion and playable start passed.");
