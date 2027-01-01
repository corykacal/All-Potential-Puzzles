// Every tile stays in its own vertical column. Check tilted solids as
// well as seating, undo and the quarter-turn axis midway through a flip.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","core","quilt-search","quilt-mesh","quilt-motion","quilt","motion","viewer"])
  require("./docs/"+name+".js");
const G=PuzzleGeometry;
function near(value,target) { assert.ok(Math.abs(value-target)<1e-7); }
const local=p=>G.assemble(p).v.map(v=>G.sub(v,p.center));
function check(r) {
  const {pitch}=r.recipe.params, [tray,tile]=r.parts, [w,d,h]=tile.size;
  const lip=G.bounds(G.assemble(tray).v).hi[2], volume=G.check(tile);
  // Continuous clearance bound independent of samples below. During a
  // diagonal flip the coefficients of X and Y are (1±cos)/2, adding
  // to one, and the Z coefficient is at most 1/sqrt(2). Row flips
  // stay inside the circle enclosing a tile's vertical cross section.
  near(w,d);
  assert.ok(Math.max(w+h/Math.SQRT2,Math.hypot(w,h))<pitch);
  const camera=PuzzleViewer.measure([...r.parts,...QuiltMotion.frameParts(r)].flatMap(p=>G.assemble(p).v));
  for (let step=1;step<r.walkthrough.length;step++) {
    const before=r.walkthrough[step-1], after=r.walkthrough[step];
    const {axis,mask}=after.move, row=axis==="R";
    assert.equal(QuiltSearch.step(r.layout,after.state,after.move),before.state);
    const pose=t=>PuzzleMotion.pose(r,step,t);
    assert.equal(pose(0),before.parts);
    assert.equal(pose(1),after.parts);
    const mid=pose(.5);
    for (let i=0;i<r.layout.cols*r.layout.rows;i++) {
      const a=before.parts[i+1], b=after.parts[i+1];
      const line=row?Math.floor(i/r.layout.cols):i%r.layout.cols;
      if (!(mask&(1<<line))) {
        assert.equal(mid[i+1],a);
        assert.deepEqual(local(a),local(b));
        continue;
      }
      // Compare actual vertex positions, without reading the metadata
      // describing the face or direction of the notch.
      const halfway=local(mid[i+1]), end=local(b);
      local(a).forEach(([x,y,z],j)=>{
        const expected=row?[x,-z,y]:
          [(x+y)/2+z/Math.SQRT2,(x+y)/2-z/Math.SQRT2,(y-x)/Math.SQRT2];
        const final=row?[x,-y,-z]:[y,x,-z];
        for (let k=0;k<3;k++) {
          near(halfway[j][k],expected[k]);
          near(end[j][k],final[k]);
        }
      });
    }
    for (let j=1;j<24;j++) {
      const parts=pose(j/24);
      assert.equal(parts[0],tray);
      for (let i=1;i<parts.length;i++) {
        const p=parts[i], start=before.parts[i];
        if (p===start) continue;
        const q=G.assemble(p), bounds=G.bounds(q.v);
        near(G.check(q),volume);
        for (let k=0;k<2;k++) {
          near(p.center[k],start.center[k]);
          assert.ok(bounds.lo[k]>p.center[k]-pitch/2 && bounds.hi[k]<p.center[k]+pitch/2);
        }
        assert.ok(bounds.lo[2]>=QuiltMesh.floor-1e-7);
        if (bounds.size[2]>h+1e-7) assert.ok(bounds.lo[2]>=lip+2-1e-7);
        for (const v of q.v) assert.ok(Math.hypot(...G.sub(v,camera.center))<=camera.span/2+1e-7);
      }
    }
  }
}
for (const cols of [3,4]) for (const sweeps of ["Single","Neighbors"]) {
  const pitch=cols===3?28:34, gap=sweeps==="Single" ? .3 : .6;
  const r=PuzzleLab.generate("quilt",3,1,42,{cols,sweeps,pitch,gap},"none");
  check(r);
  // Alternation visits all eight poses at the intersection. Repeating
  // those same moves in reverse order gives a second route to home.
  const mask=sweeps==="Single"?1:3, {parts,layout}=r;
  const moves=Array.from("RCRCRCRC",axis=>({axis,mask}));
  const walkthrough=[QuiltMotion.frame(parts,layout,0,"Start")];
  const visited=new Set();
  let state=0;
  for (const move of [...moves,...moves.toReversed()]) {
    visited.add(QuiltSearch.notch(layout,state,0).join());
    state=QuiltSearch.step(layout,state,move);
    walkthrough.push(QuiltMotion.frame(parts,layout,state,"Turn",move));
  }
  assert.equal(state,0);
  assert.equal(visited.size,8);
  check({...r,walkthrough});
}
console.log("Quilt rigid flips, tray and neighboring tile clearances, camera fit and reversal passed.");
