// Run node test_relay.js from the repository root. All meshes stay in memory.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","lettering","engrave","core","wire","relay","relay-motion","relay-token","motion"])
  require("./docs/"+name+".js");
const G=PuzzleGeometry, engine=PuzzleLab.engines.relay;
function near(a,b,tol=1e-8) {
  if (!(Math.abs(a-b)<tol)) assert.fail(`${a} differs from ${b}`);
}

// Check the browser's seeded designs against the original Python search.
function reference({layout},saved) {
  const {model,cuts,cells,score,route,motions,clearance,minClearance}=layout;
  const counts={};
  for (const row of engine.catalog(model.rails,model.sectors)) {
    const n=row.score[0];
    counts[n]=(counts[n]||0)+1;
  }
  assert.deepEqual(counts,saved.search.min_crossing_histogram);
  assert.deepEqual(cuts,saved.cuts);
  assert.deepEqual(score,saved.score);
  assert.deepEqual(cells,saved.cells);
  assert.deepEqual(route,saved.gate_order);
  assert.deepEqual(engine.solve(saved.model,cuts).motions,motions);
  near(minClearance,saved.min_clearance_mm);
  assert.equal(motions.length,saved.poses_mm_deg.length);
  motions.forEach(([r,a],i)=>{
    near(r,saved.poses_mm_deg[i][0]);
    near(a*360/G.tau,saved.poses_mm_deg[i][1]);
    if (i) near(clearance[i-1],saved.clearance_mm[i-1]);
  });
}

// Undo plate packing. Retain the float32 coordinates that go to the slicer.
const printed=p=>G.assemble({...p,v:p.v.map(q=>G.sub(q,p.origin))}).v;
function checkMotion(result) {
  const {layout,walkthrough,plate}=result;
  const {motions,model:{L,h,d},route,crossings,clearance}=layout;
  const frame=printed(plate[0]), flat=printed(plate[1]);
  const view=RelayMotion.frame(result), tip=Math.sqrt(L*L-h*h);
  assert.deepEqual(crossings.filter(i=>i!==null),route);
  assert.equal(walkthrough.length,motions.length);
  assert.equal(walkthrough.filter(p=>p.caption.startsWith("Crossing ")).length,route.length);
  for (let i=1;i<walkthrough.length;i++) {
    const [r,a]=motions[i-1], [s,b]=motions[i];
    assert.ok(Math.abs(r-s)<1e-8 || Math.abs(a-b)<1e-8);
    assert.equal(PuzzleMotion.pose(result,i,0),walkthrough[i-1].parts);
    assert.equal(PuzzleMotion.pose(result,i,1),walkthrough[i].parts);
    let min=Infinity;
    for (const t of [0,.25,.5,.75,1]) {
      const pose=PuzzleMotion.pose(result,i,t);
      assert.equal(pose.length,2); // the optional reset token stays off the frame
      assert.equal(pose[0],result.parts[0]);
      const ring=G.assemble(pose[1]).v;
      const u=t*t*(3-2*t), theta=a+(b-a)*u, radius=L+r+(s-r)*u;
      const c=Math.cos(theta), q=Math.sin(theta);
      // Independent rigid transform from build.py's placed(). The ring's
      // local Y points up and its split on +X always faces the frame center.
      for (let j=0;j<flat.length;j++) {
        const [x,y,z]=flat[j], [X,Y,Z]=ring[j];
        near(X,(radius-x)*c-z*q,.0001); near(Y,(radius-x)*q+z*c,.0001); near(Z,y,.0001);
        assert.ok(Z>=view.floor-1e-6 && Math.hypot(X-view.center[0],Y-view.center[1],Z)<=view.span/2+1e-6);
      }
      // Sample frame vertices against the round hoop in its local plane.
      // Inside the missing arc the closest point is the nearer rounded tip.
      for (const [x,y,z] of frame) {
        const X=radius-x*c-y*q, Y=Math.abs(z), Z=x*q-y*c;
        const distance2=Y*tip<X*h?(X-tip)**2+(Y-h)**2:(Math.sqrt(X*X+Y*Y)-L)**2;
        min=Math.min(min,Math.sqrt(Z*Z+distance2)-d/2);
      }
    }
    assert.ok(clearance[i-1]>=.8 && min>=clearance[i-1]-.0001,`clearance at step ${i} was ${min} mm`);
  }
}

const trials=[
  [0,43,{sectors:3,crossings:3,pitch:18}],
  [3,42,{},require("./Relay/design.json")],
  [2,42,{rails:3,crossings:9},require("./Switchback/design.json")],
  [3,77,{rails:4,crossings:13,pitch:30}]
];
for (const [level,seed,params,saved] of trials) {
  const result=PuzzleLab.generate("relay",level,1,seed,params,saved?"specs":"none");
  if (saved) reference(result,saved);
  checkMotion(result);
}
// Threading a loose ring must retrace the release, including the sweeps.
for (let level=0;level<4;level++) {
  const result=PuzzleLab.generate("relay",level,1,42,{},"name");
  const back=RelayMotion.reassemble(result), last=result.walkthrough.length-1;
  assert.deepEqual(back.resetFrame,RelayMotion.frame(result));
  for (let step=1;step<=last;step++) for (const t of [0,.25,.5,.75,1]) {
    const old=RelayMotion.pose(result,last-step+1,1-t)[1];
    const next=RelayMotion.pose(back,step,t)[1];
    for (let j=0;j<3;j++) near(old.center[j],next.center[j]);
    near(old.rotate,next.rotate);
  }
}
console.log("Relay and Switchback references, rigid ring motion, reassembly and sampled clearances passed.");
