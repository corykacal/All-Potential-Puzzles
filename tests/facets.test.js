// node tests/facets.test.js [--exhaustive]. In memory, no output files.
// Exhaustive mode visits all 4 × 21 × 31 × 17 distinct profile/dimension tuples.
"use strict";
const assert=require("node:assert/strict");
for (const file of ["docs/geometry","docs/core","docs/three-mf","maker/facets"]) require("../"+file);
require("../maker/session");
const G=PuzzleGeometry, {generate}=KitSession;
const profiles=["Square","Octagon","12 sides","16 sides"];
const target="01120133002312230332113210221003"; // A, x first, front to back
const key=p=>p.map(x=>Math.round(x*1e6)).join();
const near=(x,y,tol=1e-5)=>assert.ok(Math.abs(x-y)<tol,x+" vs "+y);

function checkSlides({layout:{pieces},path,solution}) {
  const grid=[];
  pieces.forEach((cells,i)=>{
    assert.equal(cells.length,8);
    for (const [x,y,z] of cells) grid[x+4*y+16*z]=i;
  });
  assert.equal(grid.join(""),target);
  assert.ok(solution.startsWith("Bottom layer\nBCCD\nAACD\nABDD\nABBC\n\nTop layer\nBAAD\nBACC\nBBDC\nADDC"));
  assert.deepEqual(path,[[2,1,2],[4,8,2],[12,3,0]]);
  // Replay each disassembly slide through all unit offsets until clear.
  for (const [moving,fixed,k] of path) {
    for (let a=0;a<32;a++) if ((1<<grid[a])&moving) {
      const p=[a%4,(a>>2)%4,a>>4];
      while (++p[k]<(k===2?2:4)) {
        const b=p[0]+4*p[1]+16*p[2];
        assert.equal((1<<grid[b])&fixed,0);
      }
    }
  }
}

function checkAssembly({layout:{pieces,sides},parts},pitch,gap) {
  const pose=parts.map(p=>G.assemble(p));
  G.bounds(pose.flatMap(p=>p.v)).size.forEach((s,k)=>near(s,(k===2?2:4)*pitch-gap));
  for (let i=0;i<4;i++) {
    const up=i===0 || i===3?1:-1;
    const bond=[(i<2?-1:1)*pitch/2,(i%2?-1:1)*pitch/2,up*gap/2];
    const cells=pieces[i].map(p=>p.map((x,k)=>(x-(k===2?0.5:1.5))*pitch));
    function patch(j) {
      const {v,f}=pose[2*i+j];
      // All three corners of each triangle must share an occupied cube.
      // The transferred collar belongs to the crown's first cube.
      const masks=v.map(p=>cells.reduce((m,c,k)=>
        c.every((x,d)=>Math.abs(p[d]-x)<=pitch/2+1e-6)?m|(1<<k):m,0));
      const atJoint=v.map(p=>Math.abs(p[2]-bond[2])<1e-6 &&
        Math.abs(p[0]-bond[0])<pitch/2 && Math.abs(p[1]-bond[1])<pitch/2);
      const tris=[];
      for (const [a,b,c] of f) {
        assert.ok(masks[a]&masks[b]&masks[c]);
        if (!atJoint[a] || !atJoint[b] || !atJoint[c]) continue;
        near(G.normal(v[a],v[b],v[c])[2],j?-up:up);
        tris.push([key(v[a]),key(v[b]),key(v[c])].sort().join("/"));
      }
      return tris.sort();
    }
    const joint=patch(0);
    // Diagonal sector boundaries add four collinear pad vertices on 8 and 16.
    assert.equal(joint.length,sides+(sides%8?0:4));
    assert.deepEqual(joint,patch(1));
  }
}

function checkGeometry({parts,plate,layout},pitch,ratio,gap) {
  const n=layout.sides, radius=(pitch/ratio+gap)/2;
  const padArea=n*Math.tan(Math.PI/n)*radius**2;
  near(layout.neck,pitch/ratio);
  near(layout.bondHeight,pitch);
  for (let j=0;j<2;j++) {
    const {v,f}=parts[j];
    let base=0;
    for (const tri of f) {
      const [a,b,c]=tri.map(i=>v[i]), z=G.normal(a,b,c)[2];
      if (z<-.99999) {
        near(a[2],0);
        base+=Math.abs(G.cross(G.sub(b,a),G.sub(c,a))[2])/2;
      } else assert.ok(z>=-Math.SQRT1_2-1e-4);
    }
    near(base/padArea,j?3:4,1e-4);
  }
  if (n===4) {
    // Eight clipped rhombic dodecahedra with 34 exposed pads recessed.
    const L=(pitch+pitch/ratio)/2;
    const full=2*L**3-8*(L-pitch/2)**3;
    const recess=4*(radius**3-(L-pitch/2)**3)/3;
    near((G.check(parts[0])+G.check(parts[1]))/(8*full-34*recess),1,5e-6);
  }
  // plate() has already checked the float32 meshes as oriented manifolds.
  const bins=plate.map(p=>G.bounds(p.v));
  for (let i=0;i<8;i++) {
    assert.equal(bins[i].lo[2],0);
    assert.equal(plate[i].v.length-plate[i].f.length/2,2);
    for (let j=0;j<i;j++) assert.ok([0,1].some(k=>
      bins[i].lo[k]>bins[j].hi[k] || bins[j].lo[k]>bins[i].hi[k]));
  }
}

let checked=0;
function check(params,level=1,size=1,seed=42,replay=false) {
  try {
    const result=generate("facets",level,size,seed,params);
    const {profile,pitch,ratio,gap}=result.recipe.params;
    assert.equal(result.parts.length,8);
    assert.equal(result.plate.length,8);
    if (profile!=="Seeded") assert.equal(result.layout.sides,4*(profiles.indexOf(profile)+1));
    checkSlides(result);
    checkAssembly(result,pitch,gap);
    checkGeometry(result,pitch,ratio,gap);
    if (replay) {
      const recipe=JSON.parse(JSON.stringify(result.recipe));
      const again=generate(recipe.family,recipe.level,recipe.size,recipe.seed,recipe.params);
      assert.deepEqual(again.recipe,result.recipe);
      const stl=G.stl(result.plate);
      assert.equal(stl.byteLength,84+50*result.plate.reduce((s,p)=>s+p.f.length,0));
      assert.deepEqual(stl,G.stl(again.plate));
      assert.deepEqual(puzzle3mf(result.plate),puzzle3mf(again.plate));
    }
    checked++;
  } catch (e) {
    e.message+=" at "+JSON.stringify({params,level,size,seed});
    throw e;
  }
}

for (let level=0;level<3;level++) for (let size=0;size<3;size++)
  check({},level,size,[0,42,999999][level],true);
// Adjacent sectors must weld even at a half-unit rounding tie.
check({profile:"Square",pitch:12.5,ratio:3.2,gap:0});
const exhaustive=process.argv.includes("--exhaustive");
const values=(min,max,div,quick)=>exhaustive?G.range(max-min+1).map(i=>(min+i)/div):quick;
for (const profile of profiles)
  for (const pitch of values(24,44,2,[12,17.5,22]))
    for (const ratio of values(50,80,20,[2.5,3,4]))
      for (const gap of values(0,16,20,[0,.05,.8]))
        check({profile,pitch,ratio,gap},1,1,42,pitch===12 && ratio===3 && gap===0);
for (const bad of [{gap:-.01},{gap:.03},{ratio:2},{pitch:23},{profile:"Mirror"}])
  assert.throws(()=>generate("facets",1,1,42,bad));
console.log("Facets passed "+checked+" assembly, glue seam and geometry checks with deterministic STL and 3MF replay.");
