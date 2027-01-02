// Run: node --test lab/shape-snake/test_parts.js
"use strict";
const path=require("node:path"), assert=require("node:assert/strict");
require(path.join(__dirname,"../../../docs/geometry.js"));
require(path.join(__dirname,"snake-mesh.js"));
const G=PuzzleGeometry;
// Any chain that fills both solids will do here. This one is not a puzzle.
const fixture={id:"fixture",name:"Heart",turns:"ECCCCSCCCCCCCCCCCCCCCCCCCCCCCCSCCCCE",target:[[1,1,2],[0,1,2],[0,1,3],[0,0,3],[0,0,2],[1,0,2],[2,0,2],[2,0,3],[1,0,3],[1,0,4],[0,0,4],[0,1,4],[1,1,4],[1,1,3],[2,1,3],[2,1,2],[3,1,2],[3,1,3],[3,0,3],[3,0,4],[3,1,4],[4,1,4],[4,0,4],[4,0,3],[4,1,3],[4,1,2],[4,0,2],[3,0,2],[3,0,1],[3,1,1],[2,1,1],[1,1,1],[1,0,1],[2,0,1],[2,0,0],[2,1,0]],brick:[[0,2,0],[1,2,0],[1,2,1],[0,2,1],[0,2,2],[1,2,2],[2,2,2],[2,1,2],[3,1,2],[3,1,1],[3,0,1],[3,0,2],[2,0,2],[2,0,1],[1,0,1],[1,0,2],[1,1,2],[0,1,2],[0,0,2],[0,0,1],[0,1,1],[0,1,0],[0,0,0],[1,0,0],[1,1,0],[1,1,1],[2,1,1],[2,1,0],[2,0,0],[3,0,0],[3,1,0],[3,2,0],[2,2,0],[2,2,1],[3,2,1],[3,2,2]]};

if (require.main===module) {
  const {test}=require("node:test");
  const key=p=>p.map(x=>Math.round(x*1e4)).join();
  const same=(a,b)=>key(a)===key(b);
  const sizes=[16,18,20].flatMap(cube=>[2.5,3].map(cord=>({cube,cord})));

  test("every size builds closed parts with unique names that fit a 220 mm bed",()=>{
    for (const params of sizes) {
      const parts=SnakeMesh.kit(fixture,params);
      assert.equal(parts.length,37);
      const count=t=>parts.filter(p=>p.name.startsWith(t)).length;
      assert.deepEqual(["Straight","Corner","End","Goal tray"].map(count),
        ["S","C","E"].map(t=>fixture.turns.split(t).length-1).concat(1));
      for (const p of parts) assert(G.check(p)>0);
      for (const p of parts.slice(0,36)) for (const s of p.size) assert(Math.abs(s-params.cube+.2)<1e-6);
      const plate=G.plate(parts);
      assert.equal(new Set(plate.map(p=>p.name)).size,37);
      assert(Math.max(...G.bounds(plate.flatMap(p=>p.v)).size)<=220);
      // docs/three-mf.js refuses more than this.
      assert(plate.reduce((n,p)=>n+512+6*p.name.length+128*p.v.length+80*p.f.length,0)<32*1024*1024-2048);
    }
  });

  test("turned cubes have proper rotations and put a mouth on every chain joint",()=>{
    const params={cube:18}, h=8.9, parts=SnakeMesh.kit(fixture,params);
    for (const which of ["brick","target","tray"]) {
      const placed=SnakeMesh.pose(parts,fixture,params,which);
      const mouths=placed.slice(0,36).map((p,i)=>{
        const R=p.turn;
        assert.equal(G.dot(R[0],G.cross(R[1],R[2])),1);
        // Read the openings off the turned mesh: face corners beside a hole.
        const open=[];
        for (let d=0;d<3;d++) for (const s of [0,1]) {
          const on=p.v.filter(q=>Math.abs(q[d]-s*2*h)<1e-5);
          if (on.length>4) open.push([d,s?1:-1,on.length]);
        }
        assert.equal(open.length,2,"two openings, or one and a knot pocket");
        return open;
      });
      for (let i=0;i<35;i++) {
        const step=G.sub(placed[i+1].center,placed[i].center);
        const d=step.findIndex(x=>Math.abs(x)>1), s=Math.sign(step[d]);
        assert(Math.abs(Math.hypot(...step)-18)<1e-9);
        const bore=(list,sign)=>list.some(([a,b,n])=>a===d && b===sign && n>12);
        assert(bore(mouths[i],s) && bore(mouths[i+1],-s),which+" joint "+i);
      }
      const world=placed.map(p=>G.assemble(p));
      for (const p of world) assert(G.check(p)>0);
      if (which!=="tray") assert(Math.abs(G.bounds(world.slice(0,36).flatMap(p=>p.v)).lo[2])<1e-6);
    }
  });

  test("knot pockets always face a neighbour",()=>{
    const params={cube:18}, parts=SnakeMesh.kit(fixture,params);
    for (const which of ["brick","target"]) {
      const placed=SnakeMesh.pose(parts,fixture,params,which);
      for (const i of [0,35]) {
        const c=placed[i].center.map((x,k)=>x+18*placed[i].turn[k][2]);
        assert(placed.some((p,j)=>j<36 && same(p.center,c)));
      }
    }
  });

  test("bad input is refused, and a goal with a hole gets no tray",()=>{
    assert.throws(()=>SnakeMesh.kit({...fixture,turns:fixture.turns.slice(1)},{}));
    assert.throws(()=>SnakeMesh.kit(fixture,{cord:4}));
    assert.equal(SnakeMesh.kit(fixture,{tray:0}).length,36);
    const ring=[[0,0],[1,0],[2,0],[2,1],[2,2],[1,2],[0,2],[0,1]].map(([x,z])=>[x,0,z]);
    assert.equal(SnakeMesh.outline(ring),null);
    assert.equal(SnakeMesh.outline([[0,0,0],[1,0,1]]),null);
  });
}
module.exports={fixture};
