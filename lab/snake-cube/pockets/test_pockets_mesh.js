// node lab/snake-cube/pockets/test_pockets_mesh.js
const assert=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
for (const f of ["geometry","core"]) require("../../../docs/"+f+".js");
if (fs.existsSync(path.join(__dirname,"pockets.js"))) require("./pockets.js");
require("./pockets-shapes.js"); require("./pockets-mesh.js");
const G=PuzzleGeometry, S=PocketsShapes, M=PocketsMesh, near=(a,b,e=1e-4)=>assert(Math.abs(a-b)<e,a+" is not "+b);
const four={side:4,cells:"1..#2..30...#4.5"}, five={side:5,cells:"1..#2..3.#0...#4.5......."};
const key=v=>v.map(x=>Math.round(x*1e3)||0).join();
const world=p=>G.assemble(p).v;
let n=0; const test=(name,f)=>{f(); n++; console.log("ok "+name);};

test("closed solids with unique names at every size, before and after the plate rounds them",()=>{
  for (const pitch of [34,40,46]) for (const clearance of pitch===40?[.25,.3,.4,.5,.6]:[.4]) for (const layout of pitch===40&&clearance===.4||pitch===46?[four,five]:[four]) {
    const k=M.kit(layout,{pitch,clearance,posts:4}), plate=G.plate(k);
    assert.equal(k.length,12); assert.equal(new Set(k.map(p=>p.name)).size,12);
    assert(plate.every(p=>p.volume>0)); k.find(p=>p.name==="Cube").size.forEach(x=>near(x,pitch));
    G.plate(M.coupon({pitch,clearance}));
  }
});
test("the kit starts with the star under the cube and every part on its cell",()=>{
  const k=M.kit(four,{}), cube=k[1], star=k[2];
  near(cube.center[0],star.center[0]); near(cube.center[1],star.center[1]); near(cube.center[0],-60); near(cube.center[1],-20);
  const floor=M.measure({}).base;
  k.slice(3,8).forEach(p=>near(Math.min(...world(p).map(v=>v[2])),floor));
  near(Math.min(...world(star).map(v=>v[2])),floor+M.measure({}).seat);
  near(Math.min(...world(cube).map(v=>v[2])),floor);
  const spare=M.kit({side:4,cells:"1...2..30....4.5"},{posts:4}).slice(8);
  assert.equal(spare.length,4); spare.forEach(p=>near(Math.min(...world(p).map(v=>v[2])),0));
});
test("pegs look the same from both sides and after a half turn; outlines after a quarter turn too",()=>{
  for (let id=0;id<6;id++) {
    const {v}=M.pegMesh(id,M.measure({})), have=new Set(v.map(key));
    for (const [x,y,z] of v) { assert(have.has(key([-x,-y,z]))); assert(have.has(key([x,y,4-z]))); }
    const o=new Set(S.outline(id).map(p=>key(p))); let same=0;
    for (const [x,y] of S.outline(id)) { same+=o.has(key([-y,x])); }
    assert(same>.98*o.size,S.NAMES[id]);
  }
});
if (globalThis.PocketsGame) {
  const shown=(parts,layout,s)=>M.place(parts,layout,s);
  test("a full roll ends where place() puts the next state, pegs included",()=>{
    const layout=four, k=M.kit(layout,{}), word=PocketsGame.solve(layout,PocketsGame.start(layout,0));
    for (let twist=0;twist<4;twist++) {
      let s=PocketsGame.start(layout,twist), q=shown(k,layout,s);
      for (const d of PocketsGame.solve(layout,s)) {
        const next=PocketsGame.step(s,d), a=M.tip(q,s,d,1), b=shown(q,layout,next), before=s.filled;
        a.forEach((p,i)=>{
          if (i>7) return;
          if (i>=2 && !(before>>(i-2)&1)) return; // a peg clicks in only once the cube has landed
          p.center.forEach((x,j)=>near(x,b[i].center[j],1e-3));
          if (i===1) { const set=new Set(world(b[i]).map(key)); let hits=0; for (const v of world(p)) hits+=set.has(key(v)); assert(hits>.97*p.v.length,d+" "+hits/p.v.length); }
        });
        s=next; q=b;
      }
      assert.equal(s.filled,63);
      // Solved: each peg lies inside the face its shape belongs to, flush and centred.
      const c=q[1].center; q.slice(2,8).forEach(p=>near(Math.max(...p.center.map((x,i)=>Math.abs(x-c[i]))),20-2.2,1e-3));
    }
    assert(word.length>5);
  });
  test("place() forgets earlier poses, and tip() at 0 changes nothing",()=>{
    const k=M.kit(four,{}), s0=PocketsGame.start(four,0), s1=PocketsGame.step(s0,"E"), a=M.place(k,four,s1);
    const b=M.place(M.tip(M.place(k,four,s0),s0,"E",.4),four,s1);
    a.forEach((p,i)=>{assert.deepEqual(p.v,b[i].v); assert.deepEqual(p.center,b[i].center);});
    const c=M.place(k,four,s0), d=M.tip(c,s0,"E",0);
    c.forEach((p,i)=>p.v.forEach((v,j)=>v.forEach((x,t)=>near(x,d[i].v[j][t],1e-9))));
  });
}
test("bad requests are refused",()=>{
  for (const q of [{pitch:30},{pitch:50},{clearance:.1},{clearance:.9},{bed:120}]) assert.throws(()=>M.kit(four,q));
  assert.throws(()=>M.kit({side:4,cells:"1..#2..3....#4.5"},{})); assert.throws(()=>M.kit({side:3,cells:"012345..."},{}));
});
test("same request, same mesh, and the browser is not kept waiting",()=>{
  const t=Date.now(), a=M.kit(four,{pitch:41}); const ms=Date.now()-t; assert.deepEqual(a,M.kit(four,{pitch:41})); assert(ms<6000,ms+" ms");
  console.log("   first kit "+ms+" ms, "+a.reduce((s,p)=>s+p.f.length,0)+" triangles");
});
console.log(n+" passed");
