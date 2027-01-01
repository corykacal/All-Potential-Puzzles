// node lab/keyed-cube/test_mesh.js
const assert=require("node:assert/strict");
require("../../../docs/geometry.js"); require("./shapes.js"); require("./keyed-mesh.js");
const G=PuzzleGeometry, K=KeyedShapes, M=KeyedMesh, near=(a,b,e=1e-5)=>assert(Math.abs(a-b)<e,a+" is not "+b);
const cube={top:"S",bottom:"M",north:"O",south:"Q",east:"P",west:"F"};
const board={cols:5,rows:5,cells:["SOQPX","DFTM.","..#..","SOQPF",".M.#O"],cube,start:{x:1,y:0}};
let n=0;
const test=(name,f)=>{ f(); n++; console.log("ok "+name); };

test("closed solids at every size, on the bed and after STL rounding",()=>{
  for (const side of [26,30,34]) for (const clearance of [.35,.4,.5]) {
    const k=M.kit(board,{side,clearance});
    assert(k.size<220); near(k.parts[0].size[0],k.size);
    k.parts[1].size.forEach(x=>near(x,side));
    assert.equal(G.stl(G.plate(k.parts)).byteLength,84+50*(k.parts[0].f.length+k.parts[1].f.length));
  }
});
test("every shape in every face, every quarter turn, and every board form",()=>{
  for (const id of Object.keys(K.LIBRARY)) for (let yaw=0;yaw<4;yaw++) {
    const s={id,yaw};
    M.kit({cols:1,rows:1,cells:["a"],pegs:{a:s},cube:Object.fromEntries(Object.keys(cube).map(f=>[f,s]))},{peg:3.4});
  }
  M.kit({...board,cols:6,rows:3,cells:["......","S####O","..#..."]},{});
});
test("a tip brings each side pocket down onto its own peg",()=>{
  const p=M.measure({}), h=p.side/2, key=v=>v.map(x=>Math.round(x*1e4)||0).join();
  const roll={bottom:v=>v,top:([x,y,z])=>[x,-y,-z],east:([x,y,z])=>[z,y,-x],west:([x,y,z])=>[-z,y,x],
    north:([x,y,z])=>[x,z,-y],south:([x,y,z])=>[x,-z,y]};
  for (const f of Object.keys(cube)) for (const id of ["T","M"]) {
    const c=M.cubeMesh({...cube,[f]:id},p), have=new Set(c.v.map(v=>key(roll[f](v))));
    for (const [x,y] of K.outline(id,{grow:p.clearance})[0]) assert(have.has(key([x,y,-h+p.depth])),f+" "+id);
  }
});
test("coves touch no rail at any angle; a cube with square edges does",()=>{
  // Cross sections of the rule in keyed-mesh.js, by brute force.
  const p=M.measure({}), R=p.rail, inside=(a,b,d,r)=>d*d+Math.min(a,b)**2>=r*r && a*a+b*b>=r*r;
  let hit=0;
  for (let t=0;t<=90;t+=3) for (let a=0;a<=6;a+=.1) for (let b=0;b<=6;b+=.1) for (let d=0;d<=3;d+=.1) {
    const z=a*Math.sin(t*Math.PI/180)+b*Math.cos(t*Math.PI/180);
    if (z*z+d*d<R*R-1e-9) { hit++; assert(!inside(a,b,d,R)); }
  }
  assert(hit>1000);
});
test("rail, peg and block heights are on the board",()=>{
  const k=M.kit(board,{}), p=k.params, z=new Set(k.parts[0].v.map(v=>Math.round((v[2]-k.floor)*1e4)/1e4));
  for (const h of [0,p.rail,p.peg,p.top,-p.base]) assert(z.has(h),"height "+h);
  assert(p.depth>p.peg+.5);
});
test("the print pose is the same cube with its narrowest pocket down",()=>{
  const k=M.kit(board,{}), q=M.printCube(k.parts[1],k.printDown);
  near(G.check(q),G.check(k.parts[1]),1e-3);
  assert.equal(k.bridges[k.printDown],Math.min(...Object.values(k.bridges)));
});
test("bad requests are refused",()=>{
  for (const q of [{side:50},{peg:9},{clearance:.1},{slack:.39}]) assert.throws(()=>M.kit(board,q));
  assert.throws(()=>M.kit({...board,cells:["S"]},{}));
  assert.throws(()=>M.kit({...board,cols:7,rows:1,cells:["......."]},{}));
  assert.throws(()=>M.kit({...board,cells:board.cells.map(r=>r.replace("S","?"))},{}));
});
test("same request, same mesh",()=>assert.deepEqual(M.kit(board,{}).parts,M.kit(board,{}).parts));
console.log(n+" passed");
