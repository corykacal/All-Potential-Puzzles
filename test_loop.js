// Join segment ends independently and exhaust the 64 settings.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","core","loop"]) require("./docs/"+name);
const loop=PuzzleLab.engines.loop, cells=PuzzleGeometry.range(12);
const bits=mask=>cells.filter(i=>mask&(1<<i));
function components(b,state) {
  const parent=PuzzleGeometry.range(70), rim=[[],[],[],[]];
  const root=x=>parent[x]===x?x:root(parent[x]);
  const union=(a,c)=>{parent[root(a)]=root(c);};
  const ports=[];
  for (const i of cells) {
    const x=2*(i%4)+1,y=2*Math.floor(i/4)+1;
    const n=x+10*(y-1),s=n+20,e=x+1+10*y,w=e-2;
    ports.push(n,s,e,w);
    if (y===1) rim[0].push(n);
    if (x===7) rim[1].push(e);
    if (y===5) rim[2].unshift(s);
    if (x===1) rim[3].unshift(w);
    if (b.crossing&(1<<i)) {union(n,s);union(w,e);}
    else if (state&(1<<i)) {union(n,w);union(e,s);}
    else {union(n,e);union(w,s);}
  }
  const border=rim.flat();
  if (b.shift) border.push(border.shift());
  while (border.length) union(border.pop(),border.pop());
  return new Set(ports.map(root)).size;
}
function canonical(b) {
  const keys=[];
  for (const flipX of [false,true]) for (const flipY of [false,true]) {
    keys.push(cells.map(i=>{
      const j=(flipX?3-i%4:i%4)+(flipY?2-Math.floor(i/4):Math.floor(i/4))*4;
      return b.active&(1<<j)?"o":b.crossing&(1<<j)?"+":!!(b.start&(1<<j))===(flipX===flipY)?"/":"\\";
    }).join(""));
  }
  return keys.sort()[0];
}
function verify(b,turns,bridges) {
  const movable=bits(b.active), flags=bits(b.start^b.goal);
  assert.equal(movable.length,6);
  assert.equal(bits(b.crossing).length,bridges);
  assert.equal(b.active&b.crossing,0);
  assert.equal(flags.length,2);
  const legal=new Set();
  for (let m=b.active;;m=(m-1)&b.active) {
    const s=b.start^m, count=components(b,s);
    assert.equal(loop.legal(b,s),count===1);
    if (count===1) legal.add(s);
    if (!m) break;
  }
  for (const i of flags) {
    const wrong=b.start^(1<<i);
    assert.equal(components(b,wrong),2);
    assert.throws(()=>loop.solve(b,wrong),/one continuous loop/);
  }
  const seen=new Map([[b.start,{d:0,ways:1}]]), used=new Set();
  for (const [s,{d,ways}] of seen) for (const i of movable) {
    const to=s^(1<<i);
    if (!legal.has(to)) continue;
    used.add(i);
    if (!seen.has(to)) seen.set(to,{d:d+1,ways:0});
    if (seen.get(to).d===d+1) seen.get(to).ways+=ways;
  }
  assert.equal(used.size,6);
  assert.equal(seen.size,legal.size);
  const {path,ways}=loop.solve(b);
  assert.deepEqual(seen.get(b.goal),{d:turns,ways});
  assert.equal(path.length,turns);
  const counts=Array(12).fill(0);
  let s=b.start;
  for (const i of path) {
    counts[i]++;
    s^=1<<i;
    assert.ok(legal.has(s));
  }
  assert.equal(s,b.goal);
  for (const i of movable) assert.equal(counts[i],flags.includes(i)?1:counts[i]?2:0);
  return path.join();
}
let tests=0;
for (const bridges of [1,2]) for (let level=0;level<4;level++) {
  const p={...loop.defaults(level,1),bridges}, boards=new Set(), orders=new Set();
  for (const seed of [0,1,2,3,42,115,979,999999]) {
    const b=loop.design(p,seed);
    orders.add(verify(b,4+2*level,bridges));
    boards.add(canonical(b));
    if (seed===3) assert.ok(orders.size>=3 && boards.size>=3);
    tests++;
  }
  assert.ok(boards.size>=4 && orders.size>=4);
  const alt=loop.nextSeed(p,42,42);
  const a=loop.design(p,42), b=loop.design(p,alt);
  assert.notEqual(canonical(a),canonical(b));
  assert.notDeepEqual(loop.solve(a).path,loop.solve(b).path);
  assert.deepEqual(a,loop.design({...p,pitch:36,gap:.55},42));
}
assert.throws(()=>PuzzleLab.generate("loop",0,1,42,{turns:7}),/Shortest/);
assert.throws(()=>PuzzleLab.generate("loop",0,1,42,{bridges:3}),/Overpasses/);
console.log(tests,"Loop boards checked against all 64 settings, including split loops and helper turns.");
