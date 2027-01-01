// node test_snake.js [--full]   --full recounts every catalog entry
"use strict";
require("./snake.js");
const assert=require("node:assert"), fs=require("node:fs"), path=require("node:path"), S=ShapeSnake;
const catalog=JSON.parse(fs.readFileSync(path.join(__dirname,"catalog.json"),"utf8"));
const full=process.argv.includes("--full");
const HEART=["XX.XX","XXXXX","XXXXX",".XXX.","..X.."], same=(a,b)=>assert.deepEqual(a,b);
const box=(x,y,z)=>Array.from({length:x*y*z},(_,i)=>[i%x,Math.floor(i/x)%y,Math.floor(i/x/y)]);

// Plain brute force with no pruning and no symmetry, as the reference on small solids.
function brute(cells,turns) {
  const key=c=>c.join(), have=new Set(cells.map(key)); let n=0;
  const go=(p,used)=>{
    if (p.length===cells.length) {n++; return;}
    for (let a=0;a<3;a++) for (const s of [1,-1]) {
      const c=p.at(-1).slice(); c[a]+=s; if (!have.has(key(c))||used.has(key(c))) continue;
      const b=p.at(-2); if (b && (c.every((v,k)=>v+b[k]===2*p.at(-1)[k])?"S":"C")!==turns[p.length-1]) continue;
      used.add(key(c)); go([...p,c],used); used.delete(key(c));
    }
  };
  for (const c of cells) go([c],new Set([key(c)]));
  return n;
}
let strings=0;
for (const cells of [box(3,2,2),box(2,2,2),[...box(3,2,1),[0,0,1],[1,0,1]],S.drawing(["XX.","XXX",".X."],2,6)]) {
  const g=S.solid(cells), n=cells.length, total=new Map();
  for (let m=0;m<1<<n-2;m++) {
    const t="E"+Array.from({length:n-2},(_,i)=>m>>i&1?"S":"C").join("")+"E", r=S.count(g,t), b=brute(cells,t);
    if (t!==[...t].reverse().join("")) {assert.equal(r.folds*g.sym.length,b,t); assert.equal(r.foldsRot*g.rotations,b,t);}
    else assert.ok(r.foldsRot<=b/g.rotations && 2*r.foldsRot*g.rotations>=b && (r.folds>0)===(b>0),t);
    total.set(t,b); strings++;
  }
}
// A palindrome folded in half: one fold even when mirror images are told apart.
{const e=S.count(S.solid(box(2,2,2)),"ECCCCCCE"); assert.ok(e.exact&&e.folds>=1&&e.foldsRot>=e.folds);}

assert.equal(S.load(catalog),catalog.length);
assert.equal(new Set(catalog.map(e=>e.id)).size,catalog.length);
for (const e of catalog) {
  assert.ok(S.verify(e,!full&&e.brickFolds>1),e.id);
  assert.equal(S.grade(S.solid(e.target),e.turns),e.deadEnds,e.id);
}
for (const shape of S.shapes()) {
  const d=[0,1,2,3].map(level=>S.pick({level,seed:7,shape}).deadEnds);
  assert.ok(d.every((v,i)=>!i||v>=d[i-1]),shape);
  same(S.pick({level:2,seed:9,shape}),S.pick({level:2,seed:9,shape}));
}
same(S.solid(S.drawing(HEART)).p,S.solid(catalog.find(e=>e.shape==="heart").target).p);

// Failures that must be caught.
const good=catalog.find(e=>e.shape==="heart"), flip=(s,i)=>s.slice(0,i)+(s[i]==="S"?"C":"S")+s.slice(i+1);
assert.ok(!S.verify({...good,turns:flip(good.turns,9)}));
assert.ok(!S.verify({...good,targetFolds:good.targetFolds+1}));
assert.ok(!S.verify({...good,target:[good.target[1],good.target[0],...good.target.slice(2)]}));
assert.throws(()=>S.load([{...good,turns:flip(good.turns,9)}]),/does not fold/); S.load(catalog);
assert.throws(()=>S.drawing(["XXX"]),/exactly 18/);
assert.throws(()=>S.drawing(["XXXXXXXXX",".........","XXXXXXXXX"]),/edge to edge/);
assert.throws(()=>S.pick({level:4}),/level/);
assert.throws(()=>S.pick({shape:"none"}),/No chain/);
// Four long arms and two chain ends: no route can fill a plus sign.
const arm="....X....";
assert.throws(()=>S.generate([arm,arm,arm,arm,"XXXXXXXXXX",arm,arm,arm,arm]),/No single chain/);

const pictures={heart:HEART,house:["..X..",".XXX.","XXXXX","XXXXX","XX.XX"],moon:[".XXX","XXX.","XX..","XX..","XX..","XXX.",".XXX"],ghost:[".XXX.","XXXXX","X.X.X","XXXXX","X.X.."]};
for (const [name,rows] of Object.entries(pictures)) {
  const t=Date.now(), e=S.generate(rows,{seed:3}), ms=Date.now()-t;
  assert.ok(S.verify(e),name);
  console.log("drawn "+name+": picture folds "+e.targetFolds+"/"+e.targetFoldsRot+", brick folds "+e.brickFolds+"/"+e.brickFoldsRot+", "+e.deadEnds+" dead ends, "+ms+" ms");
}
same(S.generate(HEART,{seed:3}).turns,S.generate(HEART,{seed:3}).turns);
console.log("ok: "+strings+" small strings against brute force, "+catalog.length+" catalog chains, failure cases");
