// node --test test_keyed.js   (about half a minute: it regenerates boards)
"use strict";
const test=require("node:test"), assert=require("node:assert/strict");
const fs=require("node:fs"), path=require("node:path"), vm=require("node:vm");
const source=fs.readFileSync(path.join(__dirname,"keyed.js"),"utf8");
const K=require("./keyed.js"), data=JSON.parse(fs.readFileSync(path.join(__dirname,"boards.json"),"utf8"));
const every=[...data.boards,...data.alternates];

test("24 frames, odd rolls, two turns per face",()=>assert.ok(K.prove()));

test("runs as a plain browser script",()=>{
  const box={}; box.window=box;
  vm.runInNewContext(source,box);
  assert.ok(box.KeyedCube.prove());
  const b=data.boards[1];
  assert.deepEqual([...box.KeyedCube.solve(b).path],[...b.solution]);
});

test("published boards meet their level, replay and can always still win",()=>{
  for (const b of every) {
    assert.deepEqual(K.flaws(b,b.level),[],b.id);
    assert.deepEqual(K.measure(b),b.measure,b.id);
    assert.equal(b.measure.stuck,0);
    let s=K.begin(b);
    [...b.solution].forEach((d,i)=>{
      const t=K.attempt(b,s,d);
      assert.ok(t.fits,b.id+" roll "+(i+1));
      assert.equal(t.peg==="S",i===b.solution.length-1);
      s=t.next;
    });
  }
  for (let l=1;l<4;l++) assert.ok(data.boards[l].measure.rolls>data.boards[l-1].measure.rolls);
});

test("attempt reports a wrong face and the edge of the board",()=>{
  for (const b of data.boards) {
    const s=K.begin(b), seen=[..."NESW"].map(d=>K.attempt(b,s,d));
    assert.ok(seen.some(t=>t===null || !t.fits));
    for (const t of seen) if (t) assert.equal(t.fits,t.peg==="." || t.peg===t.hole);
  }
});

test("a broken board is caught",()=>{
  const b=structuredClone(data.boards[2]);
  b.cells=b.cells.map(r=>r.replaceAll(".","O"));
  assert.ok(K.flaws(b,2).length);
  const two=structuredClone(data.boards[0]);
  two.cells[0]="SSSSS";
  assert.throws(()=>K.solve(two));
});

test("published boards come back from their seed",()=>{
  for (const b of data.boards) {
    const again=K.generate(b.level,b.seed);
    assert.deepEqual(JSON.parse(JSON.stringify(again)),b);
  }
});

test("seeds change the peg layout, also after turning, mirroring and renaming",()=>{
  const canon=b=>{ // do not tell start from star, nor one shape from another
    const g=b.cells.map(r=>[...r]), out=[];
    const turn=m=>m[0].map((_,x)=>m.map(r=>r[x]).reverse());
    let m=g;
    for (let k=0;k<8;k++) {
      if (k===4) m=g.map(r=>[...r].reverse());
      const name={}; let n=0;
      out.push(m.flat().map(c=>"MS".includes(c)?"*":c==="."?c:(name[c]??=n++)).join(""));
      m=turn(m);
    }
    return out.sort()[0];
  };
  const fresh=[11,12,13].map(s=>K.generate(3,s));
  for (const b of fresh) assert.deepEqual(K.flaws(b,3),[]);
  const all=[...every,...fresh];
  assert.equal(new Set(all.map(canon)).size,all.length);
});
