// Verify the printed board's actual runs without relying on the engine's
// transition table, reverse search or cached generation candidates.
"use strict";
const assert=require("node:assert/strict");
for (const file of ["geometry","core","tilt-mesh","tilt","options"]) require("./docs/"+file);
const {generate,engines:{tilt}}=PuzzleLab;

// All eight rigid symmetries of each maze, then ignore maze order too.
function canonical(rows) {
  const keys=[];
  for (let i=0;i<4;i++) {
    keys.push(rows.join(""),rows.slice().reverse().join(""));
    rows=rows.map((_,x)=>rows.map(row=>row[x]).reverse().join(""));
  }
  return keys.sort()[0];
}
function check(r) {
  const {rooms,start,goal}=r.layout;
  const stops=rooms.map(room=>{
    const table={};
    for (const axis of ["LR","UD"]) for (let i=0;i<5;i++) {
      const line=Array.from({length:5},(_,j)=>axis==="LR"?5*i+j:5*j+i);
      const row=line.map(k=>room[Math.floor(k/5)][k%5]).join("");
      for (const m of row.matchAll(/\.+/g)) {
        const run=line.slice(m.index,m.index+m[0].length);
        for (const k of run) Object.assign(table[k]??={},{[axis[0]]:run[0],[axis[1]]:run.at(-1)});
      }
    }
    return table;
  });
  const move=(state,d)=>state.map((k,i)=>stops[i][k][d]);
  const init={pos:start,d:0,ways:1,from:[]}, seen=new Map([[start.join(),init]]);
  const trio=[Infinity,Infinity,Infinity,Infinity];
  for (const s of seen.values()) {
    for (let j=0;j<4;j++) if (goal.every((g,i)=>i===j || s.pos[i]===g))
      trio[j]=Math.min(trio[j],s.d);
    for (const d of "UDLR") {
      const pos=move(s.pos,d), key=pos.join();
      if (!seen.has(key)) seen.set(key,{pos,d:s.d+1,ways:0,from:[]});
      const to=seen.get(key);
      if (to.d===s.d+1) to.ways+=s.ways;
      to.from.push(s);
    }
  }
  const win=seen.get(goal.join());
  assert.ok(win && start.every((k,i)=>k!==goal[i]));
  const safe=new Set([win]);
  for (const s of safe) for (const p of s.from) safe.add(p);
  assert.equal(safe.size,seen.size,"A move can strand the player");
  assert.equal(win.d,r.recipe.params.tilts);
  assert.equal(win.ways,r.secondary[0]);
  assert.equal(win.d,r.path.length);
  assert.equal(r.trio,Math.max(...trio));
  if (win.d>=12) assert.ok(r.trio<win.d);
  assert.deepEqual(r.path.reduce(move,start),goal);
  const copy=tilt.forLayout(JSON.parse(JSON.stringify(r.layout)));
  assert.deepEqual(copy.solve(start),r.path);
  for (const d of "UDLR") {
    const next=move(start,d);
    assert.deepEqual(copy.slide(start,d),next);
    assert.deepEqual(copy.solve(next).reduce(move,next),goal);
  }
  return rooms.map(canonical).sort().join();
}

let checked=0;
for (let tilts=4;tilts<=18;tilts++) {
  const editor=PuzzleOptions.editor(tilt,1,1,42,{tilts});
  for (const routes of editor.options.routes) {
    const params={tilts,routes}, boards=new Set(), words=new Set();
    // Seed zero also exercises the deterministic backup stream.
    for (const seed of [0,1,2,42]) {
      const r=generate("tilt",1,1,seed,params,"none");
      assert.equal(r.recipe.version,2);
      if (routes!=="Any") assert.equal(r.secondary[0],+routes);
      boards.add(check(r));
      words.add(r.path.join(""));
      checked++;
    }
    assert.equal(boards.size,4,"Repeated maze shapes at "+JSON.stringify(params));
    assert.ok(words.size>=3);
  }
}
for (const [level,minimum] of [4,8,12,18].entries()) {
  const r=generate("tilt",level,0,42,{},"none");
  const seed=tilt.nextSeed(r.recipe.params,42,42);
  const b=generate("tilt",level,0,seed,{},"none");
  assert.notDeepEqual(r.layout.rooms,b.layout.rooms);
  assert.notDeepEqual(r.path,b.path);
  assert.equal(r.difficulty.value,minimum);
  const resized=generate("tilt",level,2,42,{gap:.6},"none");
  assert.deepEqual(r.layout,resized.layout);
  assert.deepEqual(r.path,resized.path);
}
assert.throws(()=>generate("tilt",0,1,42,{routes:"4"}),/available route count/);
console.log(checked,"generated Tilt trays passed independent shortest path, variation, recovery and omission checks.");
