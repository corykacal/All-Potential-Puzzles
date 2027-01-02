// Run with node test_options.js from the repo root. No files or network.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","core","ferry","corners","breakwater","blocks","dials","sliders","options","relay"])
  require("./docs/"+name+".js");
const {ferry,breakwater,blocks,sliders,dials:{legacy:dials}}=PuzzleLab.engines;
const {editor}=PuzzleOptions, seed=42;
const sorted=values=>[...new Set(values)].sort((a,b)=>a-b);
const ints=(first,last)=>Array.from({length:last-first+1},(_,i)=>i+first);

function edit(engine,overrides={},level=1) {
  const state=editor(engine,level,1,seed,overrides);
  const {params:p,options:o}=state;
  for (const [key,values] of Object.entries(o)) {
    assert.ok(values.length && values.includes(p[key]),engine.title+" invalid "+key);
    assert.equal(new Set(values).size,values.length);
  }
  for (const key of engine.inactive?.(p)??[]) assert.ok(!(key in o),key+" should be hidden");
  if (o.minimum || o.maximum) {
    assert.ok(o.minimum.every(x=>x>0 && (!p.maximum || x<=p.maximum)));
    assert.ok(o.maximum.every(x=>x>=p.minimum || (engine===sliders && x===0)));
  }
  // Applying an already normalized setting must leave both menus unchanged.
  assert.deepEqual(editor(engine,level,1,seed,p),state);
  return state;
}
function verifyScores(engine,overrides,level) {
  const {params:p,options:o}=edit(engine,overrides,level);
  const scores=engine.distances(p,level,seed);
  assert.ok(scores.length);
  assert.deepEqual(o.minimum,scores.filter(d=>!p.maximum || d<=p.maximum));
  assert.deepEqual(o.maximum,scores.filter(d=>d>=p.minimum).concat(engine===sliders?[0]:[]));
  // Ask the generator for each exact endpoint, using the same sample.
  for (const d of new Set([p.minimum,p.maximum||scores.at(-1)])) {
    const result=engine.build({...p,minimum:d,maximum:d},level,seed);
    assert.equal(result.metric[0],d);
  }
}

for (const engine of [...Object.values(PuzzleLab.engines),PuzzleCorners]) {
  const printKeys=engine.printFields.map(f=>f[0]);
  const {options}=editor(engine,1,1,seed,{},false);
  assert.deepEqual(Object.keys(options),printKeys);
  for (const [key,,min,max,step=1] of engine.printFields) {
    const list=options[key];
    assert.equal(list[0],min);
    assert.equal(list.at(-1),max);
    assert.equal(list.length,1+Math.round((max-min)/step));
    list.forEach((x,i)=>assert.ok(Number.isFinite(x) && Math.abs(x-min-i*step)<1e-8));
  }
}

// All controls below are pinned to the solved batch, including holes in it.
for (const engine of [sliders,dials,PuzzleCorners]) {
  verifyScores(engine,{},1);
  verifyScores(engine,{minimum:90,maximum:7},1);
  verifyScores(engine,{minimum:6,maximum:30},2);
}
const small=edit(sliders,{side:4,count:26,long:20,four:14,blocked:7,minimum:80,maximum:5});
assert.deepEqual(small.options.count,ints(3,7));
assert.deepEqual(small.options.four,[0]);
assert.deepEqual(small.options.long,[0]);
assert.ok(small.params.blocked<=2);
assert.equal(small.options.maximum.at(-1),0);
assert.equal(edit(sliders,{side:4,count:3,long:0,maximum:0}).params.maximum,0);
const empty=editor({...sliders,distances:()=>[]},1,1,seed);
assert.ok(empty.options.count && !empty.options.minimum && !empty.options.maximum);

// Search stays opt-in. A successful suggestion must build with the same
// seed and print settings, even if the caller retained stale move bounds.
function recover(engine,level,overrides) {
  const p={...engine.defaults(level,1),...overrides,minimum:80,maximum:82,gap:.35};
  assert.deepEqual(engine.distances(p,level,seed),[]);
  const suggestion=PuzzleOptions.suggest(engine,level,1,seed,Object.freeze(p));
  assert.ok(suggestion?.label);
  const q=suggestion.params;
  for (const [key] of engine.printFields) assert.equal(q[key],p[key]);
  assert.deepEqual(edit(engine,q,level).params,q);
  const result=engine.build(q,level,seed);
  assert.ok(result.metric[0]>=q.minimum && (!q.maximum || result.metric[0]<=q.maximum));
  assert.equal(PuzzleOptions.suggest(engine,level,1,seed,q),null);
  return q;
}
const shorter=recover(sliders,3,{side:9,count:23,long:20,four:1,blocked:7});
assert.deepEqual([shorter.side,shorter.count,shorter.long,shorter.four,shorter.blocked],[9,23,0,0,7]);
const fewer=recover(sliders,1,{side:6,count:17,long:0,four:0,blocked:4});
assert.ok(fewer.side===6 && fewer.count<17);
const simpler=recover(dials,1,{discs:6,pairs:5,levels:6,samples:1});
assert.deepEqual([simpler.discs,simpler.pairs,simpler.levels],[6,1,6]);
assert.equal(PuzzleOptions.suggest(dials,1,1,seed,{profile:"Nested"}),null);
assert.equal(PuzzleOptions.suggest(blocks,1,1,seed,{}),null);

for (const discs of ints(2,6)) {
  const {params:p,options:o}=edit(dials,{profile:"Nested",discs,pairs:5,levels:5});
  assert.deepEqual(o.pairs,ints(1,5).filter(k=>(2*k+1)**discs<=4096));
  assert.deepEqual(o.levels,ints(2*discs+1,13));
  assert.equal(p.levels,2*discs+1);
  assert.equal(p.pairs,o.pairs.at(-1));
  assert.ok(!o.minimum && !o.maximum && !o.samples);
}
const nested=edit(dials,{profile:"Nested",discs:3,pairs:1,levels:5});
assert.equal(dials.build(nested.params,1,seed).metric[0],53);
const fixed=edit(dials,{profile:"Research 57"});
assert.ok(!fixed.options.discs && !fixed.options.pairs && !fixed.options.levels);
assert.equal(dials.build(fixed.params,1,seed).metric[0],57);

// Compare Ferry against the full packing census, independent of its limits().
const pool=ferry.catalog("Ferry");
for (const filters of [{},{minimum:9,maximum:10},{minimum:40,maximum:2,minMovers:11,minNewSquares:5},
                       {packing:"Any",minimum:4,maximum:8,minMovers:3,minNewSquares:2}]) {
  const {params:p,options:o}=edit(ferry,filters);
  const matches=pool.filter(a=>(p.packing==="Any" || a.count===1) &&
    a.movers>=p.minMovers && a.newSquares>=p.minNewSquares);
  const lengths=sorted(matches.map(a=>a.path.length));
  assert.deepEqual(o.minimum,lengths.filter(x=>x<=p.maximum));
  assert.deepEqual(o.maximum,lengths.filter(x=>x>=p.minimum));
  assert.ok(!o.side && !o.count);
  assert.ok(lengths.includes(ferry.build(p,1,seed).path.length));
}
const custom=edit(ferry,{kit:"Generated",side:4,count:4,minMovers:11});
assert.ok(custom.options.side && custom.options.count && !custom.options.packing);
assert.ok(custom.params.minMovers<=4);
ferry.build(custom.params,1,seed);

// Enumerate every 5 × 5 tiling without assuming which exit strips it has.
// BFS from each open start, using player moves rather than the
// generator's cached graph or the published distance tables.
function exitScores(guard) {
  const board=Array(25).fill("");
  board[12]=".";
  const starts=[];
  function tile() {
    const i=board.indexOf("");
    if (i<0) {
      const state=board.join("");
      if (breakwater.frame(state,5,guard).open.length) starts.push(state);
      return;
    }
    for (const [step,letter] of [[1,"H"],[5,"V"]]) {
      if ((step===1 && i%5===4) || board[i+step]!=="") continue;
      board[i]=letter;
      board[i+step]=letter.toLowerCase();
      tile();
      board[i]=board[i+step]="";
    }
  }
  tile();
  assert.equal(starts.length,112);
  const scores={One:[],Two:[]}, targets=new Map();
  for (const targetExits of Object.keys(scores)) {
    const {layout}=breakwater.build({...breakwater.defaults(1,1),board:"5 × 5",
      rule:guard?"Protected":"Free",targetExits},1,seed);
    targets.set(layout.goal,targetExits);
  }
  for (const start of starts) {
    const seen=new Set([start]),queue=[[start,0]];
    for (const [state,d] of queue) {
      const {legal}=breakwater.frame(state,5,guard);
      if (d && targets.has(state)) scores[targets.get(state)].push(d);
      for (const [x,y] of legal) {
        const next=breakwater.flip(state,5,x,y);
        if (!seen.has(next)) { seen.add(next);queue.push([next,d+1]); }
      }
    }
  }
  return scores;
}
for (const rule of ["Free","Protected"]) {
  for (const [targetExits,scores] of Object.entries(exitScores(rule==="Protected"))) {
    const {params:p,options:o}=edit(breakwater,{board:"5 × 5",rule,targetExits,minimum:1,maximum:80});
    const lengths=sorted(scores);
    assert.deepEqual(o.minimum,lengths);
    assert.deepEqual(o.maximum,lengths);
    const {layout,path}=breakwater.build({...p,minimum:p.maximum},1,seed);
    assert.equal(path.length,p.maximum);
    const goal=breakwater.frame(layout.goal,5,rule==="Protected");
    if (targetExits!=="Any") assert.equal(goal.open.length,targetExits==="Two"?2:1);
  }
}
const stale=edit(breakwater,{targetExits:"Two",minimum:9,maximum:7});
assert.equal(stale.params.minimum,9);
assert.equal(stale.params.maximum,9);
assert.ok(!edit(breakwater,{board:"Turn the Tide"}).options.targetExits);

const pair=edit(blocks,{assembly:"Pair required",surface:"24–30 faces"});
assert.deepEqual(pair.options.surface,["Any","32 faces","34 faces"]);
assert.equal(pair.params.surface,"Any");
assert.equal(blocks.build(pair.params,1,seed).secondary[0],"Pair");
assert.ok(!edit(blocks,{assembly:"Pair required",surface:"32 faces"}).options.plans);
assert.ok(!edit(blocks,{assembly:"False Twin"}).options.surface);
const box=edit(blocks,{assembly:"Custom box",width:8,depth:4,height:2,count:8});
assert.deepEqual(box.options.count,ints(2,12));
assert.deepEqual(blocks.build(box.params,1,seed).layout.box,[8,4,2]);
for (let level=0;level<4;level++) {
  verifyScores(PuzzleCorners,{},level);
  const {params:p,options:o}=edit(PuzzleLab.engines.relay,{},level);
  const all=PuzzleLab.engines.relay.catalog(p.rails,p.sectors);
  assert.deepEqual(sorted(o.crossings),sorted(all.map(row=>row.score[0])));
  assert.equal(o.rank.at(-1),Math.min(64,all.filter(row=>row.score[0]===p.crossings).length));
  const box=edit(blocks,{},level);
  if (level===3) assert.equal(box.params.count,10);
}
console.log("Workshop options passed for all six families, including Corner Run.");
