// node test_block_levels.js — verify the four opening bands on one target.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","core","blocks","options"]) require("./docs/"+name+".js");
const {engines:{blocks},generate}=PuzzleLab;

// Verify from the cells alone. Slide each possible moving group by one
// cube at a time, counting a split only if both halves come apart too.
// The opposite direction is covered by exchanging the two halves.
function measure(pieces,limit) {
  const groups=Array.from({length:16},(_,mask)=>pieces.filter((_,i)=>mask&(1<<i)));
  const cells=groups.map(g=>g.flat());
  const occupied=cells.map(points=>new Set(points.map(p=>p.join())));
  function clears(s,t,d) {
    for (const p of cells[s]) {
      const q=p.slice();
      while (++q[d]<(d===2?2:4)) if (occupied[t].has(q.join())) return false;
    }
    return true;
  }
  const memo=[];
  function split(mask) {
    if (memo[mask]) return memo[mask];
    if (groups[mask].length===1) return {plans:1};
    let openings=0,plans=0;
    for (let s=1;s<mask;s++) {
      if ((s&mask)!==s) continue;
      const t=mask^s;
      if (Math.min(groups[s].length,groups[t].length)>limit) continue;
      const ways=split(s).plans*split(t).plans;
      if (ways) for (let d=0;d<3;d++) if (clears(s,t,d)) {
        openings++;
        plans+=ways;
      }
    }
    return memo[mask]={openings,plans};
  }
  return split(15);
}

// Check the entire pool, including alternate orientations and packings.
// The selector uses the maximum opening count of each viable shape.
const brackets=[new Set(),new Set(),new Set(),new Set()];
const pairs=[];
for (const shape of blocks.census()) {
  const candidates=[];
  for (const cover of shape.all) {
    const pieces=cover.cover.map(mask=>Array.from({length:32},(_,i)=>i)
      .filter(i=>mask&(1<<i)).map(i=>[i%4,Math.floor(i/4)%4,Math.floor(i/16)]));
    const singles=measure(pieces,1);
    const {openings,plans}=singles.plans?singles:measure(pieces,2);
    const cost=singles.plans?1:plans?2:Infinity;
    assert.deepEqual([cover.cost,cover.options,cover.plans],[cost,openings,plans]);
    if (plans) candidates.push({cost,openings,plans});
  }
  if (!candidates.length) continue;
  const cost=Math.min(...candidates.map(c=>c.cost));
  const best=candidates.filter(c=>c.cost===cost);
  const max=Math.max(...best.map(c=>c.openings));
  if (cost===1) brackets[max>=6?0:1].add(max);
  else pairs.push(...best.filter(c=>c.openings===max));
}
const plans=pairs.map(c=>c.plans);
for (const p of pairs) {
  if (p.plans===Math.max(...plans)) brackets[2].add(p.openings);
  if (p.plans===Math.min(...plans)) brackets[3].add(p.openings);
}
assert.deepEqual(brackets.map(b=>[Math.min(...b),Math.max(...b)]),[[6,18],[4,4],[2,2],[1,1]]);

for (const seed of [0,1,42,997,999999]) for (let level=0;level<4;level++) {
  const r=generate("blocks",level,1,seed);
  assert.equal(r.layout.pieces.length,4);
  assert.ok(r.layout.pieces.every(p=>p.length===8));
  assert.deepEqual(PuzzleGeometry.bounds(r.layout.pieces.flat()).size,[3,3,1]);
  const {openings,plans}=measure(r.layout.pieces,level<2?1:2);
  assert.ok(brackets[level].has(openings));
  assert.deepEqual(r.difficulty,{value:openings,unit:"first splits",metric:"Available openings"});
  assert.equal(r.metric[0],openings);
  assert.equal(r.planCount,plans);
  if (level>=2) {
    assert.equal(measure(r.layout.pieces,1).plans,0);
    assert.equal(plans,level===2?8:1);
  }
}
const custom={assembly:"Custom box"};
const editor=PuzzleOptions.editor(blocks,3,1,42,custom);
assert.equal(editor.params.count,10);
for (const count of [10,12]) {
  assert.ok(editor.options.count.includes(count));
  const r=generate("blocks",3,1,42,{...custom,count});
  assert.equal(r.layout.pieces.length,count);
  assert.equal(r.difficulty,undefined);
}
console.log("Interlocks verified on 4 × 4 × 2: 6–18, 4, 2 and 1 first splits. Custom boxes retained.");
