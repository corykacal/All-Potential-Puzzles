// Run node test_dial_routes.js from the root. All geometry stays in memory.
"use strict";
const assert=require("node:assert/strict");
for (const file of ["geometry","core","dials","fastener"]) require("./docs/"+file+".js");
const {engines:{dials:{legacy:dials}},generate}=PuzzleLab;

// Independent search on physical configurations. Each action either slides
// the pin one interval or turns one disc at a bend, keeping the pin still.
// The state retains every current spoke, including at a shared bend.
function optimum(tracks) {
  const queue=[{h:0,spokes:tracks.map(()=>0),slides:0,turns:0,ticks:0}], seen=new Set();
  while (queue.length) {
    queue.sort((a,b)=>b.slides-a.slides || b.turns-a.turns || b.ticks-a.ticks);
    const s=queue.pop(), key=[s.h,...s.spokes].join();
    if (seen.has(key)) continue;
    seen.add(key);
    if (s.h===tracks[0].levels.at(-1)) return [s.slides,s.turns,s.ticks];
    for (const d of [-1,1]) {
      const h=s.h+d;
      if (tracks.every(({levels},i)=>{
        const j=s.spokes[i], a=levels[j], b=levels[j+1];
        return Math.min(a,b)<=h && h<=Math.max(a,b);
      })) queue.push({...s,h,slides:s.slides+1});
      tracks.forEach(({levels,ticks},i)=>{
        const j=s.spokes[i], k=j+d;
        if (k<0 || k>=ticks.length || levels[Math.max(j,k)]!==s.h) return;
        const spokes=s.spokes.slice();
        spokes[i]=k;
        queue.push({...s,spokes,turns:s.turns+1,ticks:s.ticks+Math.abs(ticks[k]-ticks[j])});
      });
    }
  }
  throw Error("No escape in the spoke search.");
}

// Determine the heading of each crossing from its two track positions.
// Check that every layer moves by the same signed radial distance.
function trace(tracks,path) {
  const slots=tracks.map(({levels,ticks})=>ticks.flatMap((tick,j)=>{
    const dh=levels[j+1]-levels[j];
    return Array.from({length:Math.abs(dh)},()=>({tick,sign:Math.sign(dh)}));
  }));
  assert.deepEqual(path[0],tracks.map(()=>0));
  assert.deepEqual(path.at(-1),slots.map(s=>s.length));
  let prior=tracks.map(()=>0), turns=0, ticks=0;
  const moves=path.slice(1).map((after,i)=>{
    const before=path[i];
    let sign;
    const angles=slots.map((slot,j)=>{
      const d=after[j]-before[j];
      assert.equal(Math.abs(d),1);
      const edge=slot[Math.min(after[j],before[j])];
      if (!j) sign=d*edge.sign;
      assert.equal(d*edge.sign,sign);
      if (edge.tick!==prior[j]) turns++;
      ticks+=Math.abs(edge.tick-prior[j]);
      return edge.tick;
    });
    prior=angles;
    return [sign,...angles];
  });
  assert.deepEqual([moves.length,turns,ticks],optimum(tracks));
  return {cost:[moves.length,turns,ticks],moves};
}

function generated(seed,levels,pairs,expected) {
  const r=generate("dials",1,1,seed,{levels,pairs,discs:3,samples:1},"none",undefined,true);
  const {tracks}=r.layout, {pitch}=r.recipe.params;
  assert.deepEqual(r.path,dials.solve(tracks));
  const {cost,moves}=trace(tracks,r.path);
  assert.deepEqual(cost,expected);
  assert.equal(r.metric[0],cost[0]);
  // Expand the visible pin strokes from the actual poses and compare every
  // interval with the path, including any inward moves at a repeated bend.
  const shown=[];
  let h=0;
  for (const {parts} of r.walkthrough.slice(1,-1)) {
    const position=(parts.at(-1).center[1]-20)/pitch, next=Math.round(position);
    assert.ok(Math.abs(position-next)<1e-7 && next!==h);
    const angles=tracks.map((_,i)=>{
      const tick=parts[i].rotate*12/Math.PI;
      assert.ok(Math.abs(tick-Math.round(tick))<1e-7);
      return Math.round(tick);
    });
    while (h!==next) {
      const d=Math.sign(next-h);
      shown.push([d,...angles]);
      h+=d;
    }
  }
  assert.deepEqual(shown,moves);
  assert.equal(h,levels);
  assert.ok(r.walkthrough.at(-1).parts.at(-1).center[1]>20+levels*pitch);
  return r;
}

// B can remain on the first spoke while A dips from level four to two
// and comes back. The first BFS route spent two extra turns on B.
const pair=[[0,4,2,4,1,5],[0,4,2,4,3,5]].map(levels=>({levels,ticks:[0,2,4,6,8]}));
assert.deepEqual(trace(pair,dials.solve(pair)).cost,[21,8,16]);

// These tab angles come from the original printed design at 931c62b.
// Recomputing grips from the faster route changes two of the three discs.
const game=generated(77,5,2,[23,12,38]);
const rim=19+5*game.recipe.params.pitch;
const grips=game.parts.slice(0,3).map(part=>{
  const angles=PuzzleGeometry.assemble(part).v.filter(([x,y])=>Math.hypot(x,y)>rim+3)
    .map(([x,y])=>(360+Math.atan2(x,y)*180/Math.PI)%360);
  return Math.round((Math.min(...angles)+Math.max(...angles))*5)/10;
});
assert.deepEqual(grips,[62.5,247.5,312.5]);

// The shortest route can require more turns than the global minimum.
assert.equal(generated(648,7,3,[45,22,50]).difficulty.value,18);

// Exchange two- and three-tick bends. The cheapest turn count is unchanged,
// but any route with 60 ticks now takes 5*28-60 = 80. Another takes 78.
const {tracks}=generated(1124,7,3,[65,28,60]).layout;
const swapped=tracks.map(({levels,ticks})=>({levels,ticks:ticks.map((t,i)=>5*i-t)}));
assert.deepEqual(trace(swapped,dials.solve(swapped)).cost,[65,28,78]);
console.log("Dials shortest routes, turn and angle ties, 3D walkthrough and grip positions passed.");
