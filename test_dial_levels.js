// Run with node test_dial_levels.js. Everything stays in memory.
"use strict";
const assert=require("node:assert/strict");
for (const file of ["geometry","lettering","engrave","labels","core","options","dials","fastener"])
  require("./docs/"+file+".js");
const {engines:{dials:{legacy:dials}},generate}=PuzzleLab;

// Independent 0/1 search. Unlike minimumTurns this explicitly retains pin
// height. Closure within each cost layer walks one radial interval at a time.
// A charged edge changes exactly one disc and never changes the radius.
function turnsByHeight(tracks) {
  const goal=tracks[0].levels.at(-1);
  const start=[0,...tracks.map(()=>0)], seen=new Set();
  let layer=[start];
  for (let cost=0;layer.length;cost++) {
    const next=[];
    for (const state of layer) {
      const key=state.join();
      if (seen.has(key)) continue;
      seen.add(key);
      const [h,...spokes]=state;
      if (h===goal) return cost;
      for (const d of [-1,1]) {
        if (tracks.every(({levels},i)=>{
          const j=spokes[i], a=levels[j], b=levels[j+1];
          return h+d>=Math.min(a,b) && h+d<=Math.max(a,b);
        })) layer.push([h+d,...spokes]);
        tracks.forEach(({levels,ticks},i)=>{
          const j=spokes[i], k=j+d;
          if (k<0 || k>=ticks.length || levels[Math.max(j,k)]!==h) return;
          const s=state.slice();
          s[i+1]=k;
          next.push(s);
        });
      }
    }
    layer=next;
  }
  throw Error("No escape in the independent search.");
}

// Replay rotations and pin travel directly from the 3D solution frames.
function replay(r) {
  const tracks=r.layout.tracks, spoke=tracks.map(()=>0);
  let h=0, crossings=0, turns=0;
  for (const {parts} of r.walkthrough.slice(1,-1)) {
    const height=(parts.at(-1).center[1]-20)/r.recipe.params.pitch;
    const target=Math.round(height);
    assert.ok(Math.abs(height-target)<1e-6);
    tracks.forEach(({levels,ticks},i)=>{
      const j=ticks.findIndex(t=>Math.abs(t*Math.PI/12-parts[i].rotate)<1e-6);
      assert.ok(j>=0);
      if (j!==spoke[i]) {
        assert.equal(Math.abs(j-spoke[i]),1);
        assert.equal(levels[Math.max(j,spoke[i])],h);
        spoke[i]=j;
        turns++;
      }
      const lo=Math.min(levels[j],levels[j+1]), hi=Math.max(levels[j],levels[j+1]);
      assert.ok(lo<=Math.min(h,target) && Math.max(h,target)<=hi);
    });
    crossings+=Math.abs(target-h);
    h=target;
  }
  assert.deepEqual(spoke,tracks.map(t=>t.ticks.length-1));
  assert.equal(h,tracks[0].levels.at(-1));
  assert.equal(crossings,r.metric[0]);
  assert.equal(turns,r.difficulty.value);
}

const expectedTurns=[18,54,90,342], expectedCrossings=[25,73,121,457];
const seenLayouts=new Set();
let count=0;
for (const [seed,size] of [[0,0],[42,0],[42,1],[42,2],[999999,2]]) {
  let hardware;
  for (let level=0;level<=3;level++) {
    const defaults=dials.defaults(level,size);
    const editor=PuzzleOptions.editor(dials,level,size,seed);
    const {params,options}=editor;
    assert.ok(options.profile.includes("Generated"));
    assert.ok(options.minimum.includes(expectedCrossings[level]));
    assert.ok(options.maximum.includes(expectedCrossings[level]));
    const game=generate("dials",level,size,seed,params,"specs",undefined,true);
    const {tracks}=game.layout;
    assert.equal(tracks.length,3);
    assert.ok(tracks.every(t=>t.levels.at(-1)===7 && t.ticks.length===7));
    assert.deepEqual(game.difficulty,{value:expectedTurns[level],unit:"turns",metric:"Shortest solution"});
    assert.equal(game.difficulty.value,turnsByHeight(tracks));
    assert.equal(game.metric[0],expectedCrossings[level]);
    assert.ok(game.recipe.engraving.pixel>=0.44);
    replay(game);
    // Exclude the optional text, which explicitly names the difficulty.
    const setup=game.parts.slice(-3).map(p=>[p.name,p.size]);
    if (hardware) assert.deepEqual(setup,hardware);
    hardware=setup;
    const key=JSON.stringify(tracks);
    if (seed!==42 || size===0) {
      assert.ok(!seenLayouts.has(key));
      seenLayouts.add(key);
    }
    assert.equal(defaults.pitch,[6,6.8,8.4][size]);
    count++;
  }
}

// A custom exact filter can override the preset. The two different costs
// remain independently measured on existing random and fixed designs.
for (const overrides of [
  {minimum:25,maximum:25},{samples:24,levels:5,pairs:2},
  {profile:"Research 57"},{profile:"Nested",pairs:1,levels:7}
]) {
  const r=generate("dials",1,1,42,overrides,"none",undefined,true);
  assert.equal(r.difficulty.value,turnsByHeight(r.layout.tracks));
  assert.equal(r.metric[0],overrides.minimum??(overrides.profile==="Research 57"?57:
    overrides.profile==="Nested"?53:21));
}
console.log("Dials verified",count,"presets. Minimum disc turns",expectedTurns,"and crossings",expectedCrossings);
