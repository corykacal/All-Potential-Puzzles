// node test_tilt_mistake.js. Substitute one command, then complete the
// entire printed route before measuring how many more tilts are needed.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","core","tilt-mesh","tilt"]) require("./docs/"+name);
// Pin the entire version 1 catalog, including saved links without a layout.
const tilt=PuzzleLab.engines.tilt.legacy;
const generate=(family,level,size,seed,p={},mark="none")=>
  PuzzleLab.generate(family,level,size,seed,p,mark,undefined,true);
const {rooms,goal}=generate("tilt",1,1,42,{},"none").layout;
const commands="URDL";

// Build independent transitions by reading the nearest two wall indices
// of each horizontal or vertical lane through an open cell.
const stops=rooms.map(rows=>{
  const columns=rows.map((_,i)=>rows.map(row=>row[i]).join(""));
  return Array.from(rows.join(""),(cell,i)=>{
    if (cell==="#") return null;
    const n=rows.length, x=i%n, y=Math.floor(i/n);
    const left=rows[y].lastIndexOf("#",x)+1, up=columns[x].lastIndexOf("#",y)+1;
    const right=(rows[y]+"#").indexOf("#",x)-1, down=(columns[x]+"#").indexOf("#",y)-1;
    return {U:up*n+x,R:y*n+right,D:down*n+x,L:y*n+left};
  });
});
const states=new Map();
function node(pos) {
  const key=pos.join();
  if (!states.has(key)) states.set(key,{pos,next:{}});
  return states.get(key);
}
const win=node(goal);
for (const s of states.values()) for (const d of commands)
  s.next[d]=node(s.pos.map((cell,i)=>stops[i][cell][d]));
assert.equal(states.size,1630);

// Fresh forward BFS from each state, independent of the engine's reverse search.
function distance(start) {
  const seen=new Set([start]);
  let layer=[start];
  for (let steps=0;layer.length;steps++) {
    const next=[];
    for (const s of layer) {
      if (s===win) return steps;
      for (const d of commands) {
        const q=s.next[d];
        if (!seen.has(q)) {seen.add(q);next.push(q);}
      }
    }
    layer=next;
  }
  throw Error("Tilt can strand the pucks.");
}
for (const s of states.values()) s.distance=distance(s);

function* routes(s) {
  if (s===win) {yield "";return;}
  for (const d of commands) {
    const to=s.next[d];
    if (to.distance===s.distance-1)
      for (const suffix of routes(to)) yield d+suffix;
  }
}
function recovery(start,path) {
  const times=[];
  for (let i=0;i<path.length;i++) for (const d of commands) if (d!==path[i]) {
    let s=start;
    for (let j=0;j<path.length;j++) s=s.next[j===i?d:path[j]];
    times.push(s.distance);
  }
  return {worst:Math.max(0,...times),total:times.reduce((a,b)=>a+b,0),trials:times.length};
}
const order=(a,b)=>a.worst-b.worst || a.total-b.total;

let starts=0, candidates=0, trials=0, betterWorst=0, betterTotal=0;
for (const s of states.values()) {
  const scores=[...routes(s)].map(path=>({path,...recovery(s,path)}));
  const first=scores[0];
  // Stable sort preserves URDL enumeration among exact ties.
  const {path,...best}=scores.sort(order)[0];
  assert.equal(tilt.solve(s.pos).join(""),path);
  assert.deepEqual(tilt.recovery(s.pos),best);
  assert.equal(best.trials,3*s.distance);
  if (s.distance<4 || s.distance>18 || s.pos.some((x,i)=>x===goal[i])) continue;
  starts++;
  candidates+=scores.length;
  trials+=scores.length*best.trials;
  if (best.worst<first.worst) betterWorst++;
  else if (best.total<first.total) betterTotal++;
}
assert.deepEqual([starts,candidates,trials,betterWorst,betterTotal],[985,1786,68058,148,90]);

// Preserve the four seed 42 layouts and the original number of shortest
// routes. The chosen demonstration may change. Never add a move to it.
const presets=[
  [[16,17,9,8],2,"RULD"],
  [[21,10,23,0],2,"RDRURULD"],
  [[0,3,1,0],1,"RDLDRDLURULD"],
  [[5,22,18,21],5,"RULULDRURDLDLULURD"]
];
for (const [level,[start,count,word]] of presets.entries()) {
  const r=generate("tilt",level,1,42,{},"none");
  assert.deepEqual(r.layout.start,start);
  assert.equal(r.secondary[0],count);
  assert.equal(r.path.join(""),word);
  assert.equal(r.difficulty.value,word.length);
  assert.equal(r.walkthrough.length,word.length+1);
  let s=node(start);
  for (const d of r.path) s=s.next[d];
  assert.ok(s===win);
}

const witness=generate("tilt",1,1,28,{tilts:5},"none");
assert.deepEqual(witness.layout.start,[21,17,9,8]);
const start=node(witness.layout.start);
assert.deepEqual(recovery(start,"URULD"),{worst:13,total:57,trials:15});
assert.equal(witness.path.join(""),"ULURD");
assert.deepEqual(tilt.recovery(start.pos),{worst:7,total:49,trials:15});
console.log("Tilt recovery checked",states.size,"states and",trials,"single mistakes across",candidates,"shortest routes from",starts,"published starts.");
