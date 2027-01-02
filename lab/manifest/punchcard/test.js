// node lab/manifest/punchcard/test.js          every check but the meshes, about 2 s
// node lab/manifest/punchcard/test.js meshes   the parts as JSON for meshes.py
"use strict";
const assert=require("node:assert"),{motion}=require("../../engine/load.js");
require("./punchcard.js"); const exact=require("./exact.js"),tilt=require("./tilt.js");
// Does some dock join other positions than its rule says?
const leaks=(spec,r)=>r.rooms.size!==spec.places.reduce((a,b)=>a*b,1) || r.docks.some((d,e)=>{
  const all=[...r.rooms.values()].map(s=>[...s]); if (all.some(s=>s.length!==1)) return true;
  const have=d.map(g=>g.map(k=>[...r.rooms.get(k)].join()).sort().join("~")).sort().join(" ");
  const want=new Set(); for (const s of all) { const u=Punchcard.code(spec,[...s[0]].map(Number)); for (const [,v] of Punchcard.pushes(spec,spec.docks.map((_,i)=>+(i===e)),u)) want.add([u,v].map(c=>Punchcard.decode(spec,c).join("")).sort().join("~")); }
  return have!==[...want].sort().join(" ");
});
const {cube,chain,decode,pushes,solve,mazes}=Punchcard,M=PunchcardMesh;
const many=spec=>spec.places.reduce((a,b)=>a*b,1),str=(spec,u)=>decode(spec,u).join("");
const only=(spec,e)=>spec.docks.map((_,i)=>+(i===e));
// Pairs of positions that rule e joins on paper.
const paper=(spec,e)=>{ const s=new Set(); for (let u=0;u<many(spec);u++) for (const [,v] of pushes(spec,only(spec,e),u)) s.add([str(spec,u),str(spec,v)].sort().join("~")); return [...s].sort(); };
function shapes(spec,o) {
  const r=exact(M.plan(spec),o),name=a=>[...r.rooms.get(a)].join("/");
  return {...r,name,rooms:[...r.rooms.values()].map(s=>[...s].join("/")).sort(),docks:r.docks.map(l=>l.map(g=>g.map(name).sort())),off:r.off.map(name)};
}
function same(spec,o) {
  const r=shapes(spec,o),all=Array.from({length:many(spec)},(_,u)=>str(spec,u)).sort();
  assert.deepEqual(r.rooms,all,"with the bar up every slider is held at one of its places");
  r.docks.forEach((groups,e)=>{ groups.forEach(g=>assert(g.length===2)); assert.deepEqual(groups.map(g=>g.join("~")).sort(),paper(spec,e),"dock "+e); });
  assert.deepEqual(r.off,[spec.places.map(m=>m-1).join("")],"the bar leaves at one position only");
  return r;
}
if (process.argv[2]==="meshes") {
  const spec=cube(3),p=M.plan(spec),mx=(p.left+p.right)/2,parts=M.parts(p,spec.docks.map(()=>1));
  const put=(name,pose)=>{ const q=parts.find(q=>q.name===name),mesh=PuzzleCheck.world(q),{m,t}=motion(pose); return {f:mesh.f,v:mesh.v.map(v=>[0,1,2].map(i=>m[3*i]*v[0]+m[3*i+1]*v[1]+m[3*i+2]*v[2]+t[i]))}; };
  console.log(JSON.stringify({bar:put("Bar",M.stand(p,mx,M.Z.high)),card:put("Card"),tray:put("Tray"),floor:put("Floor"),docks:spec.docks,sliders:[1,2,3].map(i=>put("Slider "+i)),X:p.X.map(x=>x-mx),step:p.step,pitch:M.PITCH,low:M.Z.low,high:M.Z.high,want:spec.docks.map((_,e)=>paper(spec,e)[0].split("~"))}));
} else {
  const box=cube(3);
  for (const slack of [0,.4,.7]) { const r=same(box,{slack}); console.log("3 sliders, slack "+slack+" mm: "+r.cells+" cells, each of 12 holes joins exactly its two positions"); }
  // tilt.js finds more motions than the plastic has. Held level it must agree with
  // the rules. Free to lean, it lets one end drop, see the limits in README.md.
  for (const thin of [0,.2]) { const r=tilt(M.plan(box),{thin,level:true}); assert(!leaks(box,r)); } console.log("tilt.js with a level bar: the same pairs");
  { const r=tilt(M.plan(box),{thin:0}); assert(leaks(box,r)); console.log("tilt.js with a leaning bar: a dock can join pairs it should not, a known limit"); }
  // A card is a choice of holes, so its puzzle is the union of what they join.
  const r=shapes(box,{slack:.5}),goal=7; let solved=0;
  for (let s=0;s<4096;s++) {
    const open=box.docks.map((_,e)=>s>>e&1),far=new Map([["000",0]]),queue=["000"];
    for (const u of queue) r.docks.forEach((g,e)=>{ if (open[e]) for (const [a,b] of g) for (const [x,y] of [[a,b],[b,a]]) if (x===u && !far.has(y)) { far.set(y,far.get(u)+1); queue.push(y); } });
    const want=solve(box,open); assert.equal(far.get("111"),want.length); assert.equal(far.size,want.reach); solved+=far.has("111");
  }
  console.log("all 4,096 cards: the parts play the rules of the card. The bar can come off with "+solved+" of them");
  const loose=shapes(box,{slack:.5,without:"ledges"}); assert(loose.rooms.length<8); console.log("without the ledges: the sliders run free, as they should in this failing case");
  assert.throws(()=>same(box,{slack:.8})); console.log("slack 0.8 mm: leaks, so the limit lies between 0.7 and 0.8 mm");
  for (const n of [4,5,6]) { const spec=chain(n),all=solve(spec,spec.docks.map(()=>1)); same(spec,{slack:.5}); console.log("chain of "+n+": exact, "+n+" holes, "+all.length+" pushes"); }
  same(cube(4),{slack:.5}); console.log("4 sliders: exact for all 32 holes, so for all 2^32 cards");
  const pick=PuzzleLab.random(7);
  for (let k=0;k<25;k++) {
    const places=Array.from({length:2+pick(3)},()=>2+pick(2)),docks=Array.from({length:6+pick(7)},()=>{ const free=pick(places.length),from=pick(places[free]-1);
      return {free,from,to:from+1,need:places.map((m,i)=>{ if (i===free) return null; const s=Array.from({length:m},(_,k)=>k).filter(()=>pick(2)); return s.length?s:[pick(m)]; })}; });
    same({places,docks},{slack:.5});
  }
  console.log("25 random lists of rules, 2 to 4 sliders with 2 or 3 places: exact");
  for (const n of [3,5,7]) { const m=mazes(3,n); console.log(n+" pushes: "+m.length+" cards without loops, blind play takes "+m.at(-1).wander.toFixed(0)+" to "+m[0].wander.toFixed(0)+" pushes"); }
}
