// Run node test_reset.js from the repository root. All meshes stay in memory.
"use strict";
const assert=require("node:assert/strict");
const html=require("node:fs").readFileSync("./docs/index.html","utf8");
for (const [,file] of html.matchAll(/<script[^>]+src="([\w-]+\.js)"/g)) {
  if (file==="viewer.js") break;
  if (file!=="player.js") require("./docs/"+file);
}
const G=PuzzleGeometry;
const near=(a,b)=>Math.abs(a-b)<0.00004; // float32 at the largest plate coordinate
const same=(a,b)=>a.every((x,i)=>near(x,b[i]));
const world=p=>G.assemble({...p,v:p.v.map(q=>G.sub(q,p.origin))});
const pose=p=>[p.name,p.center,p.rotate,p.invert];

// The exported tray must have one uninterrupted playing plane. The
// underside can carry a label, and tactile notches can cut into the rim.
function checkSurface(r) {
  const tray=world(r.plate[0]), {layout,recipe:{params}}=r;
  const side=(layout.n||layout.side||5)*params.pitch, floor=params.floor??2.4;
  assert.equal(r.recipe.guide,undefined);
  assert.ok(same(tray.size.slice(0,2),[side+5.2,side+5.2]),"Unexpected tray extension");
  assert.ok(same(tray.center.slice(0,2),[0,0]));
  let area=0;
  for (const face of tray.f) {
    const [a,b,c]=face.map(i=>tray.v[i]);
    if ([a,b,c].every(p=>near(p[2],floor))) area+=G.cross(G.sub(b,a),G.sub(c,a))[2]/2;
  }
  // The four 0.25 mm inside radii remove about 0.055 square millimetres.
  assert.ok(Math.abs(area-side*side)<.1,"Incomplete or engraved tray floor");
  assert.ok(tray.v.every(([,,z])=>near(z,0) || near(z,.6) || z>floor-.00004));
  for (const step of r.walkthrough) assert.equal(step.parts[0],r.parts[0]);
}

function checkLidNotch(r) {
  const tray=world(r.plate[0]), top=tray.size[2], half=tray.size[0]/2;
  const {index,center}=r.checker;
  const lid=G.assemble({...r.parts[index],center}), edge=lid.size[1]/2;
  // Both inner and outer shoulders span the rim. The lid's matching
  // alignment cut must land on the same +Y side after turning it over.
  for (const y of [half-2.6,half]) for (const x of [-4,0,4]) {
    assert.ok(tray.v.some(p=>same(p,[x,y,x===0?top-1.4:top])),"Missing tray V-notch");
    assert.ok(lid.v.some(p=>same([x,x===0?edge-1.8:edge],p)),"Lid faces the wrong edge");
  }
  assert.match(r.setupText,/setup PDF/);
}

function checkNotches(r) {
  const {pitch:p,floor,side}=r.recipe.params, half=side*p/2;
  const tray=world(r.plate[0]), a=world(r.plate[1]), top=tray.size[2];
  const grip=G.bounds(a.v.filter(v=>near(v[2],a.size[2]+floor)));
  const [x,y]=grip.lo.map((v,i)=>(v+grip.hi[i])/2);
  const end=r.walkthrough.at(-1).parts[1];
  assert.ok(same([x,y],a.center) && same([half-p,y],end.center));
  const bottoms=tray.v.filter(v=>v[2]>floor+0.1 && v[2]<top-0.1);
  assert.equal(bottoms.length,10);
  // Both ends and shoulders of each V must span the full 2.6 mm rim.
  function notch(a,b,dx,dy,depth) {
    assert.ok(bottoms.some(v=>same(v,[a,b,top-depth])));
    for (const sign of [-1,1])
      assert.ok(tray.v.some(v=>same(v,[a+sign*dx,b+sign*dy,top])));
  }
  for (const edge of [half,half+2.6]) {
    notch(-edge,y,0,2.6,1.4);
    notch(x,edge,2.6,0,1.4);
    for (const step of [-1,0,1]) notch(edge,y+step*p*0.28,0,1.2,1.2);
  }
}

const cases=[
  ["sliders",{side:4,count:4,long:0,pitch:12,floor:1.6,depth:5}],
  ["sliders",{side:9,count:16,long:4,four:3,pitch:26,floor:4,depth:14}],
  ["breakwater",{board:"Turn the Tide",pitch:14}],
  ["breakwater",{board:"13 × 13",pitch:28}],
  ...["Ferry","Bend","Beam"].map(kit=>["ferry",{kit,pitch:18.5}]),
  ["ferry",{kit:"Generated",count:6,side:4,pitch:12,floor:1.6}],
  ["ferry",{kit:"Generated",count:10,side:7,pitch:30,floor:4}],
  ...["corners","grips","gate"].map(form=>["ferry",{},form]),
  ...["posts","switches","lid"].map(form=>["breakwater",{},form])
];
for (const [i,[family,params,form]] of cases.entries()) {
  const make=mark=>PuzzleLab.generate(family,1,1,42,params,mark,form);
  const plain=make("none"), r=make(i%2?"specs":"name");
  assert.deepEqual(r.layout,plain.layout);
  assert.deepEqual(r.path,plain.path);
  assert.equal(r.walkthrough.length,plain.walkthrough.length);
  r.walkthrough.forEach(({parts},j)=>{
    assert.deepEqual(parts.slice(1).map(pose),plain.walkthrough[j].parts.slice(1).map(pose));
  });
  for (const kit of [plain,r]) {
    checkSurface(kit);
    if (family==="sliders") checkNotches(kit);
    if (form==="lid" || form==="gate") checkLidNotch(kit);
  }
}

// Compare individual downloads so a different plate placement cannot
// affect the result. New challenges can change the lid, never the base.
for (const mark of ["none","name","specs"]) {
  const make=(level,seed,rule)=>PuzzleLab.generate("breakwater",level,1,seed,
    {board:"5 × 5",rule},mark,"lid");
  const a=make(1,42,"Protected"), b=make(3,997,"Free");
  assert.notDeepEqual(a.layout,b.layout);
  const bytes=r=>Buffer.from(G.stl([r.parts[0]]));
  assert.ok(bytes(a).equals(bytes(b)),"A different challenge changed the reusable "+mark+" tray");
}
console.log("Clean tray floors, reusable lid trays, rim alignment and walkthrough poses passed.");
