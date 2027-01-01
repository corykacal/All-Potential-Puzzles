// Run node test_kits.js from the repository root. All meshes stay in memory.
"use strict";
const assert=require("node:assert/strict");
const html=require("node:fs").readFileSync("./docs/index.html","utf8");
for (const [,file] of html.matchAll(/<script[^>]+src="([\w-]+\.js)"/g)) {
  if (file==="viewer.js") break;
  if (file!=="player.js") require("./docs/"+file);
}
const G=PuzzleGeometry;

function shape({v,f,size}) {
  // Ignore triangulation seams but preserve every crease, including the
  // ribs on the grips and the position of the bore through the key.
  const seen=new Map(), creases=[];
  for (const t of f) {
    const normal=G.normal(...t.map(i=>v[i]));
    for (let i=0;i<3;i++) {
      const a=t[i], b=t[(i+1)%3], key=Math.max(a,b)*v.length+Math.min(a,b);
      const other=seen.get(key);
      if (!other) seen.set(key,normal);
      else if (G.dot(normal,other)<1-1e-10) creases.push([a,b]);
    }
  }
  // Four quarter turns with either face up. Reversing one horizontal
  // axis also reverses Z, so a mere reflection cannot pass as a flip.
  const vertices=v.map(q=>q.map((x,i)=>Math.round((x-size[i]/2)*1e6)));
  let best;
  for (const flip of [1,-1]) for (let turn=0;turn<4;turn++) {
    const keys=vertices.map(([x,y,z])=>{
      y*=flip;
      for (let i=0;i<turn;i++) [x,y]=[-y,x];
      return [x,y,flip*z].join();
    });
    const edges=creases.map(([a,b])=>keys[a]<keys[b]?keys[a]+"/"+keys[b]:keys[b]+"/"+keys[a]);
    const s=edges.sort().join("|");
    if (best===undefined || s<best) best=s;
  }
  return best;
}

// Compare individual STLs to exclude plate translations and pose metadata.
// Match changed entries as a multiset of solids, including duplicate bars.
// Trays and checking lids must be exactly identical, underside included.
const bytes=p=>Buffer.from(G.stl([p]));
function compare(a,b,id) {
  assert.deepEqual(a.recipe.engraving,b.recipe.engraving,id+" engraving");
  assert.equal(a.parts.length,b.parts.length,id+" inventory");
  assert.equal(a.checker?.index,b.checker?.index,id+" checker");
  if (a.checker) assert.equal(a.layout.goal,b.layout.goal,id+" lid goal");
  const wanted=[], found=[];
  for (const [i,p] of a.parts.entries()) {
    const q=b.parts[i];
    if (bytes(p).equals(bytes(q))) continue;
    assert.ok(i!==0 && i!==a.checker?.index,id+" changed "+p.name);
    wanted.push(shape(p));
    found.push({name:q.name,key:shape(q)});
  }
  for (const {name,key} of found) {
    const i=wanted.indexOf(key);
    assert.ok(i>=0,id+" changed the printed shape or quantity of "+name);
    wanted.splice(i,1);
  }
}

let total=0;
function check(family,form,count,options={}) {
  const name=[family,form,options.kit].filter(Boolean).join(" ");
  for (const mark of options.kit?["specs"]:["none","name","specs"]) {
    const challenges=new Set();
    let reference;
    for (const seed of [42,979]) for (const level of mark==="specs"?[0,1,2,3]:[0,3]) {
      const build=extra=>{
        const id=[name,mark,seed,level,extra?.rule].join(" ");
        // Only version 1 Roll and Tilt have universal boards.
        const legacy=!!PuzzleLab.engines[family].legacy;
        const result=PuzzleLab.generate(family,level,1,seed,{...options,...extra},mark,form,legacy);
        assert.equal(result.plate.length,count,id);
        assert.equal(Boolean(result.recipe.engraving),mark!=="none",id);
        assert.equal(Boolean(result.checker),form==="gate",id);
        if (reference) compare(reference,result,id);
        else reference=result;
        challenges.add(JSON.stringify(family==="toggles"?result.recipe.params.rule:result.layout));
        total++;
      };
      build();
      if (form==="posts" && seed===979) {
        build({rule:"Free"});
        build({mode:"Moving dot"});
      }
      if (family==="toggles" && seed===979) build({rule:"Shell"});
      if (family==="quilt" && seed===979) build({sweeps:"Single"});
    }
    assert.ok(challenges.size>1,name+" tested only one challenge");
  }
}

check("sliders",undefined,12);
check("ferry","corners",21);
for (const kit of [undefined,"Bend","Beam"]) {
  const opts=kit?{kit}:{};
  check("ferry","grips",8,opts);
  check("ferry","gate",9,opts);
}
check("breakwater","posts",26);
check("toggles",undefined,11);
check("quilt",undefined,10);
check("quilt",undefined,13,{cols:4});
check("roll",undefined,2);
check("tilt",undefined,5);
// A change of route should replace just the board, even when labels are
// disabled. Check loose parts in local coordinates, ignoring plate layout.
for (const family of ["tilt","roll"]) if (PuzzleLab.engines[family].legacy) {
  const [a,b]=[42,979].map(seed=>PuzzleLab.generate(family,1,1,seed,{},"none"));
  assert.ok(!a.reusable && !b.reusable);
  assert.equal(a.recipe.version,2);
  assert.ok(!bytes(a.parts[0]).equals(bytes(b.parts[0])));
  for (let i=1;i<a.parts.length;i++) assert.ok(bytes(a.parts[i]).equals(bytes(b.parts[i])));
}
console.log(total+" kit builds passed inventory, geometry, underside and lid checks.");
