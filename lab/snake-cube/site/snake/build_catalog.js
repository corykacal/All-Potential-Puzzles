// Write snake-catalog.js, the chains that the website offers.
//   node build_catalog.js [--more FILE] [--routes FILE] [--tries 200] [--docs FOLDER]
// Chains come from ../../shape-snake/catalog.json, from the present
// snake-catalog.js and from lines "shape TURNS" in FILE. Folds and dead ends of
// the last two are counted here. Each chain gets a short folding route, which
// takes seconds to find, so a known route is kept. Saves after every chain.
"use strict";
const fs=require("node:fs"), path=require("node:path"), here=__dirname;
const option=(name,other)=>{const i=process.argv.indexOf(name); return i<0?other:process.argv[i+1];};
const docs=option("--docs",path.join(here,"../../../../docs")), lab=path.join(here,"../../shape-snake");
for (const f of ["geometry.js","core.js"]) require(path.join(docs,f));
for (const f of ["snake.js","snake-motion.js","snake-mesh.js"]) require(path.join(lab,f));
const out=path.join(here,"snake-catalog.js");
if (fs.existsSync(out)) require(out); else globalThis.SnakeCatalog={};
require("./snake.js");
const {readPath,writePath,readRoute,writeRoute}=PuzzleLab.engines.snake, S=ShapeSnake;

const names={heart:"Heart",dog:"Dog",cat:"Cat",duck:"Duck",giraffe:"Giraffe",dinosaur:"Dinosaur",trex:"T-rex",camel:"Camel",
  tree:"Tree",chair:"Chair",armchair:"Armchair",sofa:"Sofa",bed:"Bed",bench:"Bench",boat:"Boat",train:"Train",
  umbrella:"Umbrella",key:"Key",mug:"Mug",arrow:"Arrow",A:"Letter A",E:"Letter E",T:"Letter T"};
const cells=Object.fromEntries(JSON.parse(fs.readFileSync(path.join(lab,"shapes.json"),"utf8")).map(s=>[s.id,s.cells]));
const brick=S.solid(S.BRICK), rows=new Map();
const same=t=>{const r=[...t].reverse().join(""); return r<t?r:t;};
function add(id,turns,known) {
  const key=id+" "+same(turns);
  if (rows.has(key)) return;
  let e=known;
  if (!e) {
    const g=S.solid(cells[id]), a=S.count(g,turns), b=S.count(brick,turns);
    e={target:a.fold,brick:b.fold,targetFolds:a.folds,targetFoldsRot:a.foldsRot,brickFolds:b.folds,brickFoldsRot:b.foldsRot,deadEnds:S.grade(g,turns)};
  }
  rows.set(key,{...e,id,turns});
}
for (const e of JSON.parse(fs.readFileSync(path.join(lab,"catalog.json"),"utf8"))) {
  add(e.shape,e.turns,e);
  // One chain can make two pictures.
  for (const o of e.also||[]) add(o.shape,e.turns,{...e,target:o.fold,targetFolds:o.folds,targetFoldsRot:o.foldsRot,deadEnds:o.deadEnds});
}
const ids=Object.fromEntries(Object.entries(names).map(([id,n])=>[n,id])), routes=new Map();
for (const [name,list] of Object.entries(SnakeCatalog)) for (const r of list) {
  routes.set(r[5]+r[6],r[7]);
  add(ids[name],S.turnsOf(readPath(r[5])));
}
if (option("--more")) for (const line of fs.readFileSync(option("--more"),"utf8").split("\n")) if (line.trim()) add(...line.trim().split(/\s+/));
if (option("--routes")) for (const r of Object.values(JSON.parse(fs.readFileSync(option("--routes"),"utf8"))))
  if (r.ok) routes.set("turns "+r.turns,writeRoute(r.moves));

const done={};
function save() {
  const text=Object.entries(done).filter(([,l])=>l.length).map(([n,l])=>JSON.stringify(n)+":[\n"+l.map(r=>JSON.stringify(r)).join(",\n")+"]").join(",\n");
  fs.writeFileSync(out,`// Written by build_catalog.js. One row per chain, fewest dead ends first:
// [dead ends, folds of the picture, telling mirror images apart, folds of the
// brick, telling mirror images apart, picture, brick, folding route].
globalThis.SnakeCatalog={
${text}
};
`);
}
for (const [id,name] of Object.entries(names)) {
  // Keep only the chains with the fewest ways to fold, one where that exists.
  const all=[...rows.values()].filter(r=>r.id===id), rank=r=>1000*r.targetFolds+r.brickFolds, best=Math.min(...all.map(rank));
  done[name]=[];
  for (const e of all.filter(r=>rank(r)===best).sort((a,b)=>a.deadEnds-b.deadEnds)) {
    const target=writePath(e.target), start=writePath(e.brick);
    const fits=r=>{
      if (!r) return null;
      try {
        const moves=readRoute(r), end=SnakeMotion.verify(e,moves).ok && SnakeMotion.pose(e,moves,moves.length);
        return end && end.every((c,i)=>c.t.join()===e.target[i].join())?r:null;
      } catch {return null;}
    };
    let route=fits(routes.get(target+start))||fits(routes.get("turns "+e.turns));
    if (!route) {
      const r=SnakeMotion.analyse(e,{via:"short",tries:+option("--tries",200)});
      route=r.moves && fits(writeRoute(r.moves));
      if (!route) {console.log(name,e.turns,"has no route, left out"); continue;}
    }
    done[name].push([e.deadEnds,e.targetFolds,e.targetFoldsRot,e.brickFolds,e.brickFoldsRot,target,start,route]);
    save();
  }
  console.log(name.padEnd(10),done[name].map(r=>r[0]+" ("+readRoute(r[7]).length+")").join("  "),"folds "+Math.floor(best/1000)+", brick "+best%1000);
}
save();
console.log(Object.values(done).flat().length+" chains, "+fs.statSync(out).size+" bytes");
