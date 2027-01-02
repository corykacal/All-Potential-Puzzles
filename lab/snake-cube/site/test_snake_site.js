// The Snake page. Patches a temporary copy of docs/ and tests that copy.
//   node lab/snake-cube/site/test_snake_site.js                       installer, catalog, kits, walkthroughs, pictures, drawings
//   ... --all                                                         walk through every chain, not one per picture. Takes minutes
//   ... --browser CORE CHROME                                         then the real page. CORE is a playwright-core folder and
//                                                                     CHROME a browser program.
"use strict";
const assert=require("node:assert/strict"), fs=require("node:fs"), os=require("node:os"), path=require("node:path"), vm=require("node:vm");
const repo=path.join(__dirname,"../../.."), work=fs.mkdtempSync(path.join(os.tmpdir(),"snake-"));
process.on("exit",()=>fs.rmSync(work,{recursive:true,force:true}));
const {install,edits,own}=require("./snake/install.js");
const range=n=>Array.from({length:n},(_,i)=>i);

// ---- installer ----------------------------------------------------------------
function copy(name) {
  const docs=path.join(work,name);
  fs.cpSync(path.join(repo,"docs"),docs,{recursive:true});
  for (const f of fs.readdirSync(docs,{recursive:true})) fs.chmodSync(path.join(docs,f),0o755);
  return docs;
}
const snapshot=dir=>fs.readdirSync(dir,{recursive:true}).sort().filter(f=>fs.statSync(path.join(dir,f)).isFile())
  .map(f=>f+" "+fs.readFileSync(path.join(dir,f)).toString("base64"));
const docs=copy("docs"), before=snapshot(docs), written=install(docs).length;
if (!written) {
  // The site already has the Snake page, with the same files as here.
  assert.deepEqual(snapshot(docs),before);
  console.log("Installer: the site is up to date, and a run changes nothing.");
} else {
  assert.equal(written,edits.length+own.length);
  const once=snapshot(docs);
  assert.deepEqual(install(docs),[]);
  assert.deepEqual(snapshot(docs),once);
  // Any anchor that has changed stops the installer before it writes anything.
  for (const [file,,,line] of edits) {
    const dir=copy("changed"), name=path.join(dir,file);
    fs.writeFileSync(name,fs.readFileSync(name,"utf8").split("\n").map(row=>line.test(row)?row+" // changed":row).join("\n"));
    if (fs.readFileSync(name,"utf8").split("\n").some(row=>line.test(row))) {fs.rmSync(dir,{recursive:true}); continue;} // an open-ended anchor
    const before=snapshot(dir);
    assert.throws(()=>install(dir),new RegExp(file.replace(".","\\.")+": expected one line"));
    assert.deepEqual(snapshot(dir),before);
    fs.rmSync(dir,{recursive:true});
  }
  let other=null;
  try {other=require("./pockets/install.js").install;} catch {}
  if (other) {
    const files=[[install,other],[other,install]].map((order,i)=>{
      const dir=copy("both"+i);
      for (const run of order) run(dir);
      for (const run of order) assert.deepEqual(run(dir),[],"a second run must change nothing");
      return Object.fromEntries(fs.readdirSync(dir,{recursive:true}).filter(f=>/\.(js|css|html)$/.test(f)).map(f=>[f,fs.readFileSync(path.join(dir,f),"utf8").split("\n").sort().join("\n")]));
    });
    assert.deepEqual(files[0],files[1]);
    console.log("Installer: a second run changes nothing, a changed anchor stops it cleanly, and both orders with Pockets give the same lines.");
  } else console.log("Installer: a second run changes nothing, a changed anchor stops it cleanly. Pockets was not there to combine with.");
}

// ---- load the patched site up to the viewer --------------------------------------
const list=[...fs.readFileSync(path.join(docs,"index.html"),"utf8").matchAll(/<script defer src="([^"]+)"/g)].map(m=>m[1]);
for (const f of list.slice(0,list.indexOf("viewer.js"))) require(path.join(docs,f));
require(path.join(docs,"snake-play.js"));
const G=PuzzleGeometry, E=PuzzleLab.engines.snake, chains=E.catalog(), shapes=[...new Set(chains.map(e=>e.shape))];
assert.equal(E.title,"Snake"); assert.ok(E.subtitle.length<24); assert.ok(E.title.length<11);
assert.equal(E.fields[0][2].at(-1),E.own);
{ // The menu runs from easy to hard, and every chain of a picture has the number of ways the menu shows.
  const middle=s=>{const d=chains.filter(e=>e.shape===s).map(e=>e.deadEnds).sort((a,b)=>a-b); return d[d.length>>1];};
  E.fields[0][2].slice(0,-1).reduce((a,s)=>{assert.ok(middle(s)>=a); return middle(s);},0);
  for (const s of shapes) assert.equal(new Set(chains.filter(e=>e.shape===s).map(e=>e.targetFolds)).size,1);
}
assert.equal(E.defaults(1,1).shape,"Heart");

// ---- count every fold again with a plain search that shares no code with the site ----
function folds(cells,turns) {
  const at=new Map(cells.map((p,i)=>[p.join(),i])), n=cells.length, ways=[[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]];
  const next=cells.map(p=>ways.map(d=>at.get(p.map((v,k)=>v+d[k]).join())??-1));
  // The solid's own symmetries, from all 48 turns and mirrors of the axes.
  const same=[], orders=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  for (const o of orders) for (const s of range(8)) {
    const image=cells.map(p=>o.map((k,i)=>s>>i&1?-p[k]:p[k])), lo=[0,1,2].map(k=>Math.min(...image.map(p=>p[k]))), base=[0,1,2].map(k=>Math.min(...cells.map(p=>p[k])));
    const map=image.map(p=>at.get(p.map((v,k)=>v-lo[k]+base[k]).join()));
    const even=[0,3,4].includes(orders.indexOf(o)), flips=[0,1,2].filter(i=>s>>i&1).length%2;
    if (map.every(v=>v!==undefined)) same.push({map,turn:even===!flips});
  }
  const used=new Uint8Array(n), walk=new Uint8Array(n), all=new Set(), plain=new Set();
  const note=()=>{
    const names=same.map(({map,turn})=>({turn,name:Array.from(walk,c=>String.fromCharCode(48+map[c])).join("")}));
    const least=l=>l.map(x=>x.name).reduce((a,b)=>a<b?a:b);
    all.add(least(names));
    for (const way of [true,false]) {const l=names.filter(x=>x.turn===way); if (l.length) plain.add(least(l));} // the fold and its mirror image
  };
  // Every fold has a twin that starts in the first cell of its symmetry class.
  let dead=0, share=1;
  const go=(i,c,d)=>{
    if (i===n-1) {note(); return;}
    let any=false;
    for (let e=0;e<6;e++) {
      if (i && (turns[i]==="S"?e!==d:e>>1===d>>1)) continue;
      const q=next[c][e];
      if (q<0 || used[q]) continue;
      any=true; used[q]=1; walk[i+1]=q; go(i+1,q,e); used[q]=0;
    }
    if (!any) dead+=share;
  };
  for (const c of range(n)) {
    const twins=new Set(same.map(({map})=>map[c]));
    if (Math.min(...twins)<c) continue;
    share=twins.size; used[c]=1; walk[0]=c; go(0,c,-1); used[c]=0;
  }
  return {all:all.size,turns:plain.size,dead:Math.round(dead/same.length)};
}
{
  const t=Date.now(), brick=range(36).map(i=>[i%4,Math.floor(i/4)%3,Math.floor(i/12)]);
  const wanted=Object.fromEntries(JSON.parse(fs.readFileSync(path.join(__dirname,"../shape-snake/shapes.json"),"utf8")).map(s=>[s.id,s.cells.map(String).sort().join(" ")]));
  const id=s=>({"T-rex":"trex"}[s]||s.replace("Letter ","").replace(/^.{2,}$/,x=>x.toLowerCase()));
  for (const e of chains) {
    assert.match(e.turns,/^E[SC]{34}E$/); assert.ok(e.turns!==[...e.turns].reverse().join(""));
    assert.equal(e.target.map(String).sort().join(" "),wanted[id(e.shape)],e.id+" fills its solid");
    assert.equal(e.brick.map(String).sort().join(" "),brick.map(String).sort().join(" "));
    const a=folds(e.target,e.turns), b=folds(brick,e.turns), back=folds(e.target,[...e.turns].reverse().join(""));
    assert.deepEqual([a.all,a.turns,b.all,b.turns],[e.targetFolds,e.targetFoldsRot,e.brickFolds,e.brickFoldsRot],e.id+" fold counts");
    assert.equal(back.all,a.all); assert.equal(Math.min(a.dead,back.dead),e.deadEnds,e.id+" dead ends");
  }
  for (const s of ["Heart"]) assert.ok(chains.filter(e=>e.shape===s).every(e=>e.targetFolds===1),"the default picture folds one way");
  console.log(chains.length+" chains for "+shapes.length+" pictures: fold and dead end counts agree with an independent search ("+((Date.now()-t)/1000).toFixed(0)+" s). "+
    chains.filter(e=>e.targetFolds===1).length+" have one fold, the others "+[...new Set(chains.filter(e=>e.targetFolds>1).map(e=>e.targetFolds))].join(", ")+".");
}

// ---- kits -------------------------------------------------------------------------
const pictures=new Map();
{
  let kits=0, widest=0;
  const cube=new Map(), slow=[];
  for (const shape of shapes) {
    const levels=range(4).map(level=>new Set(range(40).map(seed=>E.pick(level,seed,shape).deadEnds)));
    levels.forEach((l,i)=>{if (i) assert.ok(Math.min(...l)>=Math.min(...levels[i-1]) && Math.max(...l)>=Math.max(...levels[i-1]),shape+" levels rise");});
    if (chains.filter(e=>e.shape===shape).length>3) levels.forEach((l,i)=>{if (i) assert.ok(Math.min(...l)>Math.max(...levels[i-1]),shape+" levels do not overlap");});
    for (const level of range(4)) {
      const t=Date.now(), r=PrintFit.choose("snake",level,42,{shape},"name"); slow.push(Date.now()-t); kits++;
      widest=Math.max(widest,...r.extent.slice(0,2));
      assert.equal(new Set(r.parts.map(p=>p.name)).size,r.parts.length);
      assert.equal(r.parts.length,SnakeMesh.outline(r.entry.target)?37:36);
      if (!level) for (const p of r.parts) {
        G.check(p);
        assert.ok(Math.abs(Math.min(...p.v.map(v=>v[2])))<1e-9);
        // Cubes of one kind are the same print in every kit of the same size.
        const key=[p.name.split(" ")[0],r.recipe.params.pitch].join(), text=JSON.stringify(p.v);
        if (r.parts.indexOf(p)<36) assert.equal(cube.get(key)??text,text,key); cube.set(key,text);
      }
      assert.equal(!!r.recipe.engraving,r.parts.length===37);
      if (r.recipe.engraving) assert.ok(r.recipe.engraving.pixel>=.44);
      assert.equal(r.metric[0],r.entry.deadEnds.toLocaleString("en-US")); assert.equal(r.secondary[0],r.entry.targetFolds);
      assert.match(r.difficultyNote,r.entry.targetFolds===1?/^One fold makes/:new RegExp("^"+r.entry.targetFolds+" different folds make"));
      assert.match(r.print,/elastic cord, 3 mm thick.*knot in one end.*Ink the slack cord at (\d+, ){4}\d+ and \d+ mm.*Add the cubes in this order.*clothes peg.*second knot at the last mark/);
      // Names count along the cord, and the brick hides the front that the picture shows.
      r.parts.slice(0,36).forEach((p,i)=>assert.equal(+p.name.split(" ")[1],i+1));
      const front=r.parts.slice(0,36).filter(p=>p.name.endsWith("red")), flat=Math.min(...r.entry.target.map(p=>p[1]));
      assert.equal(front.length,r.entry.target.filter(p=>p[1]===flat).length); assert.ok(front.every(p=>p.color===front[0].color));
      // Once the rows are full, the plate follows the cord.
      const cubesOn=r.plate.slice(0,36), rows=[...cubesOn].sort((a,b)=>a.origin[1]-b.origin[1] || a.origin[0]-b.origin[0]);
      assert.deepEqual(rows.map(p=>p.name),cubesOn.map(p=>p.name),"threading order on the plate");
      // The stringing order spells the chain.
      const order=r.print.match(/any way round: (.*?)\. After/)[1].split(", ").map(w=>w==="end"?"E":w.split(" ")[1][0].toUpperCase().repeat(+w.split(" ")[0])).join("");
      assert.equal(order,r.entry.turns);
      assert.doesNotMatch(r.solution,/blue|yellow|dark/i); assert.equal(r.solution.split("\n").length,r.walkthrough.length+1);
      // Same choices, same kit. A recipe keeps its layout.
      const again=PuzzleLab.generate("snake",level,r.recipe.size,42,JSON.parse(JSON.stringify(r.recipe.params)),"name");
      assert.equal(JSON.stringify(again.layout),JSON.stringify(r.layout));
      pictures.set(r.entry.id,r);
    }
  }
  assert.ok(widest<=220);
  for (const size of range(3)) for (const clearance of [.1,.2,.3]) for (const cord of [2.5,3]) {
    const r=PuzzleLab.generate("snake",1,size,42,{clearance,cord},"specs"); r.parts.forEach(p=>G.check(p)); kits++;
  }
  console.log(kits+" kits are closed solids with unique names. Widest automatic plate "+widest.toFixed(1)+" mm. Slowest kit "+Math.max(...slow)+" ms.");
}

// ---- walkthroughs, replayed in millimetres from the drawn vertices ---------------------
// Boxes a little smaller than the cubes must never meet. Returns true if they do.
function meet(a,b,half) {
  const d=b.c.map((v,i)=>v-a.c[i]);
  if (d[0]*d[0]+d[1]*d[1]+d[2]*d[2]>=12*half*half) return false;
  const test=l=>{
    const n=Math.hypot(...l); if (n<1e-6) return false;
    const r=[...a.axes,...b.axes].reduce((s,x)=>s+Math.abs(G.dot(x,l)),0)*half;
    return Math.abs(G.dot(d,l))>=r-1e-9;
  };
  return !a.axes.some(test) && !b.axes.some(test) && !a.axes.some(x=>b.axes.some(y=>test(G.cross(x,y))));
}
{
  let samples=0, longest=0, jars=0;
  const t0=Date.now(), every=process.argv.includes("--all");
  const some=every?chains:[E.pick(1,42,"Heart"),...shapes.slice(1).map(s=>chains.find(e=>e.shape===s))];
  for (const e of some) {
    const level=range(4).find(l=>range(60).some(s=>E.pick(l,s,e.shape)===e)), seed=range(60).find(s=>E.pick(level,s,e.shape)===e);
    const r=PuzzleLab.generate("snake",level,1,seed,{shape:e.shape},"none"), {pitch,clearance}=r.recipe.params, gap=2*clearance, side=pitch-gap;
    assert.equal(r.entry,e);
    const steps=r.walkthrough.length-1; longest=Math.max(longest,steps);
    assert.match(r.walkthrough.at(-1).caption,/You win!$/); assert.ok(r.walkthrough.slice(0,-1).every(w=>!/win/i.test(w.caption)));
    // Read each cube's place and turn from its vertices, not from the code that moved it.
    const marks=r.parts.slice(0,36).map(p=>{
      const o=p.v[0], x=p.v.reduce((a,b)=>G.sub(b,o).reduce((s,v)=>s+v*v,0)>G.sub(a,o).reduce((s,v)=>s+v*v,0)?b:a);
      const y=p.v.reduce((a,b)=>Math.hypot(...G.cross(G.sub(x,o),G.sub(b,o)))>Math.hypot(...G.cross(G.sub(x,o),G.sub(a,o)))?b:a);
      return [0,p.v.indexOf(x),p.v.indexOf(y)];
    });
    const unit=v=>v.map(x=>x/Math.hypot(...v));
    const frame=(v,m)=>{const a=unit(G.sub(v[m[1]],v[m[0]])), b=G.sub(v[m[2]],v[m[0]]), c=unit(G.cross(a,b)); return [a,G.cross(c,a),c];};
    const rest=r.parts.slice(0,36).map((p,i)=>({f:frame(p.v,marks[i]),o:p.v[marks[i][0]]}));
    const read=all=>all.slice(0,36).map((p,i)=>{
      const q=G.assemble(p), f=frame(q.v,marks[i]), g=rest[i];
      const turn=v=>{const k=g.f.map(a=>G.dot(a,v)); return [0,1,2].map(j=>k.reduce((s,x,n)=>s+x*f[n][j],0));};
      const axes=[[1,0,0],[0,1,0],[0,0,1]].map(turn), h=side/2;
      const c=q.v[marks[i][0]].map((v,j)=>v+turn(G.sub([h,h,h],g.o))[j]);
      // A rigid copy of the printed cube: every vertex is where the turn puts it.
      for (let n=0;n<q.v.length;n+=17) {const w=turn(G.sub(p.v===r.parts[i].v?p.v[n]:r.parts[i].v[n],g.o)); assert.ok(w.every((v,j)=>Math.abs(v+q.v[marks[i][0]][j]-q.v[n][j])<1e-6),"rigid");}
      return {c,axes,turn};
    });
    let before=null;
    const first=read(r.walkthrough[0].parts), last=read(r.walkthrough.at(-1).parts);
    for (const [pose,cells] of [[first,e.brick],[last,e.target]]) {
      const lo=[0,1,2].map(k=>Math.min(...pose.map(p=>p.c[k]))), base=[0,1,2].map(k=>Math.min(...cells.map(p=>p[k])));
      pose.forEach((p,i)=>p.c.forEach((v,k)=>assert.ok(Math.abs((v-lo[k])/pitch-(cells[i][k]-base[k]))<1e-6,e.id+" cube "+(i+1)+" is in its cell")));
    }
    // Where the cord leaves each cube, from the brick.
    const local=(pose,i,j)=>{const d=G.sub(pose[j].c,pose[i].c).map(v=>v/pitch); return pose[i].axes.map(a=>Math.round(G.dot(a,d)));};
    const out=range(35).map(i=>local(first,i,i+1)), into=range(35).map(i=>local(first,i+1,i));
    const mouth=(p,d)=>p.c.map((v,k)=>v+side/2*d.reduce((s,x,n)=>s+x*p.axes[n][k],0));
    for (let i=1;i<=steps;i++) {
      const m=e.moves[i-1], fine=m.type==="turn"?[.5,1]:range(every?12:8).map(k=>(k+1)/(every?12:8)), from=read(r.walkthrough[i-1].parts);
      for (const t of fine) {
        const parts=PuzzleMotion.pose(r,i,t), pose=read(parts); samples++;
        // Flat on the table at rest. Mid-turn a cube stands on its 1.2 mm bevel.
        const low=Math.min(...parts.flatMap(p=>G.assemble(p).v.map(v=>v[2])));
        assert.ok(low>-1e-6 && low<(t===1?1e-6:1.4),"stands on the table");
        let open=0;
        range(35).forEach(j=>{
          const gapNow=Math.hypot(...G.sub(mouth(pose[j],out[j]),mouth(pose[j+1],into[j])));
          if (gapNow>gap+1e-6) {open++; assert.equal(j,m.joint); assert.ok(m.s && gapNow<=pitch+gap+1e-6,"pulled no more than one cube apart");}
          // The cord runs straight across the joint.
          const a=out[j].reduce((s,x,n)=>s.map((v,k)=>v+x*pose[j].axes[n][k]),[0,0,0]), b=into[j].reduce((s,x,n)=>s.map((v,k)=>v+x*pose[j+1].axes[n][k]),[0,0,0]);
          assert.ok(G.dot(a,b)<-1+1e-9);
        });
        assert.ok(open<2);
        // Cubes that stay together keep their places, so test only pairs that move apart.
        if (m.type!=="turn") for (let a=0;a<=m.joint;a++) for (let b=m.joint+1;b<36;b++)
          assert.ok(!meet(pose[a],pose[b],side/2-.35),e.id+" step "+i+" at "+t.toFixed(2)+": cubes "+(a+1)+" and "+(b+1)+" collide");
        // No jumps between frames: a cube moves at most 2 cubes for each tenth of its farthest swing.
        if (before && m.type!=="turn") {
          const reach=Math.max(...pose.map(p=>Math.hypot(...G.sub(p.c,pose[m.joint].c))));
          assert.ok(Math.max(...pose.map((p,k)=>Math.hypot(...G.sub(p.c,before[k].c))))<(reach+2*pitch)*Math.PI*3/fine.length,"smooth");
        }
        before=pose;
      }
      const to=read(r.walkthrough[i].parts), caption=r.walkthrough[i].caption;
      if (m.type==="turn") {assert.match(caption,/Turn the whole snake/); continue;}
      // Which cubes turned against cube 18 or 19, how many and which way.
      const near=m.joint, far=m.joint+1, end=near+1>18, count=end?35-near:near+1;
      const words=count===1?(end?"the last cube":"cube 1"):"the "+(end?"last ":"first ")+count+" cubes";
      assert.ok(caption.includes((m.s?"Pull ":"Give ")+words),caption+" / "+words); assert.equal(/one cube away/.test(caption),!!m.s);
      const [held,moved]=end?[near,far]:[far,near], axis=unit(G.sub(from[moved].c,from[held].c));
      const mid=read(PuzzleMotion.pose(r,i,.5)), arm=from[moved].axes.find(x=>Math.abs(G.dot(x,axis))<.1);
      const k=from[moved].axes.indexOf(arm), sense=G.dot(G.cross(arm,mid[moved].axes[k]),axis), full=G.dot(arm,to[moved].axes[k]);
      assert.ok(Math.abs(full-(/half a turn/.test(caption)?-1:0))<1e-6,"quarter or half");
      if (/jar/.test(caption)) {jars++; assert.equal(sense>0,/opening a jar/.test(caption),"seen from the cubes that turn, a jar opens counterclockwise");}
      else assert.match(caption,/half a turn/);
    }
  }
  console.log("Walkthroughs of "+(every?"all ":"")+some.length+" chains, up to "+longest+" steps: "+samples+" poses are rigid, no cubes collide, the cord stays straight across every joint and "+jars+" turn directions match the words ("+((Date.now()-t0)/1000).toFixed(0)+" s).");
}

// ---- pictures and steps ------------------------------------------------------------------
{
  for (const r of pictures.values()) {
    // The drawings may look at the filled cells and the captions only.
    const blind=new Proxy(r,{get(target,key) {assert.ok(["solids","diagrams"].includes(key),"a picture must not read "+String(key)); return target[key];}});
    const [start,goal]=SnakePictures.pictures(blind);
    assert.equal(start.svg.match(/viewBox="[^"]+"/)[0],goal.svg.match(/viewBox="[^"]+"/)[0],"same scale");
    for (const {svg} of [start,goal]) assert.match(svg,/^<svg class="board" role="img"[^>]+aria-label="[^"]+">(<(rect|polygon) [^<>]+\/>)+<\/svg>$/);
    assert.equal(start.caption,"Start · Solid brick, 4 × 3 × 3 cubes"); assert.ok(goal.caption.startsWith("Win · "+r.entry.shape+", "));
    // Sorted cells, so that no order of the chain can leak.
    for (const cells of r.solids) assert.deepEqual(cells,[...cells].sort((p,q)=>p[2]-q[2]||p[1]-q[1]||p[0]-q[0]));
    const steps=playSteps(r);
    assert.equal(steps.length,4); steps.forEach(s=>assert.ok(s.length<136,s)); assert.match(steps[3],/^Win when all 36 cubes make/);
    // Setup, rules and print text name no cube in the brick. That is for the solution.
    for (const s of [...steps,r.rules,r.startText,r.winText]) assert.doesNotMatch(s,/cube \d|layer|\bfirst\b|\blast\b/);
  }
  // Three tints that print as clearly different grays.
  const gray=c=>[1,3,5].reduce((s,i,k)=>s+[.299,.587,.114][k]*parseInt(c.slice(i,i+2),16),0);
  const tints=[...new Set(SnakePictures.faces(chains[0].target).map(f=>f.color))].map(gray).sort((a,b)=>a-b);
  assert.equal(tints.length,3); assert.ok(tints[1]-tints[0]>35 && tints[2]-tints[1]>35);
  console.log("Pictures of "+pictures.size+" kits show cells only, at one scale, in three grays at least "+Math.min(tints[1]-tints[0],tints[2]-tints[1]).toFixed(0)+" levels apart.");
}

// ---- Draw your own ------------------------------------------------------------------------
{
  const on=rows=>new Set(rows.flatMap((row,y)=>[...row].flatMap((c,x)=>c==="X"?[9*y+x]:[])));
  const say=rows=>SnakePlay.verdict(on(rows));
  assert.match(say(["XX"]).text,/^Add 16 more squares/); assert.match(say(["XXXXXXXXX","XXXXXXXXX","X"]).text,/^Remove 1 square\./);
  const apart=say(["XXXXXXXXX","XXXXXXXX.",".........","........X"]); assert.match(apart.text,/^Join the marked/); assert.deepEqual(apart.bad,[35]);
  const arms=say(["....X....","....X....","....X....","....X....","XXXXXXXXX","....X....","....X....","....X....","....XX..."]);
  assert.match(arms.text,/^4 arms meet/); assert.deepEqual(arms.bad,[40]); assert.ok(!arms.ok);
  assert.ok(say(["XXXXXX","XXXXXX","XXXXXX"]).ok);
  assert.deepEqual(SnakePlay.rows(on([".........","..X......",".XX......"])),[".X","XX"]);
  // The worker gets the scripts as text. They must run without a page.
  const room=vm.createContext({}), t=Date.now(), rows=["XXX...","XXX...","XXX...","XXXXXX","XXX..."];
  vm.runInContext(SnakeCode.map(f=>"("+f+")();").join("\n")+"\nconst job="+SnakePlay.job+";",room);
  room.rows=rows;
  const seen=vm.runInContext('const run=job(rows,1), seen=[]; let x; do {x=run.next(); if (!x.done) seen.push(x.value.part);} while (!x.done); ({seen,best:x.value})',room);
  assert.ok(seen.seen.length>3 && seen.seen.every((v,i)=>v>=0 && v<=1 && (!i || v>=seen.seen[i-1]-1e-9)),"progress rises");
  const drawing=rows.join("/")+" "+seen.best.turns+" "+E.writeRoute(seen.best.moves), params={shape:E.own,drawing};
  const r=PuzzleLab.generate("snake",1,1,42,params,"name"), found=folds(r.entry.target,r.entry.turns);
  assert.equal(r.entry.targetFolds,found.all); assert.equal(r.metric[0],r.entry.deadEnds.toLocaleString("en-US"));
  assert.equal(r.difficulty,undefined,"a drawing has no level");
  const saved=JSON.parse(JSON.stringify(r.recipe)), back=PuzzleLab.generate(saved.family,saved.level,saved.size,saved.seed,saved.params,saved.mark);
  assert.equal(JSON.stringify(back.layout),JSON.stringify(r.layout)); assert.deepEqual(back.walkthrough.map(w=>w.caption),r.walkthrough.map(w=>w.caption));
  const spoil=text=>assert.throws(()=>PuzzleLab.generate("snake",1,1,42,{shape:E.own,drawing:text},"name"));
  const [p,c,w]=drawing.split(" ");
  for (const text of ["",p,p+" "+c,p+" "+c.replace("SC","CS")+" "+w,p+" "+c+" "+w.slice(0,-2),p+" "+c+" "+w.replace(/^../,"9a"),p+" "+c+" "+w+" x","XXXXXX/XXXXXX/XXXXXX "+c+" "+w,p.replace("XXX","XX.")+" "+c+" "+w,p+" "+c+" *---0000"]) spoil(text);
  console.log("Drawings: verdicts name the reason, a search without a page found a snake in "+((Date.now()-t)/1000).toFixed(0)+" s, its recipe rebuilds the same layout and ten damaged ones are refused.");
}

// ---- the real page -----------------------------------------------------------------------
async function browser(core,program) {
  const {chromium}=require(path.resolve(core)), b=await chromium.launch({executablePath:program,args:["--use-angle=swiftshader","--enable-unsafe-swiftshader","--no-sandbox"]});
  const url="file://"+docs+"/index.html", log=[];
  for (const [width,height,worker] of [[1440,1000,true],[390,844,false]]) {
    const ctx=await b.newContext({viewport:{width,height},acceptDownloads:true}), p=await ctx.newPage();
    if (!worker) await p.addInitScript(()=>{window.Worker=function(){throw Error("none");};});
    p.on("pageerror",e=>log.push(e.message));
    const ready=()=>p.waitForFunction(()=>document.getElementById("wait").hidden,null,{timeout:60000}), text=id=>p.evaluate(id=>document.getElementById(id).textContent,id);
    await p.goto(url+"#snake"); await ready();
    assert.match(await text("presetInfo"),/^Heart/); assert.ok(await p.evaluate(()=>document.documentElement.scrollWidth<=innerWidth));
    for (const v of ["win","exploded","plate","label","solve"]) await p.click('button[data-val="'+v+'"]');
    for (let i=await p.evaluate(()=>+timeline.max);i>0;i--) {await p.click("#next"); await p.click("#next"); await p.click("#previous");}
    await p.evaluate(()=>{timeline.value=timeline.max; timeline.dispatchEvent(new Event("input"));});
    assert.match(await text("instruction"),/You win!$/);
    await p.click('#snakeShapes button[data-shape="Key"]'); await ready(); assert.match(await text("presetInfo"),/^Key/); assert.match(await text("scoreNote"),/^2 ways/);
    await p.click("#defaults"); await ready(); assert.match(await text("presetInfo"),/^Heart/);
    await p.click('#snakeShapes button[data-shape="'+E.own+'"]'); assert.ok(await p.isDisabled("#snakeFind")); assert.match(await text("presetInfo"),/^Heart/);
    for (const [r,row] of ["XXX","XXX","XXX","XXXXXX","XXX"].entries()) for (const c of range(row.length)) await p.click('#snakeGrid button[data-cell="'+(9*(r+2)+c+2)+'"]');
    assert.equal(await text("snakeCount"),"18 of 18 squares");
    await p.click("#snakeFind"); await p.waitForTimeout(300); await p.click("#snakeStop"); assert.match(await text("snakeVerdict"),/^Stopped/);
    await p.click("#snakeFind"); await p.waitForFunction(()=>!snakeFind.hidden,null,{timeout:180000}); await ready();
    assert.match(await text("snakeVerdict"),/^Done/); assert.match(await text("presetInfo"),/^Your drawing/);
    const [down]=await Promise.all([p.waitForEvent("download"),p.click("#save")]), file=path.join(work,"recipe.json"); await down.saveAs(file);
    const score=await text("scoreNote");
    await p.click("#defaults"); await ready(); await p.setInputFiles("#recipe",file); await p.waitForFunction(()=>/^Your/.test(presetInfo.textContent),null,{timeout:30000});
    assert.equal(await text("scoreNote"),score);
    const [pdf]=await Promise.all([p.waitForEvent("download"),p.click("#pdf")]); assert.match(pdf.suggestedFilename(),/^snake-.*\.pdf$/);
    await ctx.close();
  }
  await b.close();
  assert.deepEqual(log,[]);
  console.log("The page works in a real browser at 1440 and 390 pixels, opened as a file, with a worker and without one.");
}
const at=process.argv.indexOf("--browser");
if (at>0) browser(process.argv[at+1],process.argv[at+2]).catch(e=>{console.error(e); process.exit(1);});
