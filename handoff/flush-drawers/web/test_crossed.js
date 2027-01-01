"use strict";
// node --test test_crossed.js   Set WORKSHOP_DOCS if the engine scripts live somewhere else.
const test=require("node:test"),assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const folders=[process.env.WORKSHOP_DOCS,path.join(__dirname,"docs"),__dirname,path.join(__dirname,"../mech")].filter(Boolean);
const find=name=>folders.map(f=>path.join(f,name)).find(fs.existsSync);
// The site copy of core.js sits beside geometry.js. ../prototype/core.js is a different file.
const site=path.dirname(find("geometry.js"));
for (const file of [path.join(site,"geometry.js"),path.join(site,"core.js"),
  ...["crossed.js","crossed-mesh.js","flush.js","drawers.js"].map(find)]) require(file);
const C=Crossed,G=PuzzleGeometry,families=["flush","drawers"];
const build=(family,level,seed,options={},size=0)=>PuzzleLab.generate(family,level,size,seed,options,"none");

// A second solver that shares no code with crossed.js. Every pin is tested at every stop.
function legal(d,s) {
  for (let i=0;i<d.nx;i++) for (let j=0;j<d.ny;j++) if (!d.rule[i*d.ny+j][s[i]*d.m+s[d.nx+j]]) return false;
  return true;
}
const finished=(d,s)=>d.gem===undefined?s.join()===d.home.join():s[d.nx+d.gem]===d.m-1;
function shortest(d) {
  if (!legal(d,d.start)) return;
  let layer=[d.start];
  const seen=new Set([d.start.join()]);
  for (let pushes=0;layer.length;pushes++) {
    if (layer.some(s=>finished(d,s))) return pushes;
    const next=[];
    for (const s of layer) for (let b=0;b<s.length;b++) for (const e of [1,-1])
      for (let v=s[b]+e;v>=0 && v<d.m;v+=e) {
        const t=s.slice(); t[b]=v;
        if (!legal(d,t)) break;
        if (!seen.has(t.join())) {seen.add(t.join());next.push(t);}
      }
    layer=next;
  }
}

test("the same seed rebuilds the same puzzle without clocks or Math.random",t=>{
  t.mock.method(Date,"now",()=>{throw Error("clock");});
  t.mock.method(performance,"now",()=>{throw Error("clock");});
  t.mock.method(Math,"random",()=>{throw Error("random");});
  for (const family of families) {
    const first=build(family,2,42);
    assert.notDeepEqual(build(family,2,43).layout,first.layout);
    const again=build(family,2,42);
    assert.deepEqual(again.layout,first.layout);
    assert.deepEqual(again.path,first.path);
    assert.deepEqual(again.plate,first.plate);
  }
});

test("solver agrees with an independent search on random boards",()=>{
  const random=PuzzleLab.random(5);
  let solved=0,stuck=0;
  for (let k=0;k<400;k++) {
    const drawers=k%2,nx=2+random(2),ny=2,m=3+random(2),n=nx+ny;
    const d={nx,ny,m,home:C.range(n).map(()=>drawers?0:random(m)),start:C.range(n).map(()=>random(m)),
      rule:C.range(nx*ny).map(()=>C.range(m*m).map(()=>+(random(12)>0))),...(drawers?{gem:1}:{})};
    const expected=shortest(d),path=C.solve(d);
    assert.equal(path?.length,expected);
    if (path) solved++; else stuck++;
  }
  assert.ok(solved>50 && stuck>50,solved+" solved, "+stuck+" stuck");
});

test("difficulty rises strictly at a fixed size",()=>{
  for (const family of families) {
    const {targets}=PuzzleLab.engines[family];
    assert.equal(targets.length,4);
    for (const seed of [0,1,42,977,123456,999999]) {
      const counts=[0,1,2,3].map(level=>{
        const r=build(family,level,seed),n=shortest(r.layout);
        assert.equal(r.path.length,n);
        assert.equal(r.difficulty.value,n);
        assert.equal(n,targets[level]);
        // Every bar has a job, and Flush never starts with most bars already level.
        assert.equal(new Set(r.path.map(p=>p.bar)).size,r.layout.nx+r.layout.ny);
        if (family==="flush") assert.ok(r.layout.start.filter((v,i)=>v!==r.layout.home[i]).length>=3);
        return n;
      });
      assert.ok(counts.every((n,i)=>!i || n>counts[i-1]),family+" "+seed+" "+counts);
    }
  }
});

// Flood each wall from the frame through cell sides only.
function hangs(rule,m) {
  const wall=new Set(rule.flatMap((open,k)=>open?[]:[k])),edge=k=>k<m || k>=m*m-m || k%m===0 || k%m===m-1;
  let front=[...wall].filter(edge);
  while (front.length) {
    front.forEach(k=>wall.delete(k));
    front=[...wall].filter(k=>[k-m,k+m,k%m?k-1:-1,k%m<m-1?k+1:-1].some(o=>o>=0 && o<m*m && !rule[o] && !wall.has(o)));
  }
  return !wall.size;
}
test("walls hang from their frame",()=>{
  for (const family of families) for (let seed=0;seed<8;seed++) {
    const {layout}=build(family,seed%4,seed);
    for (const rule of layout.rule) assert.ok(hangs(rule,layout.m));
  }
  const island=Array(25).fill(1); island[12]=0;
  const corner=Array(25).fill(1); corner[0]=corner[6]=0;
  for (const rule of [island,corner]) {assert.equal(C.anchored(rule,5),false);assert.equal(hangs(rule,5),false);}
  const arm=Array(25).fill(1); arm[2]=arm[7]=arm[12]=0;
  assert.equal(C.anchored(arm,5),true);
});

test("seeds change the routes, beyond renaming or mirroring bars",()=>{
  const orders=n=>n===2?[[0,1],[1,0]]:[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  const key=({nx,ny,m,rule})=>orders(nx).flatMap(a=>orders(ny).flatMap(b=>[0,1].flatMap(fu=>[0,1].map(fv=>
    a.map(i=>b.map(j=>C.range(m*m).map(k=>rule[i*ny+j][(fu?m-1-Math.floor(k/m):Math.floor(k/m))*m+(fv?m-1-k%m:k%m)]).join("")))
      .join())))).sort()[0];
  for (const family of families) {
    const keys=C.range(10).map(seed=>key(build(family,1,seed).layout));
    assert.equal(new Set(keys).size,10);
  }
});

const solids=parts=>parts.map(p=>({name:p.name,...G.assemble(p)}));
function inside(part,[x,y,z]) {
  // Ray parity with a slanted ray, so it never grazes an edge of the square grid.
  const d=[.8113,.5171,.0137];
  let hits=0;
  for (const f of part.f) {
    const [a,b,c]=f.map(i=>part.v[i]),e=G.sub(b,a),g=G.sub(c,a),h=G.cross(d,g),q=G.dot(e,h);
    if (Math.abs(q)<1e-12) continue;
    const s=G.sub([x,y,z],a),u=G.dot(s,h)/q,r=G.cross(s,e),v=G.dot(d,r)/q;
    if (u>=0 && v>=0 && u+v<=1 && G.dot(g,r)/q>0) hits++;
  }
  return hits%2===1;
}
// Read the pins from the lower bars' vertices, at mid height inside the windows.
function pinPoints(part,low) {
  const top=Math.max(...part.v.map(v=>v[2]));
  return part.v.filter(v=>v[2]>low+.5 && v[2]<top-.1).map(([x,y,z])=>[x,y,z-1]);
}
function collides(parts) {
  const all=solids(parts),upper=all.filter(p=>p.name.startsWith("Upper"));
  const low=Math.min(...upper[0].v.map(v=>v[2]));
  return all.filter(p=>p.name.startsWith("Lower")).some(bar=>{
    const points=pinPoints(bar,low);
    assert.ok(points.length);
    return points.some(p=>upper.some(u=>inside(u,p)));
  });
}
test("meshes are closed, one piece and printable at every size",()=>{
  for (const family of families) {
    const {fields,printFields}=PuzzleLab.engines[family];
    const most=Object.fromEntries(fields.slice(0,2).map(f=>[f[0],f[3]]));
    for (const [options,size] of [[{},0],[{},1],[{},2],[{clear:.25},2],[{clear:.5},0],[most,0]]) {
      const r=build(family,3,7,options,size);
      for (const p of [...r.parts,...r.plate]) assert.ok(G.check(p)>0,p.name);
      // A downward face above the bed on a bar means the mesh folded over itself.
      for (const p of r.parts.filter(p=>/bar/.test(p.name))) for (const f of p.f) {
        const pts=f.map(i=>p.v[i]);
        assert.ok(G.normal(...pts)[2]>-.75 || pts.every(v=>v[2]<.05),p.name+" folds at pitch "+r.recipe.params.pitch);
      }
      assert.ok(!collides(r.parts));
    }
    assert.equal(printFields[0][0],"pitch");
  }
});

test("every walkthrough pose is legal in the solids, and wrong pushes are not",()=>{
  for (const family of families) for (const level of [0,2]) {
    const r=build(family,level,42),{layout:d,path,walkthrough}=r,state=d.start.slice();
    assert.equal(walkthrough.length,path.length+1);
    path.forEach(({bar,from,to},k)=>{
      const a=walkthrough[k].parts,b=walkthrough[k+1].parts;
      assert.equal(state[bar],from);
      const moved=b.filter((p,i)=>p.center.some((v,x)=>Math.abs(v-a[i].center[x])>1e-9)).map(p=>p.name);
      assert.equal(moved.filter(name=>name!=="Gem").length,1);
      for (let f=1;f<=2*Math.abs(to-from);f++) {
        const t=f/(2*Math.abs(to-from));
        assert.ok(!collides(b.map((p,i)=>({...p,center:p.center.map((v,x)=>a[i].center[x]+(v-a[i].center[x])*t)}))));
      }
      state[bar]=to;
      assert.ok(legal(d,state) && walkthrough[k+1].caption);
    });
    assert.ok(finished(d,state) && C.won(d,state) && !C.won(d,d.start));
    // Push each bar one stop past its reach. Some pin must run into some window wall.
    const {pose}=C.kit(d,{pitch:8,low:family==="drawers"?12:7});
    assert.ok(!collides(pose(d.start)));
    let blocked=0;
    state.forEach((_,bar)=>{
      const [lo,hi]=C.reach(d,d.start,bar);
      for (const v of [lo-1,hi+1]) {const s=d.start.slice();s[bar]=v;assert.ok(collides(pose(s)),bar+" at "+v);blocked++;}
    });
    assert.equal(blocked,2*(d.nx+d.ny));
  }
});

test("the gem stays under the cover until its drawer is fully open",()=>{
  for (const size of [0,1,2]) {
    const r=build("drawers",0,3,{},size),frames=r.walkthrough.map(f=>solids(f.parts));
    const {pitch}=r.recipe.params,span=parts=>{
      const gem=G.bounds(parts.find(p=>p.name==="Gem").v),cover=G.bounds(parts.find(p=>p.name==="Cover").v);
      return gem.hi[1]-cover.lo[1];
    };
    assert.ok(span(frames.at(-1))<0);
    assert.ok(span(frames.at(-1))+pitch>1,"one stop short still traps it");
  }
});

test("impossible requests fail clearly",()=>{
  const open=C.range(4).map(()=>Array(9).fill(1)),shut=open.map(r=>r.slice());
  const d={nx:2,ny:2,m:3,home:[1,1,1,1],start:[0,1,1,1],rule:open};
  assert.equal(C.solve(d).length,1);
  shut[0][4]=0; // The finish itself is walled off.
  assert.equal(C.solve({...d,rule:shut}),undefined);
  const buried=open.map(r=>r.slice()); buried[0][1]=0; // A pin starts inside a wall.
  assert.equal(C.solve({...d,rule:buried}),undefined);
  assert.throws(()=>build("flush",1,42,{pushes:3}),/at least 5/);
  assert.throws(()=>C.generate({kind:"drawers",nx:2,ny:2,m:3,target:60},PuzzleLab.random(1),1,200),/No design/);
  assert.equal(build("drawers",0,42,{pushes:18}).path.length,18);
});

test("the demo page carries the current scripts",t=>{
  const page=path.join(__dirname,"demo.html");
  if (!fs.existsSync(page)) return t.skip("demo.html not installed here");
  const html=fs.readFileSync(page,"utf8");
  for (const name of ["crossed.js","flush.js","drawers.js"]) assert.ok(html.includes(fs.readFileSync(find(name),"utf8").trim()),name+" is stale. Run build_demo.js.");
  assert.ok(html.includes("data:image/png;base64,") && !/(src|href)="(?!data:)/.test(html));
});
