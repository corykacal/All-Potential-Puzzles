// Independent checks for Stopper. Run: node lab/engine/stopper/test.js
// The second solver below is written from the rules in the README alone. It
// keeps every block as one large number with a bit per cell, so a slide is a
// shift, and it lists every finished box before it asks which can be built.
"use strict";
const assert=require("node:assert/strict"),path=require("node:path"),{load,rigOf}=require("../load.js");
const here=__dirname,t0=Date.now(),W=9n,step={x:1n,y:W,z:W*W};
const bit=(x,y,z)=>1n<<(BigInt(x+3)+W*BigInt(y+3)+W*W*BigInt(z));
const say=(...a)=>console.log(((Date.now()-t0)/1000).toFixed(1)+" s",...a);

// Everything that is not free: table, walls, lid without its hole, and a far fence.
function plastic(hole) {
  let m=0n;
  for (let z=0;z<9;z++) for (let y=-3;y<6;y++) for (let x=-3;x<6;x++) {
    const inside=x>=0&&x<3&&y>=0&&y<3, fence=x===-3||x===5||y===-3||y===5;
    if (fence || z<3&&!inside || z===3&&!hole.some(h=>h[0]===x&&h[1]===y)) m|=bit(x,y,z);
  }
  return m;
}
const floor=(1n<<(W*W))-1n, below=(1n<<(4n*W*W))-1n;      // Bottom layer, and all of the box
// Fewest single slides that take every block out, or -1.
function unbuild(blocks,solid) {
  let now=[blocks],seen=new Set([blocks.join()]),n=0;
  while (now.length) {
    const next=[];
    for (const s of now) {
      if (s.every(b=>!b)) return n;
      for (let i=0;i<s.length;i++) if (s[i]) {
        let rest=solid; s.forEach((b,j)=>{ if (j!==i) rest|=b; });
        for (const d of [step.x,step.y,step.z]) for (const up of [true,false]) {
          let b=s[i];
          while (true) {
            if (!up && d===step.z && b&floor) break;
            b=up?b<<d:b>>d;
            if (b&rest) break;
            const gone=!(b&below), t=s.slice(); t[i]=gone?0n:b; const k=t.join();
            if (!seen.has(k)) { seen.add(k); next.push(t); }
            if (gone) break;
          }
        }
      }
    }
    now=next; n++;
  }
  return -1;
}
// All 24 ways to hold a block, by turning it about two axes again and again.
function held(cells) {
  const tidy=c=>{ const lo=[0,1,2].map(i=>Math.min(...c.map(p=>p[i]))); return c.map(p=>p.map((x,i)=>x-lo[i])).sort((a,b)=>a[2]-b[2]||a[1]-b[1]||a[0]-b[0]); };
  const all=new Map(),todo=[tidy(cells)];
  while (todo.length) {
    const c=todo.pop(),k=c.join("|"); if (all.has(k)) continue; all.set(k,c);
    todo.push(tidy(c.map(([x,y,z])=>[-y,x,z])),tidy(c.map(([x,y,z])=>[x,-z,y])));
  }
  return [...all.values()];
}
// Every finished box: all blocks inside, the hole full, nothing sticking out.
function finished(blocks,hole) {
  const solid=plastic(hole),plug=hole.reduce((m,[x,y])=>m|bit(x,y,3),0n),found=[];
  const spots=blocks.map(b=>held(b).flatMap(c=>{
    const list=[];
    for (let z=0;z<4;z++) for (let y=0;y<3;y++) for (let x=0;x<3;x++) {
      if (c.some(p=>p[2]+z>3||p[1]+y>2||p[0]+x>2)) continue;
      const m=c.reduce((m,p)=>m|bit(p[0]+x,p[1]+y,p[2]+z),0n); if (!(m&solid)) list.push(m);
    }
    return list;
  }));
  const go=(i,used,chosen)=>{
    if (i===blocks.length) { if ((used&plug)===plug) found.push(chosen); return; }
    for (const m of spots[i]) if (!(m&used)) go(i+1,used|m,[...chosen,m]);
  };
  go(0,0n,[]);
  return {found,solid,spots};
}
function cellsOf(text) {
  const blocks=[],hole=[];
  for (let i=0;i<36;i++) if (text[i]!==".") { const k="ABCDE".indexOf(text[i]); (blocks[k]||=[]).push([i%3,(i-i%3)/3%3,Math.floor(i/9)]); if (i>26) hole.push([i%3,(i-i%3)/3%3]); }
  return {blocks,hole};
}

const sizes=[],texts=new Set(),other=[{box:2,blocks:3,minimum:4,ways:8},{box:2,blocks:3,minimum:5},{box:2,minimum:6},{box:2,minimum:8}];
for (const own of [false,true]) for (let level=0;level<4;level++) for (const seed of [42,7,1234]) {
  const {result}=load(here,{seed,level,set:own?other[level]:{}}),rig=rigOf(result),text=result.layout.cells,{blocks,hole}=cellsOf(text);
  // 1. List every finished box and try to build each one.
  const {found,solid}=finished(blocks,hole),can=found.map(f=>unbuild(f,solid)),ways=can.filter(n=>n>=0);
  assert.equal(found.length,result.layout.fits,"finished boxes on paper, level "+level+" seed "+seed);
  assert.equal(ways.length,result.layout.ways,"finished boxes that can be built, level "+level+" seed "+seed);
  assert.equal(Math.min(...ways),result.metric[0],"fewest slides, level "+level+" seed "+seed);
  // 2. Replay the printed solution with this file's own rules.
  let s=rig.start,mine=blocks.map(()=>0n); const home=blocks.map(b=>b.reduce((m,p)=>m|bit(...p),0n));
  const where=(i,o)=>o?blocks[i].reduce((m,p)=>m|bit(p[0]+o[0],p[1]+o[1],p[2]+o[2]),0n):0n;
  for (const id of rig.solution) {
    const move=rig.moves(s).find(m=>m.id===id); assert(move,id+" is offered");
    const i=s.findIndex((o,j)=>JSON.stringify(o)!==JSON.stringify(move.to[j])),b=where(i,move.to[i]);
    let rest=solid; mine.forEach((m,j)=>{ if (j!==i) rest|=m; }); assert(!(b&rest),"step "+id+" runs into plastic");
    if (!s[i]) for (let c=b;c&below;c<<=step.z) assert(!(c&rest),"step "+id+" cannot be lowered from above");
    mine=mine.map((m,j)=>j===i?b:m); s=move.to;
  }
  assert.deepEqual(mine,home); assert(rig.won(s)); assert(!rig.won(rig.start));
  // 3. Must fail: finished boxes that cannot be built, and the same box with its hole closed.
  if (can.includes(-1)) assert.equal(unbuild(found[can.indexOf(-1)],solid),-1);
  assert.equal(unbuild(home,plastic([])),-1,"a closed lid must trap everything");
  sizes.push("level "+level+" seed "+seed+": "+found.length+" on paper, "+ways.length+" buildable, "+result.metric[0]+" slides"); texts.add(text);
}
for (const s of sizes) say(s);
assert(texts.size>=14,"seeds must give different puzzles");

// 4. The whole table, not only the seeds above. Levels 1 to 3 need false finished boxes to fall for.
{
  let boxes=0,real=0,paper=0;
  for (const [text,slides,fits,ways] of StopperRule.table) {
    const {blocks,hole}=cellsOf(text),{found,solid}=finished(blocks,hole),can=found.map(f=>unbuild(f,solid)).filter(n=>n>=0);
    assert.deepEqual([found.length,can.length,Math.min(...can)],[fits,ways,slides],"table entry "+text);
    if (ways===1) assert(fits>1,"no false finished box in "+text);
    boxes++; real+=can.length; paper+=found.length;
  }
  assert.equal(new Set(StopperRule.table.map(r=>r[0])).size,boxes,"every box is listed once");
  say("whole table: "+boxes+" boxes, "+paper+" finished boxes on paper, "+real+" can be built");
}

// 4b. The shared box: one hole and eight blocks for all, one buildable finish each.
{
  const shape=c=>held(c).map(h=>h.map(p=>p.join("")).sort().join(" ")).sort()[0],boxes=new Set(),blockOf={},sets=new Set(),per={};
  for (const [raw,slides,fits,ways] of StopperRule.kit) {
    const used=[...new Set(raw.replaceAll(".",""))].sort(),{blocks,hole}=cellsOf([...raw].map(c=>c==="."?c:"ABCDE"[used.indexOf(c)]).join(""));
    const {found,solid}=finished(blocks,hole),can=found.map(f=>unbuild(f,solid)).filter(n=>n>=0);
    assert.deepEqual([found.length,can.length,Math.min(...can)],[fits,1,slides],"shared box "+raw); assert.equal(ways,1); assert(fits>1);
    used.forEach((c,i)=>{ const k=shape(blocks[i]); assert.equal(blockOf[c]||=k,k,"block "+c+" has one shape"); });
    boxes.add(hole.join(" ")); sets.add(used.join("")); per[slides]=(per[slides]||0)+1;
  }
  assert.equal(boxes.size,1,"one hole"); assert.equal(Object.keys(blockOf).length,8); assert.equal(new Set(Object.values(blockOf)).size,8); assert.equal(sets.size,StopperRule.kit.length);
  // The same colour is the same print at every level, also in the print of the whole set.
  const looks={};
  for (let level=0;level<4;level++) for (const seed of [1,2,3]) for (const print of [1,2]) {
    const {result}=load(here,{seed,level,set:{print}}); if (print===2) assert.equal(result.parts.length,11);
    for (const p of result.parts) { const k=JSON.stringify([p.color,p.v.length,p.size.map(x=>x.toFixed(3))]); assert.equal(looks[p.name]||=k,k,p.name+" is always the same print"); }
  }
  say("shared box: "+sets.size+" puzzles from one hole and eight blocks, by slides "+JSON.stringify(per));
}

// 5. A wrong claim must be caught: with one wall of the room taken away the count changes.
{
  const {result}=load(here,{seed:42,level:2}),{blocks,hole}=cellsOf(result.layout.cells),{found}=finished(blocks,hole);
  const open=plastic([0,1,2,3,4,5,6,7,8].map(i=>[i%3,Math.floor(i/3)]));
  const more=found.filter(f=>unbuild(f,open)>=0).length;
  assert(more>result.layout.ways,"without the lid more of the finished boxes can be built");
  say("lid removed: "+more+" of "+found.length+" can be built, with it "+result.layout.ways+". The lid does the work");
}
// 6. Real sizes: block against block, block against wall, flatness of the top.
{
  const {result}=load(here,{seed:42,level:2}),p=result.recipe.params,s=StopperMesh.sizes(p);
  const cube=p.pitch-p.clearance,box=result.parts.find(q=>q.name==="Box").size;
  assert(Math.abs(s.half*2-3*p.pitch-p.clearance)<1e-9); assert(cube>p.pitch*.9);
  const high=StopperMesh.base+4*p.pitch-p.clearance/2-s.top; assert(high>-.01&&high<.4,"the plug ends "+high+" mm from the top");
  say("box "+box.map(x=>x.toFixed(1)).join(" x ")+" mm, cube "+cube.toFixed(2)+" mm, plug "+high.toFixed(2)+" mm above the rim before it settles");
}
say("all good");
