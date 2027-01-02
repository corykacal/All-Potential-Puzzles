// Checks the Landslide page in Node, on a temporary copy of docs/:
//   node lab/landslide/site/test_landslide_site.js
"use strict";
const assert=require("node:assert/strict"), fs=require("node:fs"), os=require("node:os"), path=require("node:path");
const {install}=require("./install.js");
const repo=path.join(__dirname,"../../.."), work=fs.mkdtempSync(path.join(os.tmpdir(),"landslide-"));
process.on("exit",()=>fs.rmSync(work,{recursive:true,force:true}));

// ---- installer: a changed file stops it before it writes, a second run changes nothing ----
const docs=path.join(work,"docs");
fs.cpSync(path.join(repo,"docs"),docs,{recursive:true,filter:f=>!/\.(png|woff2)$/.test(f)});
const shot=()=>fs.readdirSync(docs).filter(f=>/\.(js|css|html)$/.test(f)).sort().map(f=>f+fs.readFileSync(path.join(docs,f),"utf8")).join("\n");
{
  const file=path.join(docs,"motion.js"), good=fs.readFileSync(file,"utf8");
  fs.writeFileSync(file,good.replace('if (recipe.family==="dials")','if (recipe.family === "dials")'));
  const before=shot();
  assert.throws(()=>install(docs),/motion\.js: expected one line/);
  assert.equal(shot(),before);
  fs.writeFileSync(file,good);
}
assert.ok(install(docs).length>5);
const once=shot();
assert.deepEqual(install(docs),[]);
assert.equal(shot(),once);
console.log("The installer works, a second run changes nothing, a changed file stops it.");

// ---- a stand-in for the page ----
class El {
  constructor(tag="div") {
    Object.assign(this,{localName:tag,attrs:{},names:new Set(),kids:{},handlers:{},children:[],dataset:{},style:{},hidden:false,disabled:false,textContent:"",innerHTML:""});
    this.classList={add:c=>this.names.add(c),remove:c=>this.names.delete(c),toggle:(c,on)=>on?this.names.add(c):this.names.delete(c),contains:c=>this.names.has(c)};
  }
  setAttribute(k,v) { this.attrs[k]=String(v); }
  getAttribute(k) { return this.attrs[k]??null; }
  addEventListener(k,f) { this.handlers[k]=f; }
  querySelector(q) { return this.kids[q]??=new El(); }
  querySelectorAll() { return this.list||[]; }
  setPointerCapture() {}
  append(...n) { this.children.push(...n); }
  replaceChildren(...n) { this.children=n; }
  getContext() { return {measureText:s=>({width:s.length*52})}; }
}
const page={}, $=id=>page[id]??=new El(), pending=new Map();
let ticket=0, now=1000;
globalThis.window=globalThis;
globalThis.document={getElementById:$,createElement:t=>new El(t),addEventListener(){}};
globalThis.matchMedia=()=>({matches:false});
globalThis.location={hash:"#landslide"};
globalThis.history={replaceState(a,b,hash) { location.hash=hash; }};
Object.defineProperty(globalThis,"performance",{value:{now:()=>now},configurable:true});
globalThis.requestAnimationFrame=f=>{ pending.set(++ticket,f); return ticket; };
globalThis.cancelAnimationFrame=i=>pending.delete(i);
const run=(limit=30000)=>{ const end=now+limit; while (pending.size && now<end) { now+=16; const l=[...pending.values()]; pending.clear(); l.forEach(f=>f(now)); } assert.ok(!pending.size,"Nothing may move for ever"); };

const html=fs.readFileSync(path.join(docs,"index.html"),"utf8");
for (const [,f] of html.matchAll(/<script[^>]+src="([\w-]+\.js)"/g))
  if (!["workshop.js","play-pictures.js","diagram-style.js"].includes(f)) require(path.join(docs,f));
for (const id of ["landslidePanel","landslidePad","landslideCount","landslideReset","landslideHint","landslideNext","landslidePhone"])
  assert.equal(html.split('id="'+id+'"').length,2,"Missing or repeated "+id);
const P=LandslidePage, engine=PuzzleLab.engines.landslide;
assert.ok(engine.title.length<11 && engine.subtitle.length<24);
const board=(level,seed)=>PuzzleLab.generate("landslide",level,1,seed,{});

// ---- the page's moves against the rule written again: one cell at a time until nothing can move ----
function tipped(rows,side) {
  const g=rows.map(r=>[...r.replace(">","")]), slot=rows.findIndex(r=>r.includes(">")), [u,v]=[[-1,0],[1,0],[0,-1],[0,1]][side];
  const names=[...new Set(g.flat())].filter(c=>c!=="."); let out=!names.includes("o");
  for (let again=true;again;) {
    again=false;
    for (const n of names) {
      const cells=g.flatMap((r,y)=>r.flatMap((c,x)=>c===n?[[x,y]]:[]));
      if (!cells.length) continue;
      const flat=cells.length>1 && cells[0][1]===cells[1][1], tall=cells.length>1 && !flat;
      if ((flat && v) || (tall && u)) continue;
      if (n==="o" && side===1 && cells[0][1]===slot && cells[0][0]===g[0].length-1) { g[cells[0][1]][cells[0][0]]="."; out=again=true; continue; }
      if (!cells.every(([x,y])=>[".",n].includes(g[y+v]?.[x+u]))) continue;
      for (const [x,y] of cells) g[y][x]=".";
      for (const [x,y] of cells) g[y+v][x+u]=n;
      again=true;
    }
  }
  return {rows:g.map((r,y)=>r.join("")+(y===slot?">":"")),out};
}
const shape=rows=>{ const m=new Map(); return rows.join("/").replace(/[A-Z]/g,c=>{ if (!m.has(c)) m.set(c,String.fromCharCode(65+m.size)); return m.get(c); }); };
function compare(r,tip,n) {
  const b=P.plan(r); let s=b.start, rows=Landslide.show(b,s), seed=7, seen=0;
  for (let i=0;i<n;i++) {
    seed=(seed*1103515245+12345)%2147483648;
    const side=(seed>>>16)%4, to=tip(b,s,side), mine=tipped(rows,side);
    assert.equal(P.out(b,to),mine.out); seen++;
    if (mine.out) { s=b.start; rows=Landslide.show(b,s); continue; }
    assert.equal(shape(Landslide.show(b,to)),shape(mine.rows),"Tip "+i);
    s=to; rows=Landslide.show(b,s);
  }
  return seen;
}
for (const [level,seed] of [[0,3],[2,1]]) assert.equal(compare(board(level,seed),P.tip,200),200);
// The deliberate failure: pieces that stop after one cell.
assert.throws(()=>compare(board(0,3),(b,s,t)=>Landslide.tilt(b,s,t,1),200),/Tip|Expected/);
console.log("200 random tips on each of two boards agree with the rule written again. A broken rule is caught.");

// ---- every board: shortest way, solution, reset from every way to win ----
let wins=0;
for (const [level,list] of P.LEVELS.entries()) for (let i=0;i<list.length;i++) {
  const r=board(level,i+1), b=P.plan(r), [,reset,par]=list[i];
  assert.equal(P.route(r,b.start).length,par); assert.equal(r.path.length,par);
  let s=b.start;
  for (const c of r.walkthrough.slice(1)) { s=P.tip(b,s,"LRBF".indexOf(c.move)); assert.ok(P.same(s,c.state)); }
  assert.ok(P.out(b,s)); assert.equal(r.layout.reset,reset);
  const seen=new Set([b.start.join()]), queue=[b.start];
  for (const s of queue) for (let t=0;t<4 && !P.out(b,s);t++) { const to=P.tip(b,s,t), k=to.join(); if (!seen.has(k)) { seen.add(k); queue.push(to); } }
  for (const s of queue) if (P.out(b,s)) { wins++; assert.ok(P.same(P.wayBack(r,s).at(-1).to,b.start),"Reset on board "+(i+1)+" of level "+level); }
  const steps=engine.page.steps(r);
  assert.equal(steps.length,4); for (const s of steps) assert.ok(s.length<=135,s);
  for (let k=1;k<r.walkthrough.length;k+=5) for (const t of [.2,.5,.8]) for (const p of engine.pose(r,k,t)) assert.ok(p.v.every(v=>v.every(Number.isFinite) && v[2]>-1e-6),"Nothing may sink into the table");
}
console.log("40 boards: the shortest way is right, the solution frees the coin, the reset works from all "+wins+" ways to win.");

// ---- play by keys, buttons and drag ----
const stage=new El(), canvas=new El("canvas"); canvas.parentElement=stage;
let drawn=0;
const viewer={canvas,yaw:0,pitch:1,keys:true,set(list) { drawn++; for (const m of list) assert.ok(m.v.every(v=>v.every(Number.isFinite))); }};
$("landslidePad").list=["B","L","R","F"].map(s=>Object.assign(new El("button"),{dataset:{side:s}}));
const play=new LandslidePlay({viewer},viewer);
play.render(board(1,42),"start");
const first=JSON.parse(decodeURIComponent(location.hash.slice(1)));
assert.deepEqual([first.level,first.seed],[0,1],"The bare address opens on the first board");
const r=board(0,1), b=P.plan(r), key=k=>canvas.handlers.keydown({key:k,preventDefault(){}});
assert.ok(play.render(r,"start") && !viewer.keys); run();
const arrow={L:"ArrowLeft",R:"ArrowRight",B:"ArrowUp",F:"ArrowDown"};
const still=[0,1,2,3].find(t=>P.same(P.tip(b,b.start,t),b.start));
if (still!==undefined) { key(arrow["LRBF"[still]]); run(); assert.equal(play.count,0,"A tip that moves nothing is not counted"); }
for (const c of r.path) { key(arrow[c]); run(); }
assert.equal($("instruction").textContent,"Out! "+r.path.length+" tips.");
$("landslideReset").onclick(); run();
assert.ok(P.same(play.state,b.start)); assert.equal(play.count,0);
const go=[0,1,2,3].find(t=>!P.same(P.tip(b,b.start,t),b.start)), way=[[-1,0],[1,0],[0,-1],[0,1]][go];
const at=(type,n)=>stage.handlers[type]({target:canvas,button:0,pointerId:1,clientX:way[0]*n,clientY:way[1]*n,stopPropagation(){}});
at("pointerdown",0); at("pointermove",30); assert.ok(play.ghosts.length,"A small drag shows where things will land");
at("pointerup",30); run(); assert.equal(play.count,0,"Letting go early tips nothing");
at("pointerdown",0); at("pointermove",95); run(3000); at("pointerup",95); run();
assert.ok(P.same(play.state,P.tip(b,b.start,go))); assert.equal(play.count,1);
$("landslideHint").onclick(); assert.ok($("landslidePad").list.some(x=>x.names.has("suggested")));
$("landslideNext").onclick(); assert.equal(JSON.parse(decodeURIComponent(location.hash.slice(1))).seed,2);
assert.equal(play.render(r,"win"),false); assert.ok($("landslidePanel").hidden);
console.log("Played by keys, drag and buttons in a stand-in page, "+drawn+" pictures drawn.");

// ---- pictures and sheet ----
(async()=>{
  const box=new El(); PuzzleDiagrams(r,box);
  assert.equal(box.children.length,4);
  const node=(tag,a)=>{ const m=Object.fromEntries([...a.matchAll(/([\w-]+)="([^"]*)"/g)].map(x=>x.slice(1))); return {localName:tag,getAttribute:k=>m[k]??null}; };
  const holder={querySelectorAll:q=>q!=="svg"?[]:box.children.filter(f=>f.innerHTML).map(f=>{
    const [,head,body]=f.innerHTML.match(/^<svg(.*?)>(.*)<\/svg>$/);
    return Object.assign(node("svg",head),{children:[...body.matchAll(/<(\w+)([^>]*?)\/>/g)].map(m=>node(m[1],m[2]))});
  })};
  assert.equal(holder.querySelectorAll("svg").length,2);
  const pdf=Buffer.from(await challengePDF(r,{diagrams:holder})).toString("latin1");
  assert.doesNotMatch(pdf,/NaN|undefined|Infinity/);
  console.log("Four pictures and the PDF sheet are drawn.");
})().catch(e=>{ console.error(e); process.exitCode=1; });
