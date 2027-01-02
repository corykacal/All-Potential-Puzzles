// The Loom page, tested on a patched copy of docs/ that exists in memory only.
//   node lab/loom/site/test_loom_site.js              rules, pictures, playing by hand, installer
//   node lab/loom/site/test_loom_site.js --serve 8123 show the patched website on this port, writing nothing
"use strict";
const assert=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path"), vm=require("node:vm");
const root=path.join(__dirname,"../../.."), I=require("./install.js");
const disk=folder=>f=>fs.readFileSync(path.join(root,folder,f),"utf8");

const shared=I.patch(I.edits,disk("docs")), own=new Map(I.files());
const site=f=>own.get(f) ?? shared.texts.get(f) ?? fs.readFileSync(path.join(root,"docs",f));
if (process.argv[2]==="--serve") {
  const kinds={html:"text/html",js:"text/javascript",css:"text/css",png:"image/png",svg:"image/svg+xml",json:"application/json"};
  require("node:http").createServer((q,a)=>{
    const f=decodeURIComponent(new URL(q.url,"http://x").pathname).slice(1)||"index.html";
    try { if (f.includes("..")) throw 0; const data=new Map(I.files()).get(f) ?? site(f); a.writeHead(200,{"content-type":kinds[f.split(".").at(-1)]??"application/octet-stream","cache-control":"no-store"}); a.end(data); }
    catch { a.writeHead(404); a.end(); }
  }).listen(+process.argv[3]||8123,"127.0.0.1",()=>console.log("http://127.0.0.1:"+(+process.argv[3]||8123)+"/#loom"));
  return;
}

// ---- Installer -----------------------------------------------------------------------
{
  const twice=(list,read)=>{
    const a=I.patch(list,read), b=I.patch(list,f=>a.texts.get(f) ?? read(f));
    assert.deepEqual(b.done,[]); assert.equal(b.texts.size,0); return a;
  };
  twice(I.edits,disk("docs")); twice(I.tests,disk("."));
  // Every line that was there is still there, in the same order.
  for (const [f,text] of shared.texts) {
    const now=text.split("\n"); let k=0;
    for (const row of disk("docs")(f).split("\n")) { while (k<now.length && now[k]!==row) k++; assert.ok(k++<now.length,f+" lost a line"); }
  }
  // A shared file that has changed too much stops the installer.
  const fresh=I.edits.find(e=>!disk("docs")(e[0]).includes(e[1]));
  if (fresh) assert.throws(()=>I.patch(I.edits,f=>f===fresh[0]?disk("docs")(f).split("\n").filter(r=>!fresh[3].test(r.replace(/\r$/,""))).join("\n"):disk("docs")(f)),/expected one line.*No shared file was changed/);
  // Before or after Drawers.
  const other=path.join(root,"lab/flush-drawers/site/install.js");
  if (fs.existsSync(other)) {
    const D=require(other).edits.filter(e=>e[2]!=="instead"), mine=I.patch([...I.edits,...D],disk("docs")), theirs=I.patch([...D,...I.edits],disk("docs"));
    for (const p of [mine,theirs]) {
      const html=p.texts.get("index.html") ?? disk("docs")("index.html");
      assert.ok(html.indexOf('src="crossed-rules.js"')<html.indexOf('src="loom-rules.js"') && html.indexOf('src="loom-page.js"')<html.indexOf('src="play-steps.js"'));
    }
  }
  console.log("Installer: a second run changes nothing, and a changed shared file stops it.");
}

// ---- A stand-in for the page ----------------------------------------------------------
class El {
  constructor(tag="div") {
    Object.assign(this,{tag,attrs:{},names:new Set(),handlers:{},children:[],dataset:{},style:{},hidden:false,disabled:false,textContent:"",value:"",drawn:""});
    this.classList={add:(...c)=>c.forEach(x=>this.names.add(x)),remove:(...c)=>c.forEach(x=>this.names.delete(x)),
      toggle:(c,on=!this.names.has(c))=>on?this.names.add(c):this.names.delete(c),contains:c=>this.names.has(c)};
  }
  get innerHTML() { return this.drawn; }
  set innerHTML(s) { assert.doesNotMatch(s,/undefined|NaN/,"A shape without a place"); this.drawn=s; }
  after() {}
  setAttribute(k,v) { this.attrs[k]=String(v); if (k==="class") this.names=new Set(String(v).split(" ")); if (k.startsWith("data-")) this.dataset[k.slice(5)]=String(v); }
  getAttribute(k) { return this.attrs[k]??null; }
  addEventListener(k,f) { (this.handlers[k]||=[]).push(f); }
  fire(k,e={}) { for (const f of this.handlers[k]||[]) f({preventDefault(){},button:0,pointerId:1,target:this,...e}); }
  querySelector(q) { return (this.kids||={})[q]??=new El(); }
  append(...n) { this.children.push(...n); }
  replaceChildren(...n) { this.children=n; }
  closest(q) { return q===".piece" && this.names.has("piece")?this:null; }
  focus() { page.focus=this; }
  click() { this.onclick?.({target:this}); }
  setPointerCapture() {}
  getBoundingClientRect() { return {width:800,height:600,left:0,top:0}; }
  // One pixel is one millimetre here, so that a drag can be given in millimetres.
  getScreenCTM() { return {inverse:()=>({a:1,d:1,e:0,f:0})}; }
  getContext() { const draws=this.draws=[]; return new Proxy({},{get:(t,k)=>k in t?t[k]:k==="measureText"?s=>({width:s.length*9}):(...a)=>{draws.push([k,...a]);},set:(t,k,v)=>{t[k]=v;return true;}}); }
}
const page={}, pending=new Map();
const $=id=>page[id]??=new El();
let ticket=0, now=1000, calm=true;
const timers=new Map();
Object.assign(globalThis,{window:globalThis,addEventListener(){},history:{replaceState:(a,b,u)=>{page.url=u;}},Path2D:class { constructor(d) {this.d=d;} addPath() {} },
  document:{getElementById:$,createElement:t=>new El(t),createElementNS:(n,t)=>new El(t),addEventListener(){},querySelector:q=>page[q]??=new El(),querySelectorAll:()=>[],body:new El(),documentElement:new El()},
  matchMedia:()=>({get matches() {return calm;},addEventListener(){}}),
  requestAnimationFrame:f=>{pending.set(++ticket,f);return ticket;},cancelAnimationFrame:i=>pending.delete(i),
  setTimeout:f=>{timers.set(++ticket,f);return ticket;},clearTimeout:i=>timers.delete(i)});
Object.defineProperty(globalThis,"performance",{value:{now:()=>now},configurable:true});
const tick=ms=>{now+=ms;const list=[...pending.values()];pending.clear();for (const f of list) f(now);};
const wait=()=>{const list=[...timers.values()];timers.clear();for (const f of list) f();};

const html=String(site("index.html")), scripts=[...html.matchAll(/<script[^>]+src="([\w-]+\.js)"/g)].map(m=>m[1]);
for (const f of scripts) if (f!=="workshop.js") {
  if (!own.has(f) && !fs.existsSync(path.join(root,"docs",f))) { console.log("NOTE: index.html asks for "+f+", which is not in docs/."); continue; }
  vm.runInThisContext(String(site(f)),{filename:f});
}
const R=LoomRules, A=LoomArt, {Game}=LoomPage, engine=PuzzleLab.engines.loom, P=A.P;
assert.equal(engine.title,"Loom"); assert.ok(engine.subtitle.length<24);

// ---- The rules, written again from the walls alone ------------------------------------
// A fish at stop c has column c-1-rod of its map under a rod, and its leg stands in lane `row`.
// Map line 2*row holds the openings along the lane, line 2*row+1 those between two lanes.
const cell=(map,line,place)=>map[line][place]===(line%2?"|":"-");
function free(card,at,i,e) {
  const last=LoomRules.weave(card).stops[0]-1, {map,rods,lock}=card, width=(map[0].length-1)/2;
  const to=at[i]+(e?1:-1);
  if (!i) {
    if (to<lock || to>last) return false;
    return rods.every((rod,k)=>{
      const edge=(e?at[0]:to)-rod;                       // the edge between two columns that passes the leg
      return edge<0 || edge>width || cell(map,2*at[k+1],2*edge);
    });
  }
  if (to<0 || to>=(map.length+1)/2) return false;
  const place=at[0]-1-rods[i-1];
  return place<0 || place>=width || cell(map,2*Math.max(0,Math.min(at[i],to))+1,2*place+1);
}
const cards=[...Array(4).keys()].flatMap(level=>{
  const first=engine.nextSeed({},-1,false,level), list=[];
  for (let s=first;!list.includes(s);s=engine.nextSeed({},s,false,level)) list.push(s);
  return list.map(seed=>({level,seed}));
});
/** Walk at random. Compare the page with the walls and with rules.js, and count both kinds of answers. */
function walk(card,steps,seed,rule=free) {
  const game=new Game(card), roll=PuzzleLab.random(seed), p=R.weave(card), G=R.graph(p), index=new Map(G.at.map((a,k)=>[a.join(),k]));
  const tally={moved:0,blocked:0};
  for (let n=0;n<steps;n++) {
    const s=index.get(game.at.join()), i=roll(game.at.length), e=roll(2);
    const open=!game.stop(i,game.at[i],e), to=game.at[i]+(e?1:-1), goal=game.at.slice(); goal[i]=to;
    assert.equal(open,rule(card,game.at,i,e),"fish "+card.seed+", part "+i+" from "+game.at+(e?" on":" back"));
    assert.equal(open,G.next[s].some(([t])=>G.at[t].join()===goal.join()),"rules.js, fish "+card.seed+", part "+i+" from "+game.at);
    if (!open) { tally.blocked++; continue; }
    tally.moved++; game.settle(i,to);
    if (game.won) { assert.ok(p.won(game.at)); game.reset(); }
  }
  return tally;
}
const shown=({level,seed})=>PuzzleLab.generate("loom",level,1,seed);
for (const at of [cards[0],cards.at(-1)]) {
  const {card}=shown(at), t=walk(card,200,7);
  assert.ok(t.moved>30 && t.blocked>30,JSON.stringify(t));
  console.log("Fish "+card.seed+": 200 random pushes agree with the walls and with rules.js, "+t.moved+" go and "+t.blocked+" are stopped.");
  // Leave out the first wall that the pulled fish meets. The comparison must notice.
  const {edge,row}=new Game(card).reach(0).over.wall, map=card.map.slice();
  assert.equal(map[2*row][2*edge]," "); map[2*row]=map[2*row].slice(0,2*edge)+"-"+map[2*row].slice(2*edge+1);
  assert.throws(()=>walk(card,200,7,(c,at,i,e)=>free({...c,map},at,i,e)),/fish \d+, part 0/);
}
console.log("A fish with one wall left out is noticed.");

// ---- Every fish: its solution frees it, and it can't back out ---------------------------
let before=0;
for (const at of cards) {
  const r=shown(at), {card}=r, game=new Game(card);
  assert.equal(r.recipe.seed,at.seed); assert.equal(r.layout.fish,at.seed);
  for (const [i,from,to] of r.path) {
    assert.equal(game.at[i],from); const {low,high}=game.reach(i); assert.ok(to>=low && to<=high); game.settle(i,to);
  }
  assert.ok(game.won); assert.equal(game.list.length,r.path.length); assert.deepEqual(r.walkthrough.at(-1).at,game.at);
  assert.ok(r.path.length>=before,"Fish must come easiest first"); before=r.path.length;
  const G=R.graph(R.weave(card)); let nearest=99;
  for (const a of G.at) {
    nearest=Math.min(nearest,a[0]);
    if (a[0]===card.lock) { game.at=a.slice(); assert.ok(game.stop(0,card.lock,0)?.latch); }
  }
  assert.equal(nearest,card.lock);
  assert.ok(G.left.every((n,s)=>n>=0 && n<1e6),"Some position of fish "+at.seed+" can't be solved");
  assert.ok(new Game(card).reach(0).high<game.last,"The fish must not come out on the first pull");
}
console.log(cards.length+" fish, easiest first: each solution frees its fish, no position is lost, and none backs out past the latches.");

// ---- The picture shows the same walls as the rules ---------------------------------------
{
  const {card}=shown(cards[1]), game=new Game(card), G=R.graph(game.p); let clear=99, off=0, touches=0;
  for (const at of G.at) {
    game.at=at.slice();
    card.rods.forEach((rod,k)=>{ clear=Math.min(clear,A.gap(card,rod*P-A.along(at[0]),A.Y(at[k+1]))); });
    for (let i=0;i<at.length;i++) for (const e of [0,1]) {
      const h=game.stop(i,at[i],e);
      if (!h?.float || (i && game.beside(i))) continue;
      const d=(e?1:-1)*A.slack, k=h.float-1;
      off=Math.max(off,Math.abs(A.gap(card,card.rods[k]*P-A.along(at[0])-(i?0:d),A.Y(at[k+1])+(i?d:0))-A.pin)); touches++;
    }
  }
  assert.ok(clear>A.pin+.5,"A leg touches a wall at rest: "+clear); assert.ok(off<.1,"A stopped leg is "+off+" mm off its wall"); assert.ok(touches>100);
  console.log("In the picture a leg is always clear at rest, and after "+A.slack.toFixed(1)+" mm it meets a wall in all "+touches+" stopped pushes.");
}

// ---- Playing by hand ------------------------------------------------------------------
{
  const r=shown(cards[0]), player={start(x) {this.result=x;},steps:r.walkthrough.map(s=>({at:s.at,caption:s.caption})),last:r.walkthrough.length-1,cursor:0}, {view}=LoomPlay;
  view.open(r,"start",player);
  assert.ok(decodeURIComponent(page.url).includes('"seed":'+r.layout.fish),"The fish is in the address");
  assert.ok(!/lane|leg|wall|lit/.test($("instruction").textContent),"Nothing is explained before the first touch");
  const stage=view.svg;
  assert.equal(stage.children.filter(g=>/stroke="#d99a55"/.test(g.innerHTML)).length,1,"The rods are missing");
  const hold=(i,mm)=>{ const g=view.pieces[i]; stage.fire("pointerdown",{target:g,clientX:0,clientY:0}); stage.fire("pointermove",i?{clientX:0,clientY:-mm}:{clientX:mm,clientY:0}); };
  const let_go=()=>{ stage.fire("pointerup"); };
  // Pull the fish far too hard: it stops at a wall, and that wall and that leg light up.
  const far=view.game.reach(0), lock=r.card.lock;
  hold(0,300);
  const pressed=view.game.stop(0,far.high,1);
  assert.ok(Math.abs(view.pose[0]-far.high)<A.slack/P+1e-9); assert.ok(view.lit.innerHTML && view.litLeg.innerHTML);
  assert.match($("instruction").textContent,new RegExp("leg of the "+view.game.names[pressed.float]+" stops the fish"));
  assert.equal(Boolean(view.ghost.innerHTML),far.high!==lock);
  let_go(); assert.equal(view.game.at[0],far.high); assert.equal(view.ghost.innerHTML,"");
  wait(); assert.equal(view.lit.innerHTML,"");
  // Push it back out of the frame: the latches stop it.
  hold(0,-300); assert.equal(view.last.latch,true); assert.match($("instruction").textContent,/latches/); let_go(); assert.equal(view.game.at[0],lock); wait();
  // A float stops too, and an outline shows its new place. Nothing says beforehand which one can move.
  let moved=0, stopped=0;
  for (let i=1;i<view.pieces.length;i++) for (const way of [1,-1]) {
    const old=view.game.at[i], {low,high}=view.game.reach(i), end=way>0?high:low;
    hold(i,way*200);
    if (view.game.beside(i)) { assert.match($("instruction").textContent,/is clear of the fish/); let_go(); assert.equal(view.game.at[i],old); continue; }
    assert.ok(view.last && view.lit.innerHTML && view.litLeg.innerHTML); stopped++;
    assert.equal(Boolean(view.ghost.innerHTML),end!==old);
    let_go(); assert.equal(view.game.at[i],end); moved+=end!==old; wait();
  }
  assert.ok(stopped>1);
  view.restart(); assert.deepEqual(view.game.at,view.game.p.start); assert.equal($("turnCount").textContent,"0 pushes");
  // Follow the hints to the end, half with the mouse and half with the keys.
  let n=0;
  while (!view.game.won) {
    const [i,from,to]=view.game.hint();
    view.hint(); assert.ok(view.pieces[i].names.has("suggested"));
    if (n++%2) { hold(i,(to-from)*P); let_go(); }
    else for (let k=from;k!==to;k+=Math.sign(to-from)) stage.fire("keydown",{target:view.pieces[i],key:i?(to>from?"ArrowUp":"ArrowDown"):to>from?"ArrowRight":"ArrowLeft"});
    assert.equal(view.game.at[i],to); assert.ok(n<99);
  }
  assert.equal(n,r.path.length); assert.match($("instruction").textContent,/free.*9 pushes.*fewer/); assert.equal(page.focus,view.next);
  const done=view.game.at.slice(); hold(0,-50); let_go(); assert.deepEqual(view.game.at,done,"A free fish stays free");
  view.undo(); assert.ok(!view.game.won); assert.equal(view.game.list.length,n-1);
  // With motion allowed it arrives at the same place.
  calm=false; view.restart(); hold(0,300); let_go(); for (let k=0;k<20;k++) tick(50); assert.ok(Math.abs(view.pose[0]-far.high)<1e-9); calm=true;
  // Next fish: the next number, and after the last of a level the next level.
  const levels={}; $("level").querySelector=q=>levels[q]??=new El(); let asked=0; $("seed").oninput=()=>asked++;
  view.nextFish(); assert.equal($("seed").value,cards[1].seed); assert.equal(asked,1);
  const last=shown(cards[1]); view.open(last,"start",player); let clicked=0; levels['[data-val="1"]']=Object.assign(new El(),{onclick:()=>clicked++});
  view.nextFish(); assert.equal($("seed").value,cards[2].seed); assert.equal(clicked,1);
  // The solution view goes through the stored steps.
  view.open(r,"solve",player);
  for (player.cursor=0;player.cursor<=player.last;player.cursor++) view.follow(player);
  assert.match($("progress").textContent,/Step 9 \/ 9/);
  view.close(); assert.ok(!page[".stage"].names.has("loom"));
  console.log("Dragging: the fish and the floats stop at walls, and the touching wall and leg light up. Hints, keys, Undo, Restart and Next fish work.");
}

// ---- How to play -----------------------------------------------------------------------
for (const at of cards) {
  const r=shown(at), {path:secret,walkthrough}=r;
  const pictures=LoomPlay.lessons(r);
  assert.equal(pictures.length,4); for (const p of pictures) assert.ok(p.shapes.length>20 && p.box.every(Number.isFinite));
  for (const key of ["solution","path","walkthrough"]) Object.defineProperty(r,key,{get() {throw Error("The steps read "+key);}});
  const steps=playSteps(r);
  assert.equal(steps.length,4);
  for (const s of steps) { assert.ok(s.length<=135,s); assert.doesNotMatch(s,/\d/); }
  assert.match(steps.at(-1),/win/i); assert.ok(secret.length && walkthrough.length);
}
$("rules").children=[1,2,3,4].map(()=>new El("li"));
{ const box=new El(); PuzzleDiagrams(shown(cards[0]),box); assert.equal(box.children.length,2); assert.ok($("rules").children.every(li=>li.children.length===1 && li.children[0].draws.length>20)); }
console.log("How to play: four short steps, each with a picture of this fish.");

// ---- Another list of fish ---------------------------------------------------------------
{
  const few=[0,3,7].map(k=>{ const {seed,map}=shown(cards[k]).card; return {seed,map}; });
  LoomFish.samples=few; vm.runInThisContext(String(site("loom-page.js")));
  for (let level=0;level<4;level++) assert.ok(few.some(f=>f.seed===shown({level,seed:42}).layout.fish));
  let at=shown({level:0,seed:few[0].seed}).layout; const met=[];
  for (let k=0;k<3;k++) { met.push(at.fish); const n=LoomPage.after(at); at=shown(n).layout; assert.equal(at.fish,n.seed); }
  assert.deepEqual(met,few.map(f=>f.seed));
  console.log("A list of other fish without levels works too.");
}
