// The Pockets page. Patches a temporary copy of docs/ and tests that copy.
//   node lab/snake-cube/site/test_pockets_site.js             model, drawings, PDF and a stand-in for the page
//   node lab/snake-cube/site/test_pockets_site.js --browser   the same, then plays boards in Chromium (needs playwright)
"use strict";
const assert=require("node:assert/strict"), fs=require("node:fs"), os=require("node:os"), path=require("node:path");
const repo=path.join(__dirname,"../../.."), work=fs.mkdtempSync(path.join(os.tmpdir(),"pockets-"));
process.on("exit",()=>fs.rmSync(work,{recursive:true,force:true}));
const {install}=require("./pockets/install.js");

// ---- installer: twice, and in either order with the snake installer ----------
function copy(name) {
  const docs=path.join(work,name);
  fs.cpSync(path.join(repo,"docs"),docs,{recursive:true});
  for (const f of fs.readdirSync(docs,{recursive:true})) fs.chmodSync(path.join(docs,f),0o755);
  return docs;
}
const snapshot=dir=>fs.readdirSync(dir,{recursive:true}).sort().filter(f=>fs.statSync(path.join(dir,f)).isFile())
  .map(f=>f+" "+fs.readFileSync(path.join(dir,f)).toString("base64"));
const docs=copy("docs");
assert.ok(install(docs).length>10);
const once=snapshot(docs);
assert.deepEqual(install(docs),[]);
assert.deepEqual(snapshot(docs),once);
console.log("Installed once, and a second run changed nothing.");
// A shared file that has changed too much stops the installer before it writes anything.
{
  const dir=copy("changed"), file=path.join(dir,"motion.js");
  fs.writeFileSync(file,fs.readFileSync(file,"utf8").replace('if (recipe.family==="dials")','if (recipe.family === "dials")'));
  const before=snapshot(dir);
  assert.throws(()=>install(dir),/motion\.js: expected one line/);
  assert.deepEqual(snapshot(dir),before);
}
const snake=path.join(__dirname,"snake/install.js");
const run=(script,dir)=>require("node:child_process").execFileSync(process.execPath,[script,dir],{stdio:"pipe"});
let alone="there is none yet";
if (fs.existsSync(snake)) try {run(snake,copy("snake"));alone="";} catch (e) {alone=String(e.stderr).match(/^\w*Error: .*/m)?.[0]??"it stops";}
if (!alone) {
  const mine=path.join(__dirname,"pockets/install.js");
  for (const [name,order] of [["ps",[mine,snake]],["sp",[snake,mine]]]) {
    const dir=copy(name);
    for (const s of order) run(s,dir);
    const first=snapshot(dir);
    for (const s of order) run(s,dir);
    assert.deepEqual(snapshot(dir),first,"A second run must change nothing, order "+name);
    const script=["test.js",'for (const [,f] of require("node:fs").readFileSync(process.argv[2]+"/index.html","utf8").matchAll(/<script[^>]+src="([\\w-]+\\.js)"/g)) {'+
      'if (f==="viewer.js") break; require(process.argv[2]+"/"+f);}'+
      'console.log(Object.keys(PuzzleLab.engines).filter(k=>PuzzleLab.generate(k).plate.length).join(" "));'];
    fs.writeFileSync(path.join(work,script[0]),script[1]);
    const built=String(run(path.join(work,script[0]),dir)).trim().split(" ");
    assert.ok(built.includes("pockets") && built.length>=15,"Every family must still build: "+built);
  }
  console.log("Works before and after the snake installer.");
} else console.log("SKIPPED, the snake installer does not run on its own: "+alone);

// ---- a stand-in for the page -------------------------------------------------
class El {
  constructor(tag="div") {
    Object.assign(this,{localName:tag,attrs:{},names:new Set(),kids:{},handlers:{},children:[],hidden:false,disabled:false,textContent:"",innerHTML:"",yaw:0});
    this.classList={add:(...c)=>c.forEach(x=>this.names.add(x)),remove:(...c)=>c.forEach(x=>this.names.delete(x)),
      toggle:(c,on)=>on?this.names.add(c):this.names.delete(c),contains:c=>this.names.has(c)};
  }
  setAttribute(k,v) {this.attrs[k]=String(v);}
  getAttribute(k) {return this.attrs[k]??null;}
  addEventListener(k,f) {this.handlers[k]=f;}
  querySelector(q) {return this.kids[q]??=new El();}
  append(...n) {this.children.push(...n);}
  replaceChildren(...n) {this.children=n;}
  getContext() {return {measureText:s=>({width:s.length*52})};}
}
const page={}, $=id=>page[id]??=new El(), pending=new Map();
let ticket=0, now=1000, calm=false;
global.document={getElementById:$,createElement:t=>new El(t),addEventListener(){}};
global.matchMedia=()=>({get matches() {return calm;}});
Object.defineProperty(global,"performance",{value:{now:()=>now},configurable:true});
global.requestAnimationFrame=f=>{pending.set(++ticket,f);return ticket;};
global.cancelAnimationFrame=i=>pending.delete(i);
const tick=ms=>{now+=ms;const list=[...pending.values()];pending.clear();for (const f of list) f(now);};

const html=fs.readFileSync(path.join(docs,"index.html"),"utf8");
const scripts=[...html.matchAll(/<script[^>]+src="([\w-]+\.js)"/g)].map(m=>m[1]);
for (const f of scripts) if (!["workshop.js","play-pictures.js","diagram-style.js"].includes(f)) require(path.join(docs,f));
for (const id of ["pocketsPad","pocketsRow","pocketsCount","pocketsUndo","pocketsHint","pocketsRestart","pocketsLeft","pocketsRight"])
  assert.equal(html.split('id="'+id+'"').length,2,"Missing or repeated "+id);
const G=PuzzleGeometry, engine=PuzzleLab.engines.pockets, Game=PocketsGame;
assert.ok(engine.title.length<11 && engine.subtitle.length<24);

// ---- boards: replay every route with rules written again from the brief ------
const D={E:[1,0],W:[-1,0],N:[0,1],S:[0,-1]};
const roll=(c,d)=>({E:{...c,down:c.east,west:c.down,up:c.west,east:c.up},W:{...c,down:c.west,east:c.down,up:c.east,west:c.up},
  N:{...c,down:c.north,south:c.down,up:c.south,north:c.up},S:{...c,down:c.south,north:c.down,up:c.north,south:c.up}})[d];
function simulate({side,cells,start,twist},word,see) {
  let cube={down:0,up:1,north:2,south:3,east:4,west:5};
  for (let i=0;i<twist;i++) cube={...cube,west:cube.north,south:cube.west,east:cube.south,north:cube.east};
  const board=[...cells], at=(x,y)=>(side-1-y)*side+x, full=new Set([0]);
  let {x,y}=start;
  assert.equal(board[at(x,y)],"0");
  board[at(x,y)]=".";
  see?.({x,y,cube,full,board});
  for (const d of word) {
    x+=D[d][0]; y+=D[d][1]; cube=roll(cube,d);
    assert.ok(x>=0 && y>=0 && x<side && y<side,"Left the board");
    const c=board[at(x,y)];
    if (c!==".") {
      assert.equal(c,String(cube.down),"Landed on "+c);
      assert.ok(!full.has(cube.down));
      full.add(cube.down);
      board[at(x,y)]=".";
    }
    see?.({x,y,cube,full,board});
  }
  return full.size===6;
}
const bottom=p=>p.center[2]-p.size[2]/2;
const low=parts=>Math.min(...parts.flatMap(p=>G.assemble(p).v.map(v=>v[2])));
let boards=0, inventory;
const signature=r=>r.parts.map(p=>p.name+" "+p.v.length+" "+p.size.map(x=>x.toFixed(3))).sort().join("\n");
for (const level of [0,1,2,3]) for (const seed of [42,7,979]) {
  const r=PuzzleLab.generate("pockets",level,1,seed,{},"name"), p=r.recipe.params.pitch, n=r.layout.side;
  const same=PuzzleLab.generate("pockets",level,1,seed,{},"name");
  assert.deepEqual(same.layout,r.layout);
  assert.ok(r.reusable);
  inventory??=signature(r);
  assert.equal(signature(r),inventory,"The printed kit must not depend on the challenge");
  const stops=[];
  assert.ok(simulate(r.layout,r.path,s=>stops.push({...s,full:new Set(s.full),board:[...s.board]})));
  assert.equal(r.walkthrough.length,r.path.length+1);
  assert.equal(r.difficulty.value,r.path.length);
  const cube=r.walkthrough[0].parts.findIndex(q=>q.name==="Cube");
  r.walkthrough.forEach(({parts,caption},i)=>{
    const {x,y,full,board}=stops[i], spot=(u,v)=>[(u-(n-1)/2)*p,(v-(n-1)/2)*p];
    const near=(q,[u,v],d=.02)=>Math.abs(q.center[0]-u)<d && Math.abs(q.center[1]-v)<d;
    assert.ok(near(parts[cube],spot(x,y)),"The cube is off its square at step "+i);
    // A loose peg stays on its square. A taken one is inside the cube.
    engine.names.forEach((name,id)=>{
      const q=engine.peg(parts,id), [a,b,c]=q.center.map((v,k)=>Math.abs(v-parts[cube].center[k]));
      if (full.has(id)) assert.ok(Math.max(a,b,c)<p/2,name+" fell out at step "+i);
      else {const j=board.indexOf(String(id));assert.ok(near(q,spot(j%n,n-1-Math.floor(j/n))),name+" moved at step "+i);}
    });
    if (i) {
      assert.match(caption,/^Roll (right|left|away from you|toward you)\./);
      const got=[...full].find(id=>!stops[i-1].full.has(id));
      assert.equal(/clicks in/.test(caption),got!==undefined);
      if (got!==undefined) assert.ok(caption.includes("The "+engine.names[got]+" clicks in."));
    }
  });
  assert.match(r.walkthrough.at(-1).caption,/You win!/);
  // The cube really tips: it rises, stays above the board and lands flat.
  const rest=low([r.walkthrough[0].parts[cube]]);
  for (const i of [1,2,r.path.length]) for (const t of [.25,.5,.75]) {
    const parts=PuzzleMotion.pose(r,i,t), moving=parts[cube];
    assert.ok(low([moving])>rest-1.3,"The cube sinks into the board");
    assert.ok(moving.center[2]>r.walkthrough[i].parts[cube].center[2]+1);
  }
  boards++;
}
console.log(boards+" boards replayed with a second set of rules: squares, pegs, captions, tipping and one fixed kit.");

// ---- expert choices: the shortest, a middle and the longest board of each kind ---
{
  let tried=0, slowest=0;
  const timed=f=>{const t=process.hrtime.bigint();f();return Number(process.hrtime.bigint()-t)/1e6;};
  for (const side of [4,5]) for (let n=0;n<=4;n++) {
    const {options,params}=PuzzleOptions.editor(engine,1,1,42,{side,posts:n,par:42}), all=options.par;
    assert.ok(params.side===side && params.posts===n && all.length>1);
    for (const par of [all[0],all[all.length>>1],all.at(-1)]) for (const seed of [42,500000]) slowest=Math.max(slowest,timed(()=>{
      const layout=Game.generate({side,posts:n,par},1,seed); tried++;
      assert.ok(layout.par===par && engine.posts(layout)===n && layout.side===side);
    }));
  }
  assert.ok(slowest<12000,"A choice takes "+Math.round(slowest)+" ms");
  // A link can ask for more than the menus offer. It must fail at once, not freeze the page.
  assert.ok(timed(()=>assert.throws(()=>PuzzleLab.generate("pockets",3,1,42,{posts:0}),/Choose \d+ to \d+ rolls/))<1000);
  // New challenge always changes the board, even when the fresh seed is the old one.
  for (const level of [0,1,2,3]) {
    const p=engine.defaults(level,1), board=seed=>Game.canon(Game.generate(p,level,seed)), next=engine.nextSeed(p,42,42,level);
    assert.ok(next!==42 && board(next)!==board(42));
    assert.equal(engine.nextSeed(p,NaN,7,level),7);
  }
  console.log("All "+tried+" expert boards were found, the slowest in "+Math.round(slowest)+" ms. A new challenge is a new board.");
}

// ---- print settings: every width and every clearance makes a whole kit ----------
{
  const [[,,from,to],[,,least,widest,by]]=engine.printFields, sizes=[];
  for (let pitch=from;pitch<=to;pitch++) sizes.push({pitch});
  for (let i=0;least+i*by<=widest+1e-9;i++) sizes.push({gap:+(least+i*by).toFixed(2)});
  for (const params of sizes) {
    const r=PuzzleLab.generate("pockets",1,1,42,params,"none");
    assert.equal(r.plate.length,12);
    for (const q of r.parts) G.check(q);
  }
  console.log("All "+sizes.length+" widths and clearances in the print menus make closed solids.");
}

// ---- drawings and the sheet ---------------------------------------------------
(async()=>{
  for (const [level,params] of [[0,{}],[1,{}],[2,{}],[3,{}],[1,{side:5}]]) {
    const r=PuzzleLab.generate("pockets",level,1,42,params,"none"), {layout}=r, n=layout.side;
    for (const key of ["path","walkthrough","solution"]) Object.defineProperty(r,key,{get() {throw Error("The sheet read the solution");}});
    const box=new El();
    PuzzleDiagrams(r,box);
    assert.equal(box.children.length,2);
    const [start,goal]=box.children.map(f=>f.innerHTML);
    // Read the board back from the picture: one outline per peg, a pad and a round knob per post.
    const cells=Array(n*n).fill("."), loops=PocketsArt.outlines(r), knobs=[];
    for (const [,points] of start.matchAll(/<polygon points="([^"]+)"/g)) {
      const xy=points.split(" ").map(s=>s.split(",").map(Number)), {lo,size}=G.bounds(xy.map(([x,y])=>[x,y,0]));
      const x=lo[0]+size[0]/2, y=lo[1]+size[1]/2, col=Math.floor(x), row=Math.floor(y);
      assert.ok(Math.abs(x-col-.5)<.03 && Math.abs(y-row-.5)<.03);
      const id=loops.findIndex(l=>l.length===xy.length && l.every(([u,v],i)=>Math.abs(u+x-xy[i][0])<.02 && Math.abs(v+y-xy[i][1])<.02));
      if (id<0) knobs.push(row*n+col); else cells[row*n+col]=String(id);
    }
    for (const [,x,y,w] of start.matchAll(/<rect x="([-.\d]+)" y="([-.\d]+)" width="([.\d]+)"/g))
      if (w==="0.72") cells[Math.floor(y)*n+Math.floor(x)]="#";
    assert.equal(cells.join(""),layout.cells);
    assert.deepEqual(knobs,[...layout.cells].flatMap((c,i)=>c==="#"?[i]:[]));
    assert.equal(goal.split("<polygon").length-1,12);
    for (const svg of [start,goal]) assert.doesNotMatch(svg,/NaN|undefined|<path|<g/);
    const steps=playSteps(r);
    assert.equal(steps.length,4);
    for (const s of steps) assert.ok(s.length<=135,s);
    const holder={querySelectorAll:q=>q!=="svg"?[]:box.children.map(f=>{
      const node=(tag,a)=>{const m=Object.fromEntries([...a.matchAll(/([\w-]+)="([^"]*)"/g)].map(x=>x.slice(1)));return {localName:tag,getAttribute:k=>m[k]??null};};
      const [,head,body]=f.innerHTML.match(/^<svg(.*?)>(.*)<\/svg>$/);
      return Object.assign(node("svg",head),{children:[...body.matchAll(/<(\w+)([^>]*?)\/>/g)].map(m=>node(m[1],m[2]))});
    })};
    const pdf=Buffer.from(await challengePDF(r,{diagrams:holder})).toString("latin1");
    assert.doesNotMatch(pdf,/NaN|undefined|Infinity/);
    assert.match(pdf,/HOW TO PLAY/);
    await assert.rejects(challengePDF(r),/both Start and Win/);
  }
  console.log("Start pictures read back to the exact board. Win pictures, steps and PDF sheets hold no solution.");

  // ---- play with the stand-in page --------------------------------------------
  const viewer={yaw:.3,set(parts,frame) {this.parts=parts;this.frame=frame;}};
  const player=new SolutionPlayer(viewer), play=new PocketsPlay(player,viewer);
  const key=(k,more={})=>{let stopped=false;page.preview.handlers.keydown({key:k,preventDefault() {stopped=true;},...more});return stopped;};
  const arrow={E:"ArrowRight",W:"ArrowLeft",N:"ArrowUp",S:"ArrowDown"}, say=()=>$("instruction").textContent;
  const settle=()=>{for (let i=0;i<20 && pending.size;i++) tick(100);assert.equal(pending.size,0);};
  const r=PuzzleLab.generate("pockets",1,1,42,{},"name"), before=JSON.stringify(r.recipe);
  assert.equal(play.render(r,"start"),false);
  assert.ok($("pocketsPanel").hidden);
  assert.equal(play.render(r,"try"),true);
  assert.ok(!$("pocketsPanel").hidden);
  const view=player.frame;
  // Turning on the star: four quarter turns come back to the same cube.
  const first=play.state.pose, seen=new Set([first]);
  for (let i=0;i<4;i++) {$("pocketsLeft").onclick();tick(90);assert.ok(player.cursor>0);seen.add(play.state.pose);settle();}
  assert.equal(play.state.pose,first);
  assert.equal(seen.size,4);
  key("ArrowRight",{shiftKey:true}); settle();
  assert.equal(play.twist,3);
  key("ArrowLeft",{shiftKey:true}); settle();
  assert.equal(play.twist,0);
  // The hint first finds the best way round, then leads to the win at par.
  for (let i=0;i<4 && r.layout.pars[play.twist]>r.layout.par;i++) {
    $("pocketsHint").onclick();
    assert.match(say(),/Turn the cube first/);
    const left=$("pocketsLeft").classList.contains("suggested");
    assert.notEqual(left,$("pocketsRight").classList.contains("suggested"));
    (left?$("pocketsLeft"):$("pocketsRight")).onclick(); settle();
  }
  const reasons={}, compass="NESW", words=[...Array(4)].map((_,i)=>$("pocketsPad").querySelector('[data-way="'+i+'"]'));
  let n=0;
  while (!Game.solved(play.state)) {
    // Try every refused roll from here. None may change anything.
    for (const d of "NESW") {
      const why=Game.why(play.state,d), kept=play.state;
      if (!why) continue;
      key(arrow[d]); tick(200);
      assert.strictEqual(play.state,kept);
      assert.equal(play.history.length,n);
      assert.match(say(),{edge:/board ends/,post:/post blocks/,"wrong shape":/doesn't fit|already full/}[why]);
      assert.ok(words[compass.indexOf(d)].classList.contains("refused"));
      if (player.running) assert.ok(low([viewer.parts.find(p=>p.name==="Cube")])>0);
      reasons[why]=(reasons[why]||0)+1;
      settle();
      assert.deepEqual(viewer.parts.map(p=>p.v[0]),play.frame("").parts.map(p=>G.assemble(p).v[0]));
    }
    $("pocketsHint").onclick();
    const i=words.findIndex(b=>b.classList.contains("suggested"));
    assert.ok(i>=0 && say().startsWith("Try rolling "));
    assert.match(words[i].getAttribute("aria-label"),/^Roll .* side meets (a bare square|the \w+ peg)\.$/);
    // Answer faster than the animation: the next roll starts at the last stop.
    words[i].onclick(); tick(60);
    n++;
    assert.equal(play.history.length,n);
    assert.strictEqual(player.frame,view,"The camera must not jump");
  }
  assert.equal(n,r.layout.par);
  assert.match(say(),/You win! No shorter way/);
  assert.ok($("pocketsHint").disabled && words.every(b=>b.disabled));
  assert.equal($("pocketsRow").innerHTML.split('class="full').length-1,6);
  assert.equal($("pocketsCount").textContent,n+" rolls · Par "+n);
  settle();
  // Switching tabs keeps the position. Undo runs all the way back.
  play.render(r,"win"); play.render(r,"try");
  assert.equal(play.history.length,n);
  key("z",{ctrlKey:true}); tick(50);
  assert.equal(play.history.length,n-1);
  while (play.history.length) $("pocketsUndo").onclick();
  settle();
  assert.equal(play.state.filled,1);
  assert.equal(play.state.cells,Game.start(r.layout,0).cells);
  assert.ok(!$("pocketsLeft").hidden && $("pocketsUndo").disabled);
  // The arrows follow the camera: seen from the east, "right" is north.
  viewer.yaw=Math.PI/2; viewer.onProject();
  const free=[..."NESW"].find(d=>!Game.why(play.state,d)), aim=Game.step(play.state,free);
  key(["ArrowUp","ArrowRight","ArrowDown","ArrowLeft"][(compass.indexOf(free)+1)%4]); settle();
  assert.deepEqual(play.state,aim);
  viewer.yaw=.3; viewer.onProject();
  $("pocketsRestart").onclick();
  assert.equal(play.history.length,0);
  // Reduced motion: no frame between two stops is ever drawn.
  calm=true;
  key(arrow[free]);
  assert.equal(pending.size,0);
  assert.equal(player.cursor,1);
  calm=false;
  // Keys outside the game stay with the browser.
  assert.equal(key("Tab"),false);
  assert.equal(key("ArrowUp",{altKey:true}),false);
  play.render(r,"start");
  assert.equal(key("ArrowUp"),false);
  assert.equal(JSON.stringify(r.recipe),before);
  play.render(PuzzleLab.generate("pockets",1,1,43,{},"name"),"try");
  assert.equal(play.history.length,0);
  assert.equal(play.render(PuzzleLab.generate("roll"),"start"),false);
  assert.ok($("pocketsPanel").hidden);
  console.log("Played to par by hints with every refusal on the way ("+Object.entries(reasons).map(a=>a.join(" ")).join(", ")+"), undo, turns, camera, restart and reduced motion.");
  if (process.argv.includes("--browser")) await browser();
})().catch(e=>{console.error(e);process.exitCode=1;});

// ---- a real browser: whole boards by keyboard and by touch -------------------
// Set SHOTS to a folder to keep screenshots.
async function browser() {
  const {chromium}=require("playwright"), chrome=await chromium.launch();
  try {
    for (const [w,h,level,hand,more] of [[1360,900,1,"keyboard",{}],[820,1100,3,"keyboard",{reducedMotion:"reduce"}],
        [390,844,0,"touch",{hasTouch:true}],[320,640,2,"touch",{hasTouch:true}]]) {
      const tab=await chrome.newPage({viewport:{width:w,height:h},...more}), faults=[];
      tab.on("pageerror",e=>faults.push(e.message));
      const shot=async name=>process.env.SHOTS && tab.screenshot({path:path.join(process.env.SHOTS,w+"-"+name+".png")});
      const ready=()=>tab.waitForFunction(()=>document.getElementById("wait").hidden);
      const text=id=>tab.textContent("#"+id);
      await tab.goto("file://"+docs+"/index.html#pockets");
      await ready();
      await tab.click('#level [data-val="'+level+'"]'); await ready();
      await tab.click('#views [data-val="try"]');
      await tab.evaluate(()=>document.getElementById("preview").scrollIntoView());
      await tab.waitForTimeout(150);
      await shot("start");
      // No sideways scrolling, and every control is big enough for a finger.
      assert.ok(await tab.evaluate(()=>document.documentElement.scrollWidth<=innerWidth),"The page scrolls sideways at "+w);
      const small=await tab.evaluate(()=>[...document.querySelectorAll("#pocketsPanel button")].filter(b=>{
        const r=b.getBoundingClientRect();return r.width<40 || r.height<40;}).map(b=>b.id+b.dataset.way));
      assert.deepEqual(small,[],"Small targets at "+w);
      const {layout}=await tab.evaluate(l=>PuzzleLab.generate("pockets",l,1,42,{},"name"),level);
      const press=async(name,id)=>hand==="keyboard"?tab.keyboard.press(name):tab.tap(id);
      for (let i=0;i<layout.twist;i++) await press("Shift+ArrowLeft","#pocketsLeft");
      for (const [i,d] of [...layout.path].entries()) {
        const k="NESW".indexOf(d);
        await press(["ArrowUp","ArrowRight","ArrowDown","ArrowLeft"][k],'#pocketsPad [data-way="'+k+'"]');
        if (i===Math.floor(layout.path.length/2)) {await tab.waitForTimeout(700);await shot("middle");}
      }
      assert.match(await text("instruction"),/You win! No shorter way/);
      await tab.waitForTimeout(700);
      await shot("won");
      assert.deepEqual(faults,[]);
      await tab.close();
      console.log("Chromium "+w+" x "+h+": "+layout.par+" rolls by "+hand+(more.reducedMotion?", reduced motion":"")+".");
    }
  } finally {await chrome.close();}
}
