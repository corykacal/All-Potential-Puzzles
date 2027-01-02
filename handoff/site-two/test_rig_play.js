// node --test test_rig_play.js. The shared page hooks, run on a tiny made-up puzzle
// and on the real puzzles listed below.
"use strict";
const test=require("node:test"), assert=require("node:assert/strict");
const nodes={};
const node=()=>({classList:{add(c){this.on=c;},remove(){},toggle(){}},children:[],listeners:{},hidden:false,textContent:"",
  after(x){this.next=x;},setAttribute(){},addEventListener(k,f){this.listeners[k]=f;},append(...x){this.children.push(...x);},
  replaceChildren(...x){this.children=x;},scrollIntoView(){}});
global.matchMedia=()=>({matches:true});
global.requestAnimationFrame=()=>1; global.cancelAnimationFrame=()=>{};
global.document={addEventListener(){},createElement:node,getElementById:id=>nodes[id]??=node()};
// The puzzles on the page that use the hooks. Each has ID-mesh.js and ID.js.
const puzzles=["stopper","keybunch"];
for (const f of ["geometry","rig","guides","motion","core","print-fit","forms","play-steps","viewer","player","rig-play","build",
  "solid",...puzzles.flatMap(id=>[id+"-mesh",id])]) require("./docs/"+f+".js");
const G=PuzzleGeometry, cube=(name,x)=>G.part(name,G.loft([G.rectangle(8,8),0],[G.rectangle(8,8),8]),"#eeaa3d",[x,0,4]);

// Two blocks on a line of four places. Block A must reach place 3. They cannot pass.
const places=[0,10,20,30];
PuzzleLab.engines.line={title:"Line",subtitle:"Reach the end",fields:[],printFields:[],defaults:()=>({}),
  build() {
    const parts=[cube("A",0),cube("B",10)];
    const at=(s,i)=>({dx:places[s[i]]-[0,10][i]}), names=["A","B"];
    const step=(s,i,d)=>{ const to=s.slice(); to[i]+=d; return to; };
    const ways=s=>[0,1].flatMap(i=>[-1,1].map(d=>({i,d,to:step(s,i,d),id:names[i]+(d>0?"+":"-")})));
    const open=({to,i})=>to[i]>=0 && to[i]<4 && to[0]!==to[1];
    const rig={start:[0,1],solution:["B+","B+","A+","A+"],won:s=>s[0]===2,pose:s=>({A:at(s,0),B:at(s,1)}),
      moves:s=>ways(s).filter(open).map(m=>({id:m.id,to:m.to,say:"Slide "+names[m.i]+(m.d>0?" right.":" left."),path:[{},{[names[m.i]]:at(m.to,m.i)}]})),
      blocked:s=>ways(s).filter(m=>!open(m)).map(m=>({id:m.id,why:"Blocked.",path:[{},{[names[m.i]]:{dx:at(s,m.i).dx+10*m.d}}]}))};
    return {parts,rig,layout:{},print:"Print flat.",walkthrough:PuzzleRig.walkthrough(parts,rig,{start:"Start.",end:"You win!"})};
  },
  page:{note:"A note.",steps:()=>["One.","Two.","Three.","Win."],info:()=>"2 blocks",kit:()=>"Nothing."}};
const make=()=>PuzzleLab.generate("line",1,1,42,{},"none");

test("steps, playback and size need no case for the family",()=>{
  const r=make();
  assert.deepEqual(playSteps(r),["One.","Two.","Three.","Win."]);
  const mid=PuzzleMotion.pose(r,1,.5), x=p=>p.center[0];
  assert(x(mid[1])>10 && x(mid[1])<20); assert.equal(x(mid[0]),0);
  assert.equal(PrintFit.choose("line",1,42,{},"none").recipe.size,1);
});

test("play, blocked moves, undo, hint, restart and win",()=>{
  const canvas=node(), player=new SolutionPlayer({set(p){this.parts=p;}}), play=new RigPlay(player,{canvas}), r=make();
  assert.equal(play.render(r,"start"),false);
  assert.equal(play.render(r,"try"),true);
  const list=()=>play.box.children.map(b=>b.textContent), press=t=>play.box.children.find(b=>b.textContent===t).onclick();
  assert.deepEqual(list(),["Slide B right."]);
  play.tap("A");                                   // stopped both ways
  assert.deepEqual(play.state,[0,1]); assert.equal(nodes.instruction.textContent,"Blocked.");
  assert.equal(play.history.length,0);
  assert.equal(player.steps.at(-1).parts[0].center[0],0);
  nodes.turnHint.onclick();
  assert.match(nodes.instruction.textContent,/Slide B right/);
  press("Slide B right."); press("Slide B left.");
  assert.deepEqual(play.state,[0,1]);
  nodes.turnUndo.onclick(); assert.deepEqual(play.state,[0,2]);
  press("Slide A right.");                         // off the stored solution
  nodes.turnHint.onclick();
  assert.match(nodes.instruction.textContent,/B right/);
  press("Slide B right."); press("Slide A right.");
  assert.equal(play.rig.won(play.state),true);
  assert.match(nodes.instruction.textContent,/You win/); assert.equal(list().length,0);
  assert.equal(nodes.turnHint.disabled,true);
  nodes.turnRestart.onclick(); assert.deepEqual(play.state,[0,1]);
});

test("a nudge leans on the stop and ends where it began",()=>{
  const r=make(), rig=r.rig, m=PuzzleRigPlay.nudge(rig,rig.start,rig.blocked(rig.start).find(m=>m.id==="A+"));
  const xs=m.path.map(p=>p.A.dx); assert.equal(xs[0],xs.at(-1)); assert(Math.max(...xs)>1 && Math.max(...xs)<2);
});

test("a puzzle can add one line on friction to its printing text",()=>{
  const {page}=PuzzleLab.engines.line, plain=make().print;
  page.friction="Rub candle wax on it if it drags.";
  assert.equal(make().print,plain+" "+page.friction);
  delete page.friction;
});

test("the hint search is shortest and respects its cap",()=>{
  const {rig}=make();
  assert.equal(PuzzleRigPlay.search(rig,rig.start).length,4);
  assert.equal(PuzzleRigPlay.search(rig,rig.start,{states:1}),null);
});

test("a refused worker falls back to short turns on the page",async()=>{
  PuzzleLab.engines.slow={...PuzzleLab.engines.line,*plan(p,level,seed) { for (let i=0;i<50;i++) yield; if (seed===1) throw Error("No luck."); return {seed}; },
    build(p,level,seed,found) { return {...PuzzleLab.engines.line.build(),layout:found}; }};
  await PuzzleBuild.find("slow",1,1,9);
  assert.equal(PuzzleBuild.find("slow",1,1,9),null);
  assert.equal(PuzzleLab.generate("slow",1,1,9,{},"none").layout.seed,9);
  await PuzzleBuild.find("slow",1,1,1);
  assert.throws(()=>PuzzleLab.generate("slow",1,1,1,{},"none"),/No luck/);
  assert.equal(PuzzleBuild.find("line",1,1,1),null);
  // Without plan, a build that takes found simply runs in one go.
  PuzzleLab.engines.plain={...PuzzleLab.engines.line,build(p,level,seed,found) { return {...PuzzleLab.engines.line.build(),layout:{had:!!found}}; }};
  await PuzzleBuild.find("plain",1,1,3);
  assert.equal(PuzzleLab.generate("plain",1,1,3,{},"none").layout.had,false);
});

for (const family of puzzles) test(family+" can be won by its hints, undone and told apart in the list",()=>{
  for (const level of [0,1,2,3]) {
    const r=PuzzleLab.generate(family,level,1,42,{},"none"), play=new RigPlay(new SolutionPlayer({set(){}}),{canvas:node()});
    play.render(r,"try");
    const states=[play.state]; let most=0;
    for (let n=0;!play.rig.won(play.state);n++) {
      assert(n<100);
      const words=play.box.children.map(b=>b.textContent); most=Math.max(most,...words.map(w=>w.length));
      assert.equal(new Set(words).size,words.length,family+" level "+level+" has two moves with one name");
      nodes.turnHint.onclick();
      const named=play.box.children.find(b=>b.classList.on==="suggested"); assert(named,"The hint is in the list");
      named.onclick(); states.push(play.state);
    }
    assert.equal(play.history.length,play.rig.solution.length);
    assert(most<=70,"A move name of "+most+" letters");
    while (play.history.length) { states.pop(); nodes.turnUndo.onclick(); assert.deepEqual(play.state,states.at(-1)); }
  }
});

test("a puzzle built from the worker's answer is the same puzzle",()=>{
  for (const family of puzzles) {
    const {build,defaults}=PuzzleLab.engines[family]; if (build.length<4) continue;
    const p=defaults(2,1), a=build(p,2,42), b=build(p,2,42,structuredClone({layout:a.layout,parts:a.parts,...a.keep}));
    assert.deepEqual(b.rig.solution,a.rig.solution); assert.deepEqual(b.layout,a.layout);
    assert.deepEqual(b.parts.map(p=>p.v.length),a.parts.map(p=>p.v.length));
  }
});
