// Loom on the website: which fish there are, and a game that moves one by the rules of rules.js.
// Missing: the printable parts. Until loom-mesh.js has a frame for five rows, only the fish is solid here.
//
// Positions are lists: the stop of the fish, then the row of every float, row 0 nearest to the player.
// The fish starts at the stop of its lock. Two latches behind its shoulders keep it from going back.
(() => {
  "use strict";
  if (typeof require==="function") {
    if (!globalThis.PuzzleLab) for (const f of ["geometry","core","solid"]) require("../../../docs/"+f+".js");
    if (!globalThis.LoomRules) require("../rules.js");
    if (!globalThis.LoomArt) require("./loom-art.js");
  }
  const R=LoomRules;

  // Used while there is no list of finished fish. Dealt by loom.js, easiest first.
  const spare=[
    {seed:105,pushes:9,stripes:1,map:[
      " o o o-o-o-o-o-o o o ",
      "     | | | | | |     ",
      " o o o-o-o-o-o-o-o o ",
      "     | | | | | | |   ",
      "-o-o-o-o-o-o o-o-o-o-",
      "     | | | | | | |   ",
      " o o o-o-o-o-o-o-o o ",
      "     | | | | | |     ",
      " o o o-o-o-o-o-o o o "]},
    {seed:111,pushes:11,stripes:1,map:[
      " o o o-o-o-o-o-o o o ",
      "     | | | | | |     ",
      " o o o-o-o-o-o-o o o ",
      "     | | | | | | |   ",
      "-o-o-o-o-o-o-o-o o-o-",
      "     | |   | | | |   ",
      " o o o-o-o-o-o-o-o o ",
      "     | | | | | |     ",
      " o o o-o-o-o-o-o o o "]},
    {seed:114,pushes:14,stripes:2,map:[
      " o o o-o-o-o-o-o o o ",
      "     | | |   | |     ",
      " o o o-o-o o-o-o-o o ",
      "     | | | |     |   ",
      "-o-o-o-o-o o-o-o-o-o-",
      "     | | |   | | |   ",
      " o o o-o-o-o o-o-o o ",
      "     | | | |         ",
      " o o o-o-o-o-o-o o o "]},
    {seed:214,pushes:14,stripes:2,map:[
      " o o o-o-o-o-o-o o o ",
      "     | | | | | |     ",
      " o o o-o-o-o-o-o o o ",
      "     | | | | |   |   ",
      "-o-o-o-o-o-o o o-o-o-",
      "     | | | | |   |   ",
      " o o o-o-o-o o-o-o o ",
      "     | | | | | |     ",
      " o o o-o-o-o-o-o o o "]},
    {seed:118,pushes:17,stripes:3,map:[
      " o o o-o-o-o o-o o o ",
      "     | | | | | |     ",
      " o o o-o-o-o-o o-o o ",
      "     | |   |   | |   ",
      "-o-o-o-o-o-o-o o-o-o-",
      "     | | | | | | |   ",
      " o o o-o-o-o-o o-o o ",
      "     | | | | |       ",
      " o o o-o-o-o-o-o o o "]},
    {seed:222,pushes:21,stripes:3,map:[
      " o o o-o o-o-o-o o o ",
      "     | |   |   |     ",
      " o o o-o o-o-o o-o o ",
      "     | | | |   | |   ",
      "-o-o-o-o-o o-o-o o-o-",
      "     | | | | | | |   ",
      " o o o-o-o o-o-o o o ",
      "     | | | | | |     ",
      " o o o-o-o o-o-o o o "]},
    {seed:122,pushes:22,stripes:4,map:[
      " o o o-o-o-o-o-o o o ",
      "     | |     | |     ",
      " o o o-o-o-o o o-o o ",
      "         | | | | |   ",
      "-o-o-o-o-o o-o o o-o-",
      "     | | | | | |     ",
      " o o o-o-o-o o-o-o o ",
      "     | |   | | |     ",
      " o o o-o-o-o-o o o o "]},
    {seed:226,pushes:26,stripes:4,map:[
      " o o o-o-o-o-o-o o o ",
      "     | | | |   |     ",
      " o o o-o-o o-o-o o o ",
      "     | | |   |   |   ",
      "-o-o-o-o-o-o o o-o-o-",
      "     |       | | |   ",
      " o o o o-o-o-o o-o o ",
      "       | | |   |     ",
      " o o o-o-o-o-o-o o o "]}
  ];
  const fish=(globalThis.LoomFish?.samples || spare).map(f=>({lock:5,rods:[0,2,4],...f}));
  const levelOf=k=>fish[k].stripes?fish[k].stripes-1:Math.min(3,Math.floor(4*k/fish.length));
  const names=n=>n===1?["float"]:n===2?["left float","right float"]:n===3?["left float","middle float","right float"]:
    ["first float","second float","third float","fourth float"].slice(0,n);

  /** One fish in play. Slider 0 is the fish, slider i the float on rod i-1. */
  class Game {
    constructor(card) {
      this.card=card; this.p=R.weave(card); this.names=["fish",...names(card.rods.length)];
      this.last=this.p.stops[0]-1; this.columns=R.roads(card.map).length; this.reset();
    }
    reset() { this.at=this.p.start.slice(); this.list=[]; }
    get won() { return this.p.won(this.at); }
    column(i) { return this.at[0]-1-this.card.rods[i-1]; }
    beside(i) { const c=this.column(i); return c<0 || c>=this.columns; }
    /** What stops slider i one step on (e=1) or back (e=0) from stop v: null, or the float and the wall that touch. */
    stop(i,v,e) {
      const {rods}=this.card, rows=this.p.stops[1];
      if (i) {
        const row=e?v:v-1, column=this.column(i);
        if (row>=0 && row<rows-1 && this.p.turn(this.at[0],i-1,row)) return null;
        return {slider:i,float:i,wall:{column,row,flat:true}};
      }
      const c=e?v:v-1;
      if (c>=this.last || c<0) return {slider:0,end:true};
      if (c<(this.card.lock||0)) return {slider:0,latch:true};
      const k=rods.findIndex((_,k)=>!this.p.pass(c,k,this.at[k+1]));
      return k<0?null:{slider:0,float:k+1,wall:{edge:c-rods[k],row:this.at[k+1]}};
    }
    /** The lowest and the highest stop that slider i reaches from here, and what stops it there. */
    reach(i) {
      let low=this.at[i], high=low, under, over;
      while (!(under=this.stop(i,low,0))) low--;
      while (!(over=this.stop(i,high,1))) high++;
      return {low,high,under,over};
    }
    /** Hold slider i at a wanted place, in stops. It goes as far as its walls let it. slack: play before a leg touches.
     *  land is the stop it settles on when let go. hit is what it is pressed against. */
    drag(i,want,slack=0,press=.16) {
      if (i && this.beside(i)) return {to:this.at[i],land:this.at[i],hit:null,beside:true};
      const {low,high,under,over}=this.reach(i), a=low-slack, b=high+(over.end?0:slack), to=Math.min(b,Math.max(a,want));
      return {to,land:Math.min(high,Math.max(low,Math.round(to))),
        hit:want>b+press && !over.end?over:want<a-press?under:null};
    }
    /** Let slider i settle on a stop. Pushing one piece twice in a row is one push. */
    settle(i,to) {
      const from=this.at[i], last=this.list.at(-1);
      if (to===from) return;
      this.at[i]=to;
      if (last?.[0]!==i) this.list.push([i,from,to]);
      else if (last[1]===to) this.list.pop();
      else last[2]=to;
    }
    undo() { const m=this.list.pop(); if (m) this.at[m[0]]=m[1]; return m; }
    /** The next push of a shortest way out from here. */
    hint() {
      this.graph||=R.graph(this.p); this.index||=new Map(this.graph.at.map((x,k)=>[x.join(),k]));
      const G=this.graph, s=this.index.get(this.at.join()), next=G.next[s]?.find(([t])=>G.left[t]===G.left[s]-1);
      return next && [next[1],this.at[next[1]],G.at[next[0]][next[1]]];
    }
  }
  const count=(n,word)=>n+" "+word+(n===1?"":word==="push"?"es":"s");
  const capital=s=>s[0].toUpperCase()+s.slice(1);
  /** One push in words. */
  const say=(game,[i,from,to])=>{
    const n=Math.abs(to-from);
    return i?"Slide the "+game.names[i]+" "+count(n,"lane")+(to>from?" away from you.":" towards you."):
      to===game.last?"Pull the fish out.":(to>from?"Pull the fish on ":"Push the fish back ")+count(n,"step")+".";
  };

  // A level without a fish of its own takes the nearest one that has some.
  const ofLevel=level=>{
    const all=fish.map((f,k)=>k), far=k=>Math.abs(levelOf(k)-level), least=Math.min(...all.map(far));
    return all.filter(k=>far(k)===least);
  };
  // The fish with this number. Any other number picks one of the same level.
  function pick(level,seed) {
    const same=ofLevel(level), own=same.find(k=>fish[k].seed===seed);
    return own??same[seed%same.length];
  }
  /** The next fish in the list, easiest first. After the last one it starts again. */
  function after(layout) { const k=(fish.findIndex(f=>f.seed===layout.fish)+1)%fish.length; return {seed:fish[k].seed,level:levelOf(k)}; }

  PuzzleLab.engines.loom={
    title:"Loom", subtitle:"Free the fish",
    fields:[], printFields:[], defaults:()=>({}),
    nextSeed:(p,seed,fresh,level)=>{
      const same=ofLevel(level).map(k=>fish[k]), k=same.findIndex(f=>f.seed===seed);
      return same[(k<0?seed%same.length:k)+1]?.seed??same[0].seed;
    },
    build(p,level,seed) {
      const card=fish[pick(level,seed)], game=new Game(card), G=R.graph(game.p), path=R.solve(game.p,G);
      if (!path) throw Error("This fish cannot get out.");
      game.graph=G;
      const ready=globalThis.LoomMesh?.rows===game.p.stops[1];
      const layout={fish:card.seed,map:card.map,rods:card.rods,lock:card.lock,start:game.p.start.slice(1)};
      const parts=ready?LoomMesh.parts(layout,p):[LoomArt.solid(card)];
      const at=[game.at.slice()], walkthrough=[{parts,at:at[0],caption:"The fish is stuck in the frame."}];
      for (const m of path) {
        const next=at.at(-1).slice(); next[m[0]]=m[2]; at.push(next);
        walkthrough.push({parts,at:next,caption:say(game,m)});
      }
      return {layout,parts,path,walkthrough,card,draft:!ready,reusable:true,
        startText:"The fish is stuck in the frame.", winText:"The fish is out.",
        metric:[path.length,"pushes"], secondary:[G.size,"positions"],
        difficulty:{metric:"pushes",value:path.length,unit:"pushes"},
        rules:"Pull the fish out of the frame at the far side. It slides one way and back, and its walls stop it when they meet the leg of a float. "+
          "A float slides along its own rail, across the fish, and its leg stays in the lanes. Two latches behind the fish keep it from going back out. "+
          "Nothing is lifted or forced. Pushing one piece any distance counts as one push.",
        print:ready?"Print the frame and the floats once. A new puzzle is one new fish. Every part lies flat and needs no supports.":
          "The parts are still being fitted, so there is nothing to download yet. You can play every fish here.",
        solution:walkthrough.slice(1).map((s,i)=>i+1+". "+s.caption).join("\n")};
    },
    page:{
      label:false,
      note:"One frame for every fish. Stripes on the tail show how hard it is.",
      steps:()=>["Pull the fish by its head. Its walls stop against the legs of the floats.",
        "Slide a float along its rail. Its leg moves into another lane of the fish.",
        "Stuck? Push the fish back a little and try another lane. Two latches keep it from leaving that way.",
        "You win when the whole fish is out on the other side."],
      info:r=>r.layout.rods.length+" floats · "+count(r.metric[0],"push"),
      kit:()=>"A new number needs one new fish. Frame and floats stay the same."
    }
  };
  globalThis.LoomPage={fish,levelOf,Game,say,after,capital};
  if (typeof module==="object" && module.exports) module.exports=globalThis.LoomPage;
})();
