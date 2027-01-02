// Loom. A card with a maze in it goes in on one side of a frame and has to come
// out on the other. Beads on cross rods stand in the maze and stop the card.
// This file deals cards and moves the model. rules.js is the rule and the solver.
// Still missing: a start locked inside, solid parts of the fish form, sample fish, README.
// Plan, none of it checked yet: the card starts at stop 5 with every bead in the middle row, a lock
// stop in weave keeps it there, and that row stays open up to column 4 so the card can be loaded with
// one push. In the frame a side wall 42 mm long and 2 mm thick is cut free and hooks in behind the
// tail (3 mm travel, about 0.55% strain). Slim floats 12 mm wide ride on upright rails of 4.4 x 12 mm,
// 24 to 36 mm high. One to four stripes in the tail show how hard a fish is.
(() => {
  "use strict";
  if (typeof require==="function") {
    if (!globalThis.PuzzleLab) for (const f of ["geometry","core","solid","rig"]) require("../../docs/"+f+".js");
    if (!globalThis.LoomRules) require("./rules.js");
    if (!globalThis.LoomMesh) require("./loom-mesh.js");
  }
  const R=LoomRules, {range}=R, rows=LoomMesh.rows;
  const levels=[{beads:2,pushes:12},{beads:3,pushes:20},{beads:3,pushes:32},{beads:4,pushes:40}];
  // Every second hole gets a rod.
  const rodsOf=beads=>range(beads).map(i=>2*i);

  /** Draw a maze, then flip a few walls at a time and keep what comes closer to the wish:
   *  this many pushes, a tempting wrong push at most steps, no long dull run, no cut-off cell.
   *  doors: the rows that may have the way in, and the way out. solid: cells without a lane.
   *  calm: rounds of taking out walls that the wish does not need, which leaves larger rooms.
   *  dress: what the card gets around its maze before it is solved, such as a head and a tail.
   *  lock: the stop where a latch drops in behind the card. keep: gaps that stay open, so that the card
   *  can be pushed in that far. A card that can be loaded into a trap is thrown away. */
  function deal({beads,pushes,columns,rows=LoomMesh.rows,doors=[range(rows),range(rows)],solid=[],calm=0,dress=map=>map,lock=0,keep=[]},dice,{tries=3,limit=700}={}) {
    const rods=rodsOf(beads), wide=columns+1, A=rows*wide, D=(rows-1)*columns;
    const ends=k=>k<A?[k-(k/wide|0)-1,k-(k/wide|0)]:[k-A,k-A+columns], cells=rows*columns-solid.length;
    const edge=k=>k<A && (k%wide===0 || k%wide===columns);
    const inner=range(A+D).filter(k=>!edge(k) && !keep.includes(k) && !ends(k).some(c=>solid.includes(c)));
    const draw=open=>dress(R.draw({length:columns,rows,across:open.slice(0,A),down:open.slice(A)}));
    const door=(open,e)=>{ for (const r of range(rows)) open[r*wide+e]=0; const d=doors[e?1:0]; open[d[dice(d.length)]*wide+e]=1; };
    // Joins cells through the given gaps. Returns the gaps that were needed to join them.
    function joins(gaps) {
      const up=range(rows*columns), top=a=>up[a]===a?a:up[a]=top(up[a]);
      return gaps.filter(k=>{ const [a,b]=ends(k).map(top); up[a]=b; return a!==b; });
    }
    function maze() {
      const open=Array(A+D).fill(0), order=inner.slice();
      for (let i=order.length-1;i>0;i--) { const j=dice(i+1); [order[i],order[j]]=[order[j],order[i]]; }
      for (const k of joins([...keep,...order])) open[k]=1;
      door(open,0); door(open,columns);
      return open;
    }
    function judge(open,least) {
      const card={map:draw(open),rods,lock}, G=R.graph(R.weave(card)), depth=G.left[0];
      if (depth<1) return null;
      const near=-1.2*Math.abs(pushes-depth)-2*(cells-1-joins([...keep,...inner.filter(k=>open[k])]).length);
      if (near+12<least || lock && R.traps(card).length) return null;
      const q=R.quality(G,2), value=near+12*Math.min(q.live,.7)/.7-.8*Math.max(0,q.dull-3);
      return {value,open,done:value>11.99};
    }
    let best=null;
    for (let t=0;t<tries && !best?.done;t++) {
      let now=null; while (!now) now=judge(maze(),-Infinity);
      for (let k=0;k<limit && !now?.done;k++) {
        const open=now.open.slice();
        for (let m=1+dice(3);m;m--) if (dice(12)) { const w=inner[dice(inner.length)]; open[w]=1-open[w]; } else door(open,dice(2)*columns);
        const next=judge(open,now.value);
        if (next && next.value>=now.value) now=next;
      }
      if (!best || now.value>best.value) best=now;
    }
    // Thin the walls, then a few times put some back at random and thin again. Fewest walls win.
    const shut=x=>inner.filter(k=>!x.open[k]).length;
    for (let round=0;round<calm;round++) {
      const open=best.open.slice(); if (round) for (const m of range(1+dice(3))) open[inner[dice(inner.length)]]=0;
      let now=round?judge(open,best.value):best; if (!now || now.value<best.value) continue;
      for (let found=true;found;) {
        found=false;
        for (const k of inner.filter(k=>!now.open[k])) {
          const open=now.open.slice(), next=(open[k]=1,judge(open,best.value));
          if (next && next.value>=best.value) { now=next; found=true; }
        }
      }
      if (shut(now)<=shut(best)) best=now;
    }
    return {map:draw(best.open),rods,lock};
  }

  // ---- The moving model -----------------------------------------------------

  // A position lists the card's stop, then the row of every bead.
  function rigOf(layout,p,path) {
    const s=LoomMesh.sizes(p), puzzle=R.weave(layout), g=R.space(puzzle), end=g.stops[0]-1;
    const names=["Card",...layout.rods.map((_,i)=>"Bead "+(i+1))], home=puzzle.start;
    const put=(i,v)=>({[names[i]]:i?{dy:(home[i]-v)*s.P}:{dx:-v*s.P}});
    const open=(at,i,e)=>g.free[R.code(g,at)]>>2*i+e&1;
    const step=(at,i,d)=>at.map((v,k)=>k===i?v+d:v);
    const count=(n,word)=>n+" "+word+(n>1?"s":"");
    const say=(i,d)=>i?"Slide bead "+i+" "+count(Math.abs(d),"lane")+(d>0?" towards you.":" away from you.")
      :(d>0?"Push the card on by ":"Pull the card back by ")+count(Math.abs(d),"step")+".";
    const over=(at,i)=>at[0]-1-layout.rods[i-1]>=0 && at[0]-1-layout.rods[i-1]<end-1-Math.max(...layout.rods);
    function moves(at) {
      const out=[];
      names.forEach((_,i)=>{ for (const e of [0,1]) for (let t=at,d=e?1:-1;open(t,i,e);) {
        t=step(t,i,d);
        out.push({id:(i?"bead "+i:"card")+" to "+t[i],to:t,say:say(i,t[i]-at[i]),path:[{},put(i,t[i])]});
      } });
      return out;
    }
    // Walls and rims, lifting anything, and the card the wrong side up.
    function blocked(at) {
      const out=[], here=pose(at);
      names.forEach((name,i)=>{
        for (const e of [0,1]) if (!open(at,i,e) && (i?over(at,i):e?at[0]<end:at[0]>0)) out.push({id:name+(e?"+":"-"),path:[{},put(i,at[i]+(e?1:-1))]});
        out.push({id:"lift "+name,path:[{},{[name]:{...here[name],dz:3}}]});
      });
      if (!at[0]) { const over={rotate:Math.PI,axis:[1,0,0],pivot:[0,0,s.floor+s.thick/2]}; out.push({id:"upside down",path:[{Card:{...over,dx:25}},{Card:{...over,dx:0}}]}); }
      return out;
    }
    const way=[home], pose=at=>names.reduce((o,_,i)=>({...o,...put(i,at[i])}),{});
    for (const [i,from,to] of path) way.push(step(way.at(-1),i,to-from));
    return {start:home,solution:path.map(([i,,to])=>(i?"bead "+i:"card")+" to "+to),moves,blocked,won:x=>x[0]===end,pose,
      show:{start:{},mid:pose(way[way.length>>1]),win:pose(way.at(-1))},
      press:{"Rod*|Frame":.3},directions:["+x","-x","-y","+z"]};
  }

  PuzzleLab.engines.loom={
    title:"Loom", subtitle:"Get the card through",
    fields:[["beads","Beads",1,4],["pushes","Fewest pushes",6,60],["columns","Card length (steps)",8,10]],
    printFields:[["pitch","Lane spacing (mm)",7.5,10,.5],["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:(level,size)=>({...levels[level],columns:8+size,pitch:8,clearance:.3}),
    build(p,level,seed) {
      const {map,rods}=deal(p,PuzzleLab.random(seed)), puzzle=R.weave({map,rods}), G=R.graph(puzzle), path=R.solve(puzzle,G);
      const layout={map,rods,start:puzzle.start.slice(1)}, rig=rigOf(layout,p,path), parts=LoomMesh.parts(layout,p);
      const result={layout,parts,rig,path,
        startText:"The beads are lined up with the way in.", winText:"The card is through.",
        setupText:"Put a bead on each rod, pin down, and a rod in every second hole. Line the beads up with the opening in the card's first end.",
        metric:[path.length,"pushes"], secondary:[G.size,"positions"],
        difficulty:{metric:"pushes",value:path.length,unit:"pushes"},
        difficultyNote:"Take a bead out for an easier game with the same card. Every card can be solved with any number of beads.",
        rules:"Push the card in on one side and bring it out on the other. A bead slides along its rod when the maze lets it. Nothing is lifted.",
        print:"Print the frame, four rods and four beads once. A new puzzle is one new card. Cards lie flat, lanes up. Beads print on their heads. No supports.",
        reusable:true};
      result.walkthrough=PuzzleRig.walkthrough(parts,rig,{start:result.startText,end:result.winText});
      result.solution=result.walkthrough.slice(1).map((x,i)=>i+1+". "+x.caption).join("\n");
      return result;
    },
    page:{
      note:"One frame, endless cards. Any card with a way through works with any number of beads.",
      steps:()=>["Line up the beads with the opening in the card.","Push the card in. When a bead stops it, slide that bead to another lane.","Stuck? Pull the card back a little and try another way.","You win when the card comes out on the other side."],
      info:r=>r.layout.rods.length+" beads · "+r.metric[0]+" pushes",
      kit:()=>"A new seed needs one new card. Frame, rods and beads stay the same."
    }
  };
  globalThis.Loom={deal,rigOf,rodsOf,levels};
  if (typeof module==="object" && module.exports) module.exports=globalThis.Loom;
})();
