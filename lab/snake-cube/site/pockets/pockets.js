// Pockets · roll an empty cube over six loose pegs until every pocket is full.
// The rules and the exact solver are in pockets-game.js, the solids in
// pockets-mesh.js. The variant study is in lab/snake-cube/keyed-cube.
(() => {
  "use strict";
  const {engines}=PuzzleLab, Game=PocketsGame, Mesh=PocketsMesh;
  const names=PocketsShapes.NAMES;
  const ways={E:"right",W:"left",N:"away from you",S:"toward you"};
  const title=s=>s[0].toUpperCase()+s.slice(1);
  const count=(n,one,many=one+"s")=>n+" "+(n===1?one:many);
  const posts=layout=>layout.cells.split("#").length-1;

  // ---- solids ---------------------------------------------------------------
  // The printed kit is the same for every challenge: four posts come with it, and
  // the ones a board does not use stay in the box. They are marked as spare and
  // never appear in the play views.
  const isPost=q=>/^Post/.test(q.name), isPeg=q=>/ peg$/.test(q.name), isCube=q=>q.name==="Cube";
  const most=Game.fields.find(f=>f[0]==="posts")[3];
  function kit(layout,p) {
    const parts=Mesh.kit(layout,{pitch:p.pitch,clearance:p.gap,posts:most});
    parts.filter(isPeg).forEach((q,id)=>q.name=title(names[id])+" peg");
    parts.filter(isPost).slice(posts(layout)).forEach(q=>q.spare=true);
    return parts;
  }
  const used=parts=>parts.filter(q=>!q.spare), peg=(parts,id)=>parts.filter(isPeg)[id];
  // In the preview only: a dark inside makes an empty pocket stand out. A pocket
  // point is under one side of the cube and well away from the other five.
  function paint(r) {
    const cube=r.parts.find(isCube), w=cube.size[0];
    PuzzleViewer.highlight(cube,v=>{
      const [near,next]=v.map(x=>Math.min(x,w-x)).sort((a,b)=>a-b);
      return near>.01 && next>.07*w;
    },"#111936",true);
  }

  // ---- motion ---------------------------------------------------------------
  const ease=t=>t*t*(3-2*t);
  // Tip up to the obstacle, rest there for a moment and fall back.
  const rock=t=>t<.38?ease(t/.38):t<.62?1:ease((1-t)/.38);
  const reach={edge:.10,post:.16,"wrong shape":.36};
  // Lift the cube off the star, turn it a quarter and set it down again. The
  // parts that travel are the ones that end in another place or another pose.
  const rides=(a,b)=>a.v!==b.v || a.center.some((x,i)=>x!==b.center[i]);
  function spin(before,after,t,turn) {
    const cube=before.find(isCube), [cx,cy]=cube.center;
    const a=turn*Math.PI/2*ease(t), c=Math.cos(a), s=Math.sin(a), lift=.3*cube.size[2]*Math.sin(Math.PI*t);
    return before.map((p,i)=>{
      if (!rides(p,after[i])) return p;
      const [x,y,z]=p.center;
      return {...p,rotate:p.rotate+a,center:[cx+(x-cx)*c-(y-cy)*s,cy+(x-cx)*s+(y-cy)*c,z+lift]};
    });
  }
  // A frame knows how it was reached: dir for a roll, back for an undone one,
  // turn for a quarter turn on the star and why for a roll that was refused.
  function pose(r,step,t) {
    const after=r.walkthrough[step];
    if (!step || t>=1) return after.parts;
    const before=r.walkthrough[step-1];
    if (t<=0) return before.parts;
    if (after.turn) return spin(before.parts,after.parts,t,after.turn);
    if (after.back) return Mesh.tip(after.parts,after.state,after.dir,1-ease(t));
    if (!after.why) return Mesh.tip(before.parts,before.state,after.dir,ease(t));
    const u=rock(t), tipped=Mesh.tip(before.parts,before.state,after.dir,reach[after.why]*u);
    // Whatever stands in the way turns white while the cube rests against it.
    return u<.6?tipped:tipped.map((p,i)=>i===after.hit?{...p,color:"#ffffff"}:p);
  }
  const frame=(parts,layout,state,caption,extra={})=>
    ({parts:Mesh.place(used(parts),layout,state),state,caption,duration:620,...extra});

  // The camera fits the whole board, with the view point a little above it to
  // leave room for the cube. One frame per board, so a roll never moves it.
  const frames=new WeakMap();
  function bounds({recipe,walkthrough}) {
    if (!frames.has(recipe)) {
      const parts=walkthrough[0].parts, [w,d]=parts[0].size;
      frames.set(recipe,{center:[0,0,.38*parts.find(isCube).size[2]],span:Math.hypot(w,d),floor:0});
    }
    return frames.get(recipe);
  }

  // ---- boards ---------------------------------------------------------------
  const recent=new Map();
  function design({side,posts,par},level,seed) {
    const key=[side,posts,par,level,seed].join();
    if (!recent.has(key)) {
      if (recent.size>=12) recent.delete(recent.keys().next().value);
      recent.set(key,Game.generate({side,posts,par},level,seed));
    }
    return structuredClone(recent.get(key));
  }
  // New challenge: another seed whose board is not the same one turned or mirrored.
  function nextSeed(p,current,fresh,level=1) {
    const look=seed=>Game.canon(design(p,level,seed));
    if (!Number.isInteger(current)) return fresh;
    for (const old=look(current);look(fresh)===old;) fresh=(fresh+1)%1000000;
    return fresh;
  }

  const fields=Game.fields;
  engines.pockets={
    title:"Pockets",subtitle:"Fill all six pockets",fields,generationFields:fields,
    // The mesh can build 34 mm squares too, but not with the widest clearance.
    printFields:[["pitch","Square width (mm)",35,46],["gap","Peg clearance per side (mm)",.25,.60,.05]],
    defaults:(level,size)=>({...Game.defaults(level),pitch:[36,40,44][size],gap:.40}),
    limits:p=>Game.limits(p),nextSeed,
    names,ways,posts,peg,pose,frame,bounds,paint,
    build(p,level,seed) {
      const layout=design(p,level,seed), {par,pars,path,twist}=layout;
      const parts=kit(layout,p), n=posts(layout);
      let state=Game.start(layout,twist);
      const far=names[Game.faces(state).north.shape];
      const walkthrough=[frame(parts,layout,state,"Put the cube on the star, star pocket down and the "+far+" away from you. The star clicks in.")];
      for (const dir of path) {
        const next=Game.step(state,dir), got=next.filled&~state.filled;
        state=next;
        walkthrough.push(frame(parts,layout,state,"Roll "+ways[dir]+"."+
          (got?" The "+names[Math.log2(got)]+" clicks in.":""),{dir}));
      }
      walkthrough.at(-1).caption+=" All six are in. You win!";
      const startText="Put the cube on the star with the star pocket down, any way round. The star clicks in.";
      const winText="Every pocket is full and the cube is whole.";
      const others=pars.filter((_,i)=>i!==twist);
      return {parts,layout,path:[...path],walkthrough,reusable:true,
        metric:[par,"rolls"],secondary:[layout.ways,layout.ways===1?"shortest route":"shortest routes"],
        difficulty:{metric:"Shortest solution",value:par,unit:"rolls"},
        difficultyNote:"The fewest rolls with the cube set down the best way round. The other three ways need "+
          others.slice(0,-1).join(", ")+" and "+others.at(-1)+".",
        startText,winText,setupText:startText,diagrams:["Pegs, posts and the star","A whole cube"],
        rules:"Set the pegs"+(n?" and "+count(n,"post"):"")+" on the board to match Start. "+startText+
          " Then roll the cube over one edge at a time onto the next square. Never lift it, slide it or spin it. "+
          "A square with a peg takes the cube only when the empty pocket of the same shape comes down on it. "+
          "The peg clicks in and travels with the cube, and its square is bare from then on. "+
          "Any side may land on a bare square. Posts block their square. You can always roll back, so you can never get stuck. "+winText,
        print:"Print the board, the cube, the six pegs and the four posts. Posts that are not on the sheet stay in the box. "+
          "A new challenge only moves the pegs and posts, so keep the kit. A board with more squares needs a new board. Keep the other parts.",
        solution:"Put the cube on the star, star pocket down, with the "+far+" away from you.\n\n"+
          path.replace(/./g,(d,i)=>(i+1)+". Roll "+ways[d]+"."+
            (layout.pickups.some(q=>q.step===i+1)?" "+title(names[layout.pickups.find(q=>q.step===i+1).shape])+".":"")+"\n").trim()};
    }
  };
})();
