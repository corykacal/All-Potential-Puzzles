// Landslide as a printable puzzle: the box from rules.js with its parts and its moves.
// Still missing: the level part of the README.
(() => {
  "use strict";
  if (typeof require==="function") { require("./rules.js"); if (!globalThis.LandslideMesh) require("./landslide-mesh.js"); }
  const R=Landslide,side=["left","right","back","front"];

  /** The moving model. A state is the list of cells from rules.js. The box lies still in it. */
  function rigFor(board,names,pitch,clearance,word) {
    const b=R.plan(board),d=LandslideMesh.sizes(board,pitch,clearance),{w,N}=b,all=["Coin",...names],start=b.start;
    const spot=c=>c===N?[d.cup,d.door]:d.at(c%w,Math.floor(c/w));
    const shift=(i,c)=>{ const [x,y]=spot(c),[u,v]=spot(start[i]); return {dx:x-u,dy:y-v}; };
    const pose=s=>Object.fromEntries(all.map((n,i)=>[n,shift(i,s[i])]));
    const unit=t=>t<2?1:w,sign=t=>t&1?1:-1;
    // One tilt as legs of one cell. In each leg everything that moves takes the same step.
    const path=(s,to,t)=>{
      const list=[{}]; let now=s;
      while (now.some((c,i)=>c!==to[i])) {
        const next=now.map((c,i)=>c===to[i]?c:to[i]===N && c%w===w-1?N:c+sign(t)*unit(t));
        // The cup lies a little further out than the next cell would, so the coin ends with a short step of its own.
        const out=next[0]===N && now[0]!==N,leg=Object.fromEntries(all.flatMap((n,i)=>next[i]===now[i]?[]:[[n,shift(i,next[i])]]));
        if (out) list.push({...leg,Coin:{...leg.Coin,dx:shift(0,now[0]).dx+pitch}},{Coin:leg.Coin}); else list.push(leg);
        now=next;
      }
      return list;
    };
    const moves=s=>s[0]===N?[]:[0,1,2,3].flatMap(t=>{
      const to=R.tilt(b,s,t);
      return to.every((c,i)=>c===s[i])?[]:[{id:R.sides[t],to,say:"Tip the "+side[t]+" side down.",path:path(s,to,t)}];
    });
    // What plastic has to stop: a push past a neighbour or sideways, and a pull against the lid.
    const blocked=s=>{
      const free=new Set(R.nudges(b,s).map(([t,e])=>e.findIndex((c,i)=>c!==s[i])+":"+t)),list=[];
      all.forEach((n,i)=>{
        if (!i && s[0]===N) return;
        const at=shift(i,s[i]);
        for (let t=0;t<4;t++) if (!free.has(i+":"+t)) list.push({id:n+" "+side[t],path:[{},{[n]:{dx:at.dx+(t<2?sign(t)*pitch/2:0),dy:at.dy-(t<2?0:sign(t)*pitch/2)}}]});
        list.push({id:n+" up",path:[{},{[n]:{...at,dz:3}}]});
      });
      // The cup keeps the lid in, and the hooks keep the cup on.
      if (s===start) list.push({id:"Lid right",path:[{},{Lid:{dx:9}}]},{id:"Lid up",path:[{},{Lid:{dz:3}}]},
        {id:"Cup right",path:[{},{Cup:{dx:6}}]},{id:"Cup down",path:[{},{Cup:{dz:-3}}]},{id:"Box down",path:[{},{Foot:{dz:3}}]},{id:"Foot aside",path:[{},{Foot:{dx:6}}]});
      return list;
    };
    const last=R.replay(board,word);
    return {start,solution:[...word],won:s=>s[0]===N,pose,moves,blocked,show:{start:pose(start),win:pose(last)},directions:["+z","-z","+x"]};
  }

  PuzzleLab.engines.landslide={
    title:"Landslide",
    subtitle:"Free the coin",
    fields:[["tilts","Fewest tilts",[5,9,14,20]]],
    printFields:[["pitch","Cell size (mm)",[28,33.5]],["clearance","Gap per side (mm)",.2,.55,.05]],
    defaults:level=>({tilts:[5,9,14,20][level],pitch:33.5,clearance:.35}),
    build({tilts,pitch,clearance},level,seed) {
      const found=R.make([5,9,14,20].indexOf(tilts),seed),board=found.d,g=R.graph(board),word=R.solve(board,g);
      const count={x:0,y:0},names=board.bars.map(p=>(p.axis==="x"?"Blue ":"Green ")+ ++count[p.axis]);
      const parts=LandslideMesh.parts({board,pitch,clearance,names}),rig=rigFor(board,names,pitch,clearance,word),picture=R.show(R.plan(board),R.plan(board).start);
      const startText="The coin is shut in by "+names.length+" bars.",winText="The coin has slid out into the cup.";
      return {layout:{rows:picture},parts,rig,bars:names.length,reusable:true,startText,winText,
        setupText:"Stand the box on its foot. Lay the pieces as the picture shows, slide the lid in from the right and hang the cup on.",
        walkthrough:PuzzleRig.walkthrough(parts,rig,{start:startText,end:winText}),path:[...word],
        metric:[word.length,"tilts"],secondary:[found.world.size,"positions"],difficulty:{metric:"tilts",value:word.length,unit:"tilts"},
        difficultyNote:"The shortest solution. Clean tilts reach "+g.at.length+" positions, and the coin can still get out of every one of them.",
        rules:"Tip one side of the box down. Every piece slides that way until something stops it. Bars only slide lengthwise. Win when the coin is in the cup.",
        print:"Print without supports: the tray, the cup and the lid as they stand, the bars and the coin face down, the foot wide side down. "+
          (pitch<33?"At this size the coin is small enough to swallow. Keep it away from small children.":"The coin is 32.7 mm wide, too large for a small child to swallow."),
        solution:[...word].map(c=>side[R.sides.indexOf(c)]).join(", ")};
    },
    page:{
      note:"Everything slides at once. The same kit makes every box.",
      steps:()=>["Lay the pieces as the picture shows and close the lid.","Tip one side of the box down. Everything that can slide slides at once.","Bars only slide lengthwise. They stop at a wall or at another piece.","Win when the coin slides out into the cup."],
      info:r=>r.bars+" bars · "+r.metric[0]+" tilts",
      kit:()=>"Nothing. A new seed is a new layout of the same pieces."
    }
  };
  if (typeof module==="object" && module.exports) module.exports=rigFor;
})();
