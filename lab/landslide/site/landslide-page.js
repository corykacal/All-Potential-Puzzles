// Landslide on the website: a fixed list of boards, the way back to the start, the motion and the pictures.
// Still missing: the list moves into rules.js once make(level, seed) picks boards that have a reset.
(() => {
  "use strict";
  const R=Landslide, G=PuzzleGeometry, parts=PuzzleLab.engines.landslide, {sides}=R;
  const named=["left","right","back","front"], down=[[-1,0],[1,0],[0,1],[0,-1]];
  const hidden=new Set(["Lid","Foot"]);   // The lid would cover the pieces on the screen.
  const SHAKE="LBRFLBRF";                 // With the coin in the hand this brings all bars home.

  // [board, tips from home that end at the start, fewest tips that free the coin], easy first.
  // From lab/landslide/search.js 3222/3222 6: every one has the reset and no dead end.
  // The fewest tips, the reset and the way out are checked again in test_landslide_site.js.
  const LEVELS=R.levels||[
    [
      [".AAABC/..DDBC/E....F/E....F/E....o/..GGHH>","LBR",4],
      [".AAABC/..DDBC/E....C/E....o/F...../F.GGHH>","LBR",4],
      ["ABBBCD/A.EECD/F....D/F....o/....../..GGHH>","LBRB",4],
      ["AAABCD/EE.BCD/F....D/Fo..../....../GGHH..>","LBL",5],
      ["AAA.BC/DD..BC/E....F/E....F/Eo..../GGHH..>","LBL",5],
      ["ABBCC./ADD.../E...FG/E...FG/o....G/HHH...>","LFRBL",6],
      ["AAA.../.BB.../C...../C..D.E/o..DFE/GGHHFE>","LBRBLF",6],
      ["A.BBCC/A...DD/E...FG/E...FG/....oG/.HHH..>","LFRB",7],
      ["ABBoCD/AE..CD/.E...D/....FF/....GG/...HHH>","LBLBRB",7],
      [".AABB./CDD.../C....E/C....E/o...FG/HHH.FG>","LFRBLF",7]
    ],
    [
      ["..AABB/....CC/D...../D...EF/G...EF/GHHHoF>","LFR",8],
      [".AAoBC/....BC/.....C/....DD/EF..GG/EF.HHH>","LBLBR",8],
      ["AAo.BC/....BC/.....C/DD..../EFGG../EFHHH.>","LBLB",9],
      ["A.BBCC/A...DD/A...EF/....EF/....oG/.HHH.G>","LFRB",9],
      [".AAABC/..DDBC/E...oC/E...../F...../F.GGHH>","LBLBR",10],
      ["AABBCD/..EECD/F...oD/F...../G...../G..HHH>","LBR",10],
      [".AAA../..BB.C/....DC/E...DF/E...oF/E.GGHH>","LBLBRF",11],
      ["AAA.../.BB.../....CD/...ECD/F..EoD/F.GGHH>","LBLBRF",11],
      ["A...../ABBBCC/A...Do/E.FFDG/E....G/....HH>","LBRFRB",11],
      ["A...../ABBBCC/D...Eo/D.FFEG/D....G/....HH>","LBRFRB",11]
    ],
    [
      [".AAABC/..DDBC/E...oF/E....F/E...../..GGHH>","LBLBR",12],
      ["ABCCDE/AB..DE/.....E/...FFo/....GG/...HHH>","LBRB",12],
      ["....../ABBCCC/A....o/D.EEFG/D...FG/D...HH>","LBRFR",12],
      ["AAA.../BB..../C...../C...DE/Fo..DE/FGGHHE>","LBLF",12],
      ["AAABCD/EE.BCD/Fo...D/F...../....../GGHH..>","LBLB",13],
      ["AA..../BB..../C...../Co...D/EE.FGD/HHHFGD>","LBLBLF",13],
      ["AABBCD/EE..CD/Fo...G/F....G/F...../.HHH..>","LBRFLB",13],
      ["A...../ABBBCC/A..oDE/F.GGDE/F...../....HH>","LBR",14],
      ["A...../ABBBCC/D..oEF/D.GGEF/D...../....HH>","LBR",14],
      ["A...../ABBCCC/A..oDE/F.GGDE/F...../....HH>","LBR",14]
    ],
    [
      ["A...../ABBBCC/A..oDE/FGG.DE/F...../.HH...>","LB",15],
      ["A...../ABBCCC/D..oEF/DGG.EF/D...../.HH...>","LB",15],
      ["...AAA/....BB/....../C..D.E/C.oDFE/GGHHFE>","LBLFR",15],
      ["A...../ABBCCC/A..oDE/FGG.DE/F...../.HH...>","LB",15],
      ["....../ABBBCC/A...../DEE.../D...FG/DHHoFG>","LF",16],
      ["A..BBB/A..oCC/A...DE/....DE/.....F/GGHH.F>","LBLFRB",16],
      ["A.BBCC/A..oDD/A...EF/....EF/.....G/.HHH.G>","LBLFRB",16],
      ["....../ABBCCC/A...../A...DD/E...FG/EHHoFG>","LFR",17],
      ["....../ABBBCC/A...../A...DD/E...FG/EHHoFG>","LFR",17],
      ["....../ABBBCC/A...../D...EE/D...FG/DHHoFG>","LFR",17]
    ]
  ];
  const lowest=LEVELS.map(list=>list[0][2]), count=level=>LEVELS[level].length;
  const pick=(level,seed)=>LEVELS[level][((seed-1)%count(level)+count(level))%count(level)];

  // ---- rules: whole tips only, the coin comes back in through the slot ----
  const planOf=r=>r.board??=R.plan(R.parse(r.layout.rows));
  const same=(a,b)=>a.every((c,i)=>c===b[i]);
  const out=(b,s)=>s[0]===b.N;
  /** The board after a full tip. A coin in the hand stays there. */
  const tip=(b,s,side)=>R.tilt(b,s,side);
  /** The coin lies in the slot and the left side goes down: the bars slide, then the coin follows them in. */
  function enter(b,s) {
    const to=R.tilt(b,s,0).slice(), row=b.slot*b.w;
    R.fill(b,to);
    for (let x=b.w-1;x>=0 && !b.grid[row+x];x--) to[0]=row+x;
    return to;
  }
  /** Tips from any laying back to the start: [side, state before, state after, where the coin is]. */
  function wayBack(r,state) {
    const b=planOf(r), list=[];
    let s=state.slice(); s[0]=b.N;
    for (const c of SHAKE) { const side=sides.indexOf(c), to=tip(b,s,side); list.push({side,from:s,to,coin:"hand"}); s=to; }
    [...r.layout.reset].forEach((c,i)=>{
      const side=sides.indexOf(c), to=i?tip(b,s,side):enter(b,s);
      list.push({side,from:s,to,coin:i?"box":"slot"}); s=to;
    });
    return list;
  }
  /** Fewest tips that free the coin from here, or null. */
  function route(r,state) {
    const b=planOf(r), seen=new Map([[state.join(),null]]), queue=[state];
    for (const s of queue) {
      if (out(b,s)) { let word="", at=s; for (let e;(e=seen.get(at.join()));at=e[0]) word=sides[e[1]]+word; return word; }
      for (let t=0;t<4;t++) { const to=tip(b,s,t), key=to.join(); if (!seen.has(key)) { seen.set(key,[s,t]); queue.push(to); } }
    }
    return null;
  }

  // ---- motion: everything gains speed together and stops dead ----
  const PULL=.0019, LEAN=.42, GO=.23;     // mm per ms², full lean and the lean at which things slide, in radians
  /** One slide. far is how far each piece has to go along the side that is down. */
  function slide(r,from,to,side) {
    const a=r.rig.pose(from), b=r.rig.pose(to), [u,v]=down[side], far={}; let most=0;
    for (const n in a) { far[n]=Math.max(0,(b[n].dx-a[n].dx)*u+(b[n].dy-a[n].dy)*v); most=Math.max(most,far[n]); }
    return {side,from:a,to:b,far,most,ms:Math.sqrt(2*most/PULL),stops:[...new Set(Object.values(far))].filter(Boolean)};
  }
  const THUD=130;
  /** Where the pieces are ms after they let go, and the small knock of the box when they stop. */
  function during(s,ms) {
    const gone=PULL*ms*ms/2, [u,v]=down[s.side], at={}; let knock=0;
    for (const n in s.from) { const d=Math.min(gone,s.far[n]); at[n]=d===s.far[n]?s.to[n]:{dx:s.from[n].dx+u*d,dy:s.from[n].dy+v*d}; }
    for (const d of s.stops) { const x=(ms-Math.sqrt(2*d/PULL))/18; if (x>0) knock+=(d===s.most?1.3:.5)*x*Math.exp(1-x); }
    return {at,knock:[u*knock,v*knock]};
  }
  const solid=new WeakMap(), points=p=>{ if (!solid.has(p)) solid.set(p,G.assemble(p).v); return solid.get(p); };
  /** Turn for a lean [x,y] in radians. The low edge keeps touching the table. */
  function turn(r,[x,y]) {
    const a=Math.hypot(x,y), u=a?x/a:1, v=a?y/a:0, c=Math.cos(a), s=Math.sin(a), [[x0,y0],[x1,y1],z]=box(r), cx=(x0+x1)/2, cy=(y0+y1)/2;
    const spin=p=>{ const X=p[0]-cx, Y=p[1]-cy, f=X*u+Y*v, k=f*(c-1)+p[2]*s; return [cx+X+u*k,cy+Y+v*k,p[2]*c-f*s]; };
    const lift=-Math.min(...[x0,x1].flatMap(X=>[y0,y1].map(Y=>spin([X,Y,0])[2])),0);
    return {a,spin:p=>{ const q=spin(p); q[2]+=lift; return q; },z};
  }
  /** The tray as it stands on the table: two corners and its height. */
  function box(r) {
    if (!r.stand) {
      const b=G.bounds(points(r.parts.find(p=>p.name==="Tray"))), c=G.bounds(points(r.parts.find(p=>p.name==="Cup")));
      r.stand=[[b.lo[0],b.lo[1]],[Math.max(b.lo[0]+b.size[0],c.lo[0]+c.size[0]),b.lo[1]+b.size[1]],b.lo[2]+b.size[2]];
    }
    return r.stand;
  }
  /** All parts to draw. at holds the shift of every piece. A coin in the hand does not lean with the box. */
  function scene(r,{at,lean=[0,0],knock=[0,0],hand=null,ghosts=null}) {
    const {a,spin}=turn(r,lean), list=[];
    for (const p of r.parts) {
      if (hidden.has(p.name)) continue;
      const held=p.name==="Coin" && hand, {dx=0,dy=0}=(held?hand:at[p.name])||{}, dz=held?hand.dz:0;
      const move=dx || dy || dz || knock[0] || knock[1];
      const v=!move && !a?points(p):points(p).map(([x,y,z])=>{
        const q=[x+dx+(held?0:knock[0]),y+dy+(held?0:knock[1]),z+dz]; return held || !a?q:spin(q); });
      list.push({...p,v,size:[0,0,0],center:[0,0,0],rotate:0,invert:false});
    }
    for (const [name,shift] of ghosts||[]) {
      const p=r.parts.find(q=>q.name===name), b=G.bounds(points(p)), x=b.lo[0]+shift.dx, y=b.lo[1]+shift.dy, z=b.lo[2]+b.size[2]+.4, [w,h]=b.size, e=2.2;
      const v=[], f=[];
      for (const [x0,y0,x1,y1] of [[x,y,x+w,y+e],[x,y+h-e,x+w,y+h],[x,y+e,x+e,y+h-e],[x+w-e,y+e,x+w,y+h-e]]) {
        const i=v.length; v.push([x0,y0,z],[x1,y0,z],[x1,y1,z],[x0,y1,z]); f.push([i,i+1,i+2],[i,i+2,i+3]);
      }
      list.push({name:name+" ghost",v:a?v.map(spin):v,f,color:p.color,size:[0,0,0],center:[0,0,0],rotate:0,invert:false});
    }
    return list;
  }
  const ease=t=>t<=0?0:t>=1?1:t*t*(3-2*t), IN=230, OUT=240;
  const lasts=s=>Math.round(IN*.6+s.ms+THUD+OUT);
  /** The player asks for one step of the solution, t from 0 to 1. */
  function pose(r,step,t) {
    const now=r.walkthrough[step];
    if (!step || t>=1 || now.move===undefined) return now.parts;
    const side=sides.indexOf(now.move), s=now.slide??=slide(r,now.from,now.state,side), ms=t*now.duration;
    const {at,knock}=during(s,Math.max(0,ms-IN*.6)), a=LEAN*ease(ms/IN)*(1-ease((ms-now.duration+OUT)/OUT));
    return scene(r,{at,knock,lean:[down[side][0]*a,down[side][1]*a]});
  }
  /** Corners of the box in every lean, so that the picture never jumps. */
  function corners(r) {
    const [[x0,y0],[x1,y1],z]=box(r);
    return [[0,0],...down.map(([x,y])=>[x*LEAN,y*LEAN])].flatMap(lean=>{
      const {spin}=turn(r,lean); return [x0,x1].flatMap(x=>[y0,y1].flatMap(y=>[0,z].map(h=>spin([x,y,h])))); });
  }

  // ---- flat pictures, only rectangles, circles, polygons and text, for the page and the sheet ----
  const ink="#182446", S=12, X0=13, Y0=14;
  function picture(r,state,{arrow=-1,label}={}) {
    const b=planOf(r), d=R.moved(R.parse(r.layout.rows),state), W=b.w*S, H=b.h*S, mid=Y0+(b.slot+.5)*S;
    const rect=(x,y,w,h,fill,edge)=>'<rect x="'+x+'" y="'+y+'" width="'+w+'" height="'+h+'" fill="'+fill+'"'+(edge?' stroke="'+edge+'" stroke-width=".7"':'')+'/>';
    const size=W+28;
    let s='<svg class="board" viewBox="0 0 '+size+' '+size+'" xmlns="http://www.w3.org/2000/svg" role="img" aria-label="'+label+'">';
    s+=rect(0,0,size,size,"#ffffff")+rect(X0-4,Y0-4,W+8,H+8,"#33446f")+rect(X0,Y0,W,H,"#eef1f7");
    s+=rect(X0+W-.5,mid-S/2,5,S,"#eef1f7")+rect(X0+W+4,mid-S/2-1,10,S+2,"#eef1f7","#33446f");
    for (const p of d.bars) {
      const x=X0+p.x*S+.9, y=Y0+p.y*S+.9, n=p.n*S-1.8, t=S-1.8, flat=p.axis==="x";
      s+=rect(x,y,flat?n:t,flat?t:n,flat?"#2f58c4":"#7dc142",ink);
    }
    const c=state[0], x=c===b.N?X0+W+8.5:X0+(c%b.w+.5)*S, y=c===b.N?mid:Y0+(Math.floor(c/b.w)+.5)*S;
    s+='<circle cx="'+x+'" cy="'+y+'" r="4.9" fill="#ffc226" stroke="'+ink+'" stroke-width=".9"/><circle cx="'+x+'" cy="'+y+'" r="1.9" fill="#ffffff" stroke="'+ink+'" stroke-width=".7"/>';
    if (arrow>=0) {
      const [u,v]=down[arrow], ax=u<0?4.2:u>0?X0+W+9:X0+W/2, ay=v>0?4.6:v<0?Y0+H+9:Y0+H/2-S;
      const at=(f,g)=>(ax+u*f-v*g).toFixed(2)+","+(ay-v*f-u*g).toFixed(2);
      s+='<polygon points="'+[at(3.8,0),at(-3.4,-8),at(-3.4,8)].join(" ")+'" fill="#e5402f" stroke="'+ink+'" stroke-width=".7"/>';
    }
    return s+"</svg>";
  }
  const spoken=list=>list.length<2?list.join():list.slice(0,-1).join(", ")+" and "+list.at(-1);
  const ending=r=>spoken([...r.layout.reset].map(c=>named[sides.indexOf(c)]));
  /** Start, one tip, win and the bars at home. The tip shown moves the most, whether or not it helps. */
  function pictures(r) {
    const b=planOf(r), s=b.start, moved=t=>tip(b,s,t).reduce((n,c,i)=>n+(c!==s[i]),0);
    const t=[0,1,2,3].reduce((a,t)=>moved(t)>moved(a)?t:a), win=r.walkthrough.at(-1).state, home=wayBack(r,win)[SHAKE.length-1].to;
    return [
      {svg:picture(r,s,{label:"The board at the start"}),caption:"Start"},
      {svg:picture(r,tip(b,s,t),{arrow:t,label:"The board after the "+named[t]+" side went down"}),caption:"After the "+named[t]+" side went down"},
      {svg:picture(r,win,{label:"The coin is in the cup"}),caption:"Win"},
      {svg:picture(r,home,{label:"The bars before the coin goes back in"}),caption:"Before the coin goes back in"}];
  }
  /** Start and Win stay drawings, because the PDF sheet takes exactly two. The others are images. */
  function show(r,container) {
    container.replaceChildren(...pictures(r).map(({svg,caption},i)=>{
      const f=document.createElement("figure"), c=document.createElement("figcaption");
      f.className="landslideStep";
      if (i%2) {
        const image=document.createElement("img");
        image.className="board"; image.alt=svg.match(/aria-label="([^"]*)"/)[1]; image.src="data:image/svg+xml,"+encodeURIComponent(svg);
        f.append(image);
      } else f.innerHTML=svg;
      c.textContent=caption; f.append(c); return f;
    }));
  }

  PuzzleLab.engines.landslide={...parts,
    subtitle:"Tip it, free the coin",
    fields:[["tilts","Fewest tips, at least",lowest]],
    defaults(level,size) { return {...parts.defaults(level,size),tilts:lowest[level]}; },
    nextSeed(params,current,fresh,level) { return Number.isInteger(current)?((current-1)%count(level)+count(level))%count(level)+1:fresh; },
    build(params,level,seed) {
      const k=lowest.indexOf(params.tilts), [picked,reset,par]=pick(k,seed), make=R.make;
      const d=R.parse(picked.split("/")), old=parts.defaults(k);
      // The parts file asks rules.js for a board. It gets this one.
      R.make=()=>({d,par,world:{size:0}});
      let r;
      try { r=parts.build({...params,tilts:old.tilts},k,seed); } finally { R.make=make; }
      r={...r,layout:{rows:r.layout.rows,reset}};
      const ask="Get the coin out through the slot.", won="The coin is out.";
      Object.assign(r,{startText:ask,winText:won,
        setupText:"Lay the pieces as the Start picture shows and close the lid.",
        metric:[par,"tips"],secondary:[r.bars,"bars"],difficulty:{metric:"tips",value:par,unit:"tips"},
        difficultyNote:"The shortest solution. No tip can lose the board: the coin can still get out of every position.",
        rules:"Tip one side down. Every piece slides that way until something stops it. Bars only slide lengthwise. Win when the coin is out."});
      r.walkthrough=r.walkthrough.map((w,i,all)=>{
        const step={...w,parts:w.parts.filter(p=>!hidden.has(p.name)),caption:i?"Tip the "+named[sides.indexOf(w.move)]+" side down."+(i===all.length-1?" "+won:""):ask};
        if (i) { step.slide=slide(r,w.from,w.state,sides.indexOf(w.move)); step.duration=lasts(step.slide); }
        return step;
      });
      if (globalThis.PuzzleViewer) r.frame=PuzzleViewer.measure(corners(r));
      return r;
    },
    pose,
    page:{...parts.page,
      view:{yaw:0,pitch:1.02,factor:1.3},
      note:"Tip the box and everything slides at once. Four levels with ten boards each, all from one kit.",
      steps:r=>["Lay the pieces as the Start picture shows and close the lid.",
        "Tip one side down. Everything slides at once and stops at a wall or another piece. Bars only slide lengthwise.",
        "Win when the coin slides out through the slot.",
        "To play again, hold the coin. Tip left, back, right, front, twice around. Put the coin in the slot, then tip "+ending(r)+"."],
      info:r=>r.bars+" bars · "+r.metric[0]+" tips",
      kit:()=>"Print it once. Every board uses the same pieces in new places."
    }
  };
  globalThis.LandslidePage={LEVELS,SHAKE,LEAN,GO,THUD,down,named,plan:planOf,tip,enter,wayBack,route,slide,during,scene,pictures,show,ending,out,same};
})();
