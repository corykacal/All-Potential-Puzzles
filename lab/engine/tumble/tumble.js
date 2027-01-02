// Tumble: a frame you play by turning it. Two shafts cross a sliding bar.
// Each quarter turn lets the bar slide or the tiles fall. Make the ring whole.
(() => {
  "use strict";
  if (typeof require==="function") {
    for (const f of ["geometry","core","solid","rig"]) require("../../../docs/"+f+".js");
    if (!globalThis.TumbleMesh) require("./tumble-mesh.js");
  }
  const {engines,random,colors,dark}=PuzzleLab;

  // ---- The rule ----------------------------------------------------------
  // down: which side of the frame is at the bottom. 0 foot, 1 left, 2 top, 3 right.
  // last: where the tiles last fell, 0 foot or 2 top. bar: 0 left, 1 right.
  // low[i] and high[i] list the tiles under and over the bar in shaft i, from the
  // foot up. bay lists what sits in the bar's two bays (0 is empty).
  // Bar at the right: bays 0 and 1 face shafts 0 and 1. Bar at the left: bay 1
  // faces shaft 0, the solid block shuts shaft 1 and bay 0 stands aside.
  const bayAt=(bar,i)=>{ const k=i+1-bar; return k<2?k:-1; };
  const code=q=>[q.low.map(l=>l.join(".")).join("/"),q.bay.join("."),q.high.map(l=>l.join(".")).join("/"),q.bar,q.down,q.last].join("|");
  function fall(board,q,down) {
    const low=q.low.map(l=>[...l]),high=q.high.map(l=>[...l]),bay=[...q.bay];
    for (const i of [0,1]) {
      const k=bayAt(q.bar,i); if (k<0) continue;
      const all=[...low[i],...(bay[k]?[bay[k]]:[]),...high[i]],n=all.length;
      // One shaft holds `below` tiles, then one in the bar, then `above`.
      const under=down===0?Math.min(n,board.below):Math.max(0,n-board.above-1);
      const over=down===2?Math.min(n,board.above):Math.max(0,n-board.below-1);
      low[i]=all.slice(0,under); high[i]=all.slice(n-over); bay[k]=n>under+over?all[under]:0;
    }
    return {...q,low,high,bay,down,last:down};
  }
  function turn(board,q,way) {
    const down=(q.down+(way==="L"?1:3))%4;
    if (down===1 || down===3) return {...q,down,bar:down===1?0:1};
    return fall(board,q,down);
  }
  const home=board=>{
    const low=[0,1].map(i=>Array.from({length:board.below},(_,k)=>1+i*board.below+k)),n=2*board.below;
    return fall(board,{low,bay:[board.blanks?n+1:0,0],high:[[],[]],bar:1,down:0,last:0},0);
  };
  const solved=(board,q)=>q.down===0 && q.low.every((l,i)=>l.length===board.below && l.every((t,k)=>t===1+i*board.below+k));

  // ---- Every position, and the way home from each ------------------------
  const memo=new Map();
  function atlas(board) {
    const name=JSON.stringify(board); if (memo.has(name)) return memo.get(name);
    const ids=new Map(),list=[],to=[],from=[],add=q=>{ const k=code(q); let i=ids.get(k); if (i===undefined) { ids.set(k,i=list.length); list.push(q); from.push(-1); } return i; };
    add(home(board));
    for (let i=0;i<list.length;i++) to.push(["L","R"].map(w=>{ const n=list.length,j=add(turn(board,list[i],w)); if (j>=n) from[j]=i; return j; }));
    const back=list.map(()=>[]); to.forEach((t,i)=>t.forEach(j=>back[j].push(i)));
    const far=new Int32Array(list.length).fill(-1),line=[]; list.forEach((q,i)=>{ if (solved(board,q)) { far[i]=0; line.push(i); } });
    for (let k=0;k<line.length;k++) for (const j of back[line[k]]) if (far[j]<0) { far[j]=far[line[k]]+1; line.push(j); }
    const r={ids,list,to,from,far,stuck:list.length-line.length,most:Math.max(...far)}; memo.set(name,r); return r;
  }
  function solve(board,q) {
    const a=atlas(board); let i=a.ids.get(code(q)); if (i===undefined || a.far[i]<0) return null;
    const word=[]; while (a.far[i]) { const k=a.to[i].findIndex(j=>a.far[j]===a.far[i]-1); word.push("LR"[k]); i=a.to[i][k]; } return word;
  }
  // Turns that lead from the finished ring to this position.
  function scramble(board,q) {
    const a=atlas(board),word=[]; let i=a.ids.get(code(q));
    while (a.from[i]>=0) { const p=a.from[i]; word.push("LR"[a.to[p].indexOf(i)]); i=p; } return word.reverse();
  }
  const shuffled=(board,q)=>q.low.flat().filter((t,k)=>t!==1+k).length+(2*board.below-q.low.flat().length);

  // ---- The moving model --------------------------------------------------
  // The frame really turns. A part that stands d away from where it started
  // turns about the frame's middle when its own pivot is -d, followed by a shift d.
  const rotated=([x,y],k)=>[[x,y],[-y,x],[-x,-y],[y,-x]][(k%4+4)%4];
  function place(s,q) {
    const at={Bar:[(q.bar?1:-1)*s.P/2,s.mid]},h=s.h;
    for (const i of [0,1]) {
      const k=bayAt(q.bar,i),x=s.X[i],low=q.low[i],high=q.high[i],mid=k>=0&&q.bay[k]?[q.bay[k]]:[];
      if (q.last===0) {
        low.forEach((t,n)=>at[t]=[x,s.Y0+(n+.5)*h]);
        mid.forEach(t=>at[t]=[x,s.Y0+(low.length+.5)*h]);
        high.forEach((t,n)=>at[t]=[x,k>=0?s.Y0+(low.length+mid.length+n+.5)*h:s.mid+s.bar/2+(n+.5)*h]);
      } else {
        high.forEach((t,n)=>at[t]=[x,s.Y3-(high.length-n-.5)*h]);
        mid.forEach(t=>at[t]=[x,s.Y3-(high.length+.5)*h]);
        low.forEach((t,n)=>at[t]=[x,k>=0?s.Y3-(high.length+mid.length+low.length-n-.5)*h:s.mid-s.bar/2-(low.length-n-.5)*h]);
      }
    }
    if (q.bar===0 && q.bay[0]) at[q.bay[0]]=[-1.5*s.P,s.mid+(q.last===0?-1:1)*(s.row-h)/2];
    return at;
  }
  // On its side nothing pulls a tile along its shaft, and the cut corners push
  // it clear of the sliding bar. The model puts each tile where it has to be.
  function cleared(s,q,at) {
    const out={...at},h=s.h,gap=.05;
    for (const i of [0,1]) {
      let y=s.Y1-h/2-gap; [...q.low[i]].reverse().forEach(t=>{ out[t]=[at[t][0],Math.min(at[t][1],y)]; y=out[t][1]-h; });
      y=s.Y2+h/2+gap; q.high[i].forEach(t=>{ out[t]=[at[t][0],Math.max(at[t][1],y)]; y=out[t][1]+h; });
    }
    for (const t of q.bay) if (t) out[t]=[at[t][0],s.mid];
    return out;
  }
  function rigOf(board,s,start,names,solution) {
    const first=place(s,start),every=Object.keys(names),sub=(a,b)=>[a[0]-b[0],a[1]-b[1]];
    const resting=q=>q.down%2?cleared(s,q,place(s,q)):place(s,q);
    // Pose of a part standing at p in the frame, with k quarter turns to the left.
    const pose=(t,p,k)=>{ const d=sub(p,first[t]); return {rotate:k*Math.PI/2,pivot:[-d[0],-d[1],0],dx:d[0],dy:d[1]}; };
    const shell=k=>({Back:{rotate:k*Math.PI/2,pivot:[0,0,0]},Front:{rotate:k*Math.PI/2,pivot:[0,0,0]}});
    const all=(at,k)=>({...shell(k),...Object.fromEntries(every.map(t=>[names[t],pose(t,at[t],k)]))});
    // A slide with the frame held still: same pivot, shifted along the page.
    const slid=(t,p,to,k)=>{ const b=pose(t,p,k),[x,y]=rotated(sub(to,p),k); return {...b,dx:b.dx+x,dy:b.dy+y}; };
    const word={L:"left",R:"right"};
    function moves(q) {
      return ["L","R"].map(way=>{
        const to=turn(board,q,way),k=q.down,k1=k+(way==="L"?1:-1),a=resting(q);
        const path=[all(a,k),all(a,k1)],now={...a},shift=(list)=>{ const leg={}; for (const [t,p] of list) { if (Math.hypot(...sub(p,now[t]))<1e-9) continue; now[t]=p; leg[names[t]]=slid(t,a[t],p,k1); } if (Object.keys(leg).length) path.push(leg); };
        let say;
        if (to.down%2) {
          const wide=cleared(s,q,a); shift(every.filter(t=>t!=="Bar").map(t=>[t,wide[t]]));
          const over=(to.bar-q.bar)*s.P,riders=["Bar",...q.bay.filter(Boolean)];
          shift(riders.map(t=>[t,[now[t][0]+over,now[t][1]]]));
          const n=q.bay.filter(Boolean).length;
          say="A quarter turn to the "+word[way]+". "+(over?"The bar slides over"+(n?" and carries "+(n>1?"two tiles":"one tile")+".":", empty."):"The bar stays put.");
        } else {
          const b=place(s,to),up=to.down===2?-1:1; let most=0;
          const order=[0,1].map(i=>every.filter(t=>t!=="Bar" && Math.abs(b[t][0]-s.X[i])<1).sort((x,y)=>up*(b[x][1]-b[y][1])));
          const aside=every.filter(t=>t!=="Bar" && !order.flat().includes(t)); if (aside.length) order.push(aside);
          for (let n=0;n<Math.max(...order.map(o=>o.length));n++) shift(order.filter(o=>o[n]).map(o=>[o[n],b[o[n]]]));
          for (const t of every) if (Math.hypot(...sub(b[t],a[t]))>6) most++;
          say="A quarter turn to the "+word[way]+". "+(most?(most>1?most+" tiles fall":"One tile falls"):"Nothing falls")+(to.down?", with the frame on its head.":", with the frame on its foot.");
        }
        return {id:way,to,path,say};
      });
    }
    function blocked(q) {
      const k=q.down,at=resting(q),full=all(at,k),list=[],far=s.h*.5;
      const push=(id,t,by,dz=0,from=at[t],extra={})=>{ const here=pose(t,from,k),[x,y]=rotated(by,k); list.push({id,path:[{...full,...extra,[names[t]]:here},{[names[t]]:{...here,dx:here.dx+x,dy:here.dy+y,dz}}]}); };
      push(q.bar?"bar past its right stop":"bar past its left stop","Bar",[q.bar?far:-far,0]);
      push("bar up out of its track","Bar",[0,far]); push("bar out through the front","Bar",[0,0],far);
      for (const t of every) if (t!=="Bar") {
        push(names[t]+" out through the front",t,[0,0],far); push(names[t]+" through the back",t,[0,0],-far);
        if (!q.bay.includes(+t)) { push(names[t]+" across to the left",t,[-far,0]); push(names[t]+" across to the right",t,[far,0]); }
      }
      // The solid block shuts the right shaft.
      if (q.bar===0) { const a=q.high[1][0],b=q.low[1].at(-1); if (a) push(names[a]+" down through the block",a,[0,-s.h]); if (b) push(names[b]+" up through the block",b,[0,s.Y1+s.h-at[b][1]]); if (q.bay[0]) push(names[q.bay[0]]+" down out of the side bay",q.bay[0],[0,-s.h]); }
      // A tile half-way across the edge locks the bar, and a bar half-way shuts both shafts.
      for (const i of [0,1]) {
        const b=bayAt(q.bar,i),t=b>=0?q.bay[b]:0; if (!t || q.low[i].length>=board.below) continue;
        push("bar with "+names[t]+" half in","Bar",[(q.bar?-1:1)*s.P,0],0,at.Bar,{[names[t]]:pose(t,[s.X[i],s.Y1],k)});
      }
      for (const i of [0,1]) for (const t of q.high[i]) if (q.high[i][0]===t) push(names[t]+" past a bar left half-way",t,[0,-s.h],0,[s.X[i],s.Y2+s.h/2+.05],{Bar:pose("Bar",[0,s.mid],k),...Object.fromEntries(q.bay.filter(Boolean).map(b=>[names[b],pose(b,[at[b][0]+(q.bar?-1:1)*s.P/2,s.mid],k)]))});
      return list;
    }
    return {start,solution,won:q=>solved(board,q),pose:q=>all(resting(q),q.down),moves,blocked,press:{"Front|Back":.3},show:{}};
  }

  // ---- Levels ------------------------------------------------------------
  const boards=[{below:2,above:1,blanks:0},{below:2,above:1,blanks:0},{below:2,above:1,blanks:1},{below:3,above:1,blanks:0}];
  const range=[[.2,.4],[.6,1],[.6,1],[.65,1]];
  const spell=w=>{ const out=[]; for (let i=0;i<w.length;i+=4) out.push(w.slice(i,i+4).join("")); return out.join(" "); };
  const part=(name,mesh,color)=>{ const b=PuzzleGeometry.bounds(mesh.v); return PuzzleGeometry.part(name,mesh,color,b.size.map((w,i)=>b.lo[i]+w/2)); };
  const moved=(m,[x,y])=>({v:m.v.map(([a,b,c])=>[a+x,b+y,c]),f:m.f});

  engines.tumble={
    title:"Tumble",subtitle:"Make the ring whole",
    fields:[["level","Board",0,3]],
    printFields:[["tile","Tile size (mm)",16,20,1],["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:(level,size)=>({level,tile:[16,18,20][size],clearance:.35}),
    build(p,level,seed) {
      const board=boards[p.level],a=atlas(board),rand=random(seed),[lo,hi]=range[p.level];
      // Start standing on the foot, every picture tile out of place where possible.
      const pool=a.list.map((q,i)=>i).filter(i=>a.list[i].down===0 && a.far[i]>=lo*a.most && a.far[i]<=hi*a.most);
      const messy=pool.filter(i=>shuffled(board,a.list[i])>=2*board.below-(p.level?1:2)),pick=(messy.length>20?messy:pool);
      const start=a.list[pick[rand(pick.length)]],solution=solve(board,start),setup=scramble(board,start);
      const M=globalThis.TumbleMesh,s=M.sizes({tile:p.tile,below:board.below,clearance:p.clearance}),n=2*board.below;
      const at=place(s,start),names={Bar:"Bar"},label=board.below===2?["Lower","Upper"]:["Lower","Middle","Upper"];
      for (let t=1;t<=n;t++) names[t]=label[(t-1)%board.below]+" "+(t>board.below?"right":"left"); if (board.blanks) names[n+1]="Blank";
      const parts=[part("Back",M.back(s),dark),part("Bar",moved(M.bar(s),at.Bar),colors[0]),
        ...Object.keys(names).filter(t=>t!=="Bar").map(t=>part(names[t],moved(M.tile(s,t<=n?[t>board.below?1:0,(t-1)%board.below]:null),at[t]),t<=n?colors[3]:colors[5])),
        part("Front",M.front(s),colors[1])];
      const rig=rigOf(board,s,start,names,solution); let end=start; for (const w of solution) end=turn(board,end,w);
      rig.show={start:rig.pose(start),win:rig.pose(end)};
      const count=board.blanks?n+" ring tiles and a blank":n+" ring tiles";
      const startText="Stand the frame on its foot, with the tiles as drawn. Play it only by turning it.";
      const winText="The frame stands on its foot and the ring is unbroken.";
      return {layout:{board,start,solution:solution.join("")},parts,rig,
        walkthrough:PuzzleRig.walkthrough(parts,rig,{start:"The ring is broken. Turn the frame a quarter at a time.",end:"The ring is whole."}),
        path:solution,startText,winText,
        setupText:"Start from the finished ring, standing on its foot. Make these quarter turns, L to the left and R to the right: "+spell(setup)+".",
        metric:[solution.length,"quarter turns"],secondary:[board.blanks?n+1:n,"tiles"],
        difficulty:{metric:"quarter turns",value:solution.length,unit:"quarter turns"},
        difficultyNote:"The shortest way home from this start. The worst position of this board needs "+a.most+".",
        rules:"Turn the frame by quarter turns, left or right. On its side the bar slides down to that side and takes along whatever sits in its two bays. On its foot or on its head the tiles fall down their shafts. Only the bar moves a tile to the other shaft. Finish on the foot with the ring whole.",
        print:"Print every part flat as laid out, without supports. Lay the back down, drop in the bar with its plate underneath, then the "+count+". Press the front on to the six pegs. No glue.",
        solution:"Quarter turns, L left and R right: "+spell(solution)+".",reusable:true,metrics:{positions:a.list.length,worst:a.most,setup}};
    },
    page:{
      note:"Print it once. Every seed of the same board is a new set of turns to mix it up with.",
      steps:()=>["Hold the frame upright and give it a quarter turn, left or right.","On its side, the bar slides and carries the tiles in its bays.","On its foot or its head, the tiles fall down their shafts.","Win when it stands on its foot and the ring is whole."],
      info:r=>r.secondary[0]+" tiles · "+r.metric[0]+" quarter turns",
      kit:()=>"Nothing. Make the ring whole, then follow the new mixing turns."
    }
  };
  globalThis.Tumble={boards,turn,home,solved,atlas,solve,scramble,place,cleared,code,spell};
})();
