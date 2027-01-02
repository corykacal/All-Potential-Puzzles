// Deadlock. Two flat plates stuck through each other at right angles.
// Rule: where the plates cross, one column of each stands on the same line.
// Solid must meet gap in every row of that line. A slide moves one plate along
// one of three directions. Out of the grid on any side, the plates are apart.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab, N=9, mid=4;
  const range=n=>Array.from({length:n},(_,i)=>i);
  // name, outline of A, outline of B, rows of A and B from the top.
  const library=[
    {a:"heart",b:"heart",
     A:[".###.###.","#########","##.....##","###.#####","###..#.##",".###.###.","..#..##..","....##...","....#...."],
     B:[".###..##.","####.##..","######..#","#.###..##","####..###",".##..###.","..#####..","...###...","....#...."]},
    {a:"sun",b:"moon",
     A:["..#...#..",".###.###.","###..####",".##..#.#.","###.#####",".##....#.","####.####",".#######.","..#.#.#.."],
     B:["..#####..",".######..","###.###..","###..#...","####.#...","###..#...","#######..",".##..##..","..#..##.."]},
    {a:"cat",b:"fish",
     A:["##.....##","##......#","######.##","##.##..##","##.##..##","##..#####","###..####",".###..##.","..#####.."],
     B:[".........","..####..#",".##..####","###.#####","###.##.##","##...#.##",".#...####","...###..#","........."]}
  ];

  // ---- rule --------------------------------------------------------------
  // turn: quarter turns of a plate before crossing, 0 to 3, to the left.
  // columns(rows,turn)[q] is a bit mask over the crossing line, top bit 0.
  function columns(rows,turn) {
    const at=(x,y)=>rows[y][x]==="#", k=N-1;
    const from=[(q,w)=>at(q,w),(q,w)=>at(k-w,q),(q,w)=>at(k-q,k-w),(q,w)=>at(w,k-q)][turn];
    return range(N).map(q=>range(N).reduce((m,w)=>m|(from(q,w)?1<<w:0),0));
  }
  // State [q,r,s]: column q of A stands on column r of B, and A is s rows up.
  const key=([q,r,s])=>((q+1)*(N+2)+r+1)*(2*N+1)+s+N;
  const out=([q,r,s])=>q<0||q>=N||r<0||r>=N||Math.abs(s)>=N;
  const inside=([q,r,s])=>q>=-1&&q<=N&&r>=-1&&r<=N&&Math.abs(s)<=N;
  const ways=[[0,-1],[0,1],[1,-1],[1,1],[2,-1],[2,1]];
  function lock(pair,turnA,turnB) {
    const A=columns(pair.A,turnA),B=columns(pair.B,turnB);
    const free=s=>out(s) || !(A[s[0]]&(s[2]>=0?B[s[1]]<<s[2]:B[s[1]]>>-s[2]));
    return {A,B,free,turnA,turnB,pair};
  }
  const shifted=(s,[axis,d],n=1)=>{ const t=s.slice(); t[axis]+=d*n; return t; };
  // Every place a slide can reach, nearest first. Ends outside or at a stop.
  function slide(L,s,way) {
    const list=[];
    for (let t=shifted(s,way);inside(t)&&L.free(t);t=shifted(t,way)) { list.push(t); if (out(t)) break; }
    return list;
  }
  // Fewest slides to freedom from every reachable state.
  function distances(L) {
    const D=new Map(),queue=[];
    for (const q of range(N+2)) for (const r of range(N+2)) for (const s of range(2*N+1)) {
      const t=[q-1,r-1,s-N]; if (out(t)) { D.set(key(t),0); queue.push(t); }
    }
    for (const s of queue) for (const w of ways) for (let t=shifted(s,w);inside(t)&&L.free(t);t=shifted(t,w))
      if (!D.has(key(t))) { D.set(key(t),D.get(key(s))+1); queue.push(t); }
    return {D,order:queue};
  }
  const open=(L,s,axis)=>ways.some(w=>w[0]!==axis && L.free(shifted(s,w)));
  // Stops that matter: the end of a slide, and places where another way opens.
  const stops=(L,s,w)=>{ const list=slide(L,s,w); return list.filter((t,i)=>i===list.length-1 || open(L,t,w[0])); };
  function solve(L,start,D=distances(L).D) {
    const path=[]; let s=start,last=-1;
    if (!D.has(key(s))) return null;
    while (D.get(key(s))>0) {
      const next=ways.flatMap(w=>slide(L,s,w).map(t=>({w,t}))).filter(e=>D.get(key(e.t))===D.get(key(s))-1);
      const pick=next.find(e=>e.w[0]!==last)||next[0]; path.push(pick); last=pick.w[0]; s=pick.t;
    }
    return path;
  }
  // ---- locks of one pair ---------------------------------------------------
  // Turning a plate over only mirrors the lock, so eight crossings differ.
  const crossings=[[0,0],[0,2],[0,1],[0,3],[1,0],[1,2],[1,1],[1,3]];
  function locks(pair) {
    return crossings.map(([a,b])=>{
      const L=lock(pair,a,b),{D,order}=distances(L); let deep=0;
      for (const s of order) deep=Math.max(deep,D.get(key(s)));
      const starts=order.filter(s=>D.get(key(s))===deep);
      const off=s=>Math.abs(s[0]-mid)+Math.abs(s[1]-mid)+Math.abs(s[2]);
      starts.sort((x,y)=>off(x)-off(y));
      return {L,D,deep,start:starts[0],places:order.filter(s=>D.get(key(s))>0).length};
    });
  }
  // ---- the page ------------------------------------------------------------
  const words=[["left","right"],["toward you","away from you"],["up","down"]];
  const colours=["Red","Blue"];
  // Rotation that stands a flat plate upright, as one turn about one line.
  function axisAngle(m) {
    const t=m[0]+m[4]+m[8],angle=Math.acos(Math.max(-1,Math.min(1,(t-1)/2)));
    if (angle<1e-9) return {rotate:0,axis:[0,0,1]};
    if (Math.PI-angle<1e-6) { const x=Math.sqrt(Math.max(0,(m[0]+1)/2)),y=Math.sqrt(Math.max(0,(m[4]+1)/2)),z=Math.sqrt(Math.max(0,(m[8]+1)/2));
      return {rotate:Math.PI,axis:[x,x>1e-6?m[1]/2/x:y,x>1e-6?m[2]/2/x:y>1e-6?m[5]/2/y:z]}; }
    const k=2*Math.sin(angle); return {rotate:angle,axis:[(m[7]-m[5])/k,(m[2]-m[6])/k,(m[3]-m[1])/k]};
  }
  const times=(a,b)=>range(9).map(i=>range(3).reduce((s,k)=>s+a[3*Math.floor(i/3)+k]*b[3*k+i%3],0));
  const quarter=n=>{ const c=[1,0,-1,0][n],s=[0,1,0,-1][n]; return [c,-s,0,s,c,0,0,0,1]; };
  const standA=[1,0,0,0,0,-1,0,1,0], standB=[0,0,1,1,0,0,0,1,0];
  function build(p,level,seed) {
    const all=library.flatMap((pair,i)=>locks(pair).map((l,k)=>({...l,i,k})));
    const want=all.filter(l=>l.deep>=p.minimum && l.deep<=p.minimum+[2,3,4,40][level]);
    if (!want.length) throw Error("No lock that long. Ask for fewer slides.");
    const pick=want[random(seed)(want.length)],{L,D,start,deep}=pick,pair=library[pick.i],gap=p.clearance;
    const parts=[],M=globalThis.DeadlockMesh,pitch=M.pitch;
    for (const [name,rows,outline,color] of [["Red "+pair.a,pair.A,pair.a,PuzzleLab.colors[3]],["Blue "+pair.b,pair.B,pair.b,PuzzleLab.colors[1]]]) {
      const mesh=M.plate(rows,outline,gap),b=PuzzleGeometry.bounds(mesh.v);
      parts.push(PuzzleGeometry.part(name,mesh,color,[(b.lo[0]+b.hi[0])/2,(b.lo[1]+b.hi[1])/2,0]));
    }
    const [nameA,nameB]=parts.map(p=>p.name),turnA=axisAngle(times(standA,quarter(L.turnA))),turnB=axisAngle(times(standB,quarter(L.turnB)));
    // Blue stands still. Red does the moving. Outside, it goes on until clear.
    const far=s=>s.map((x,i)=>i<2?(x<0?x-1.5:x>=N?x+1.5:x):x<=-N?x-1:x>=N?x+1:x);
    const place=s=>{ const [q,r,u]=out(s)?far(s):s; return {...turnA,pivot:[0,0,0],dx:-(q-mid)*pitch,dy:(r-mid)*pitch,dz:u*pitch}; };
    const still={...turnB,pivot:[0,0,0]},say=(w,n,t)=>"Slide Red "+words[w[0]][w[1]>0^(w[0]>0)?0:1].replace("","")+(out(t)?" and off.":" "+n+(n>1?" cells.":" cell."));
    const text=(w,n,t)=>{ const d=[["right","left"],["toward you","away from you"],["down","up"]][w[0]][w[1]>0?1:0]; return "Slide Red "+d+(out(t)?", and it is free.":" by "+n+(n>1?" cells.":" cell.")); };
    const name=(w,n)=>"qrs"[w[0]]+(w[1]>0?"+":"-")+n;
    const size=(s,t)=>Math.abs(t[0]-s[0])+Math.abs(t[1]-s[1])+Math.abs(t[2]-s[2]);
    const rig={start,won:out,
      pose:s=>({[nameA]:place(s),[nameB]:still}),
      moves:s=>out(s)?[]:ways.flatMap(w=>stops(L,s,w).map(t=>({id:name(w,size(s,t)),to:t,say:text(w,size(s,t),t),path:[{},{[nameA]:place(t)}]}))),
      blocked:s=>{
        if (out(s)) return [];
        const list=[];
        for (const w of ways) { const run=slide(L,s,w),end=run.at(-1)||s; if (out(end)) continue; list.push({id:name(w,run.length+1),path:[{},{[nameA]:place(shifted(end,w))}]}); }
        return list;
      }};
    const route=solve(L,start,D); rig.solution=[]; { let s=start; for (const e of route) { const n=size(s,e.t); let m=rig.moves(s).find(m=>key(m.to)===key(e.t)); rig.solution.push(m?m.id:name(e.w,n)); s=e.t; } }
    rig.show={start:rig.pose(start),win:{[nameA]:{...place(start),dx:-pitch*6,dy:0,dz:0},[nameB]:{...still,dx:pitch*4}}};
    const before=route.length>1?route.at(-2).t:start;
    rig.built=()=>parts.map(p=>PuzzleRig.posed(p,rig.pose(before)[p.name]));
    const walkthrough=PuzzleRig.walkthrough(parts,rig,{start:"Two plates, stuck through each other. Get them apart.",end:"They are apart."});
    const steps=walkthrough.slice(1).map((w,i)=>(i+1)+". "+w.caption);
    return {layout:{pair:pick.i,crossing:pick.k,start},parts,rig,walkthrough,path:rig.solution,
      startText:"Two plates, stuck through each other.",winText:"Two plates, apart.",setupText:"Put the plates together by reading the solution from the last line to the first.",
      metric:[deep,"slides"],secondary:[pick.places,"positions"],difficulty:{metric:"slides",value:deep,unit:"slides"},
      difficultyNote:"The fewest straight slides from the start until the plates are apart.",
      rules:"Slide the plates against each other. Never bend or force them. You win when they are apart.",
      print:"Print both plates flat.",solution:steps.join("\n"),reusable:true};
  }
  engines.deadlock={
    title:"Deadlock",subtitle:"Get the plates apart",
    fields:[["minimum","Fewest slides",4,20]],
    printFields:[["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:level=>({minimum:[4,7,10,13][level],clearance:.35}),
    build,
    page:{note:"Two plates are stuck through each other. Each one is the other's keyhole.",
      steps:r=>["Two plates are stuck through each other.","Slide one plate along the other. When it stops, try another way.","Nothing bends and nothing needs force.","You win when they come apart in your hands."],
      info:r=>"2 plates · "+r.metric[0]+" slides",
      kit:r=>"Two plates. A pair holds eight locks, so a new seed may need no printing."}
  };
  globalThis.Deadlock={N,columns,lock,key,out,ways,shifted,slide,stops,distances,solve,locks,crossings,library,axisAngle};
  if (typeof module==="object" && module.exports) module.exports=globalThis.Deadlock;
})();
