// Caged Bird. A cage on three posts holds a duck. Lift the cage off.
//
// Each post carries a maze of level and upright grooves. The cage has one finger
// in every maze. It rises or falls only if all three fingers stand in an upright
// groove, and a post turns only if its own finger stands in a level groove. All
// three fingers are always at one height. That is the shared height law of
// research/travel/height_bounds.md, and the mountain climbers' problem in plastic.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab,range=n=>Array.from({length:n},(_,i)=>i),N=3;
  // A maze is {headings,levels,h,v}. h[k*A+a] = 1: at level k the groove runs from
  // heading a to a+1. v[k*A+a] = 1: at heading a it runs from level k to k+1. The
  // last row of v leads off the top.
  const wrap=(x,n)=>(x%n+n)%n;

  // ---- solver ------------------------------------------------------------
  // A place is {z,a:[a,b,c]}. One move turns one post any distance one way, or
  // lifts or lowers the cage any distance. Level `levels` means off the top.
  const code=(L,z,a)=>a.reduce((s,x)=>s*L.headings+x,z);
  function turns(L,z,a,i) {
    const A=L.headings,h=L.posts[i].h,out=[];
    for (const e of [1,-1]) for (let n=1,b=a[i];n<A;n++) {
      if (!h[z*A+(e>0?b:wrap(b-1,A))]) break;
      b=wrap(b+e,A); out.push({i,e,n,z,a:a.map((x,j)=>j===i?b:x)});
    }
    return out;
  }
  function lifts(L,z,a) {
    const A=L.headings,Z=L.levels,ok=k=>L.posts.every((p,i)=>p.v[k*A+a[i]]),out=[];
    for (let y=z,n=1;y<Z && ok(y);n++) { y++; out.push({i:-1,e:1,n,z:y,a}); }
    for (let y=z,n=1;y>0 && ok(y-1);n++) { y--; out.push({i:-1,e:-1,n,z:y,a}); }
    return out;
  }
  const steps=(L,z,a)=>[...lifts(L,z,a),...range(N).flatMap(i=>turns(L,z,a,i))];
  function solve(L,from={z:0,a:[0,0,0]}) {
    const seen=new Map([[code(L,from.z,from.a),null]]),list=[from]; let goal=null;
    for (let q=0;q<list.length && !goal;q++) for (const m of steps(L,list[q].z,list[q].a)) {
      const k=code(L,m.z,m.a); if (m.z===L.levels) { goal={...m,back:list[q]}; break; }
      if (seen.has(k)) continue; const s={z:m.z,a:m.a,m,back:list[q]}; seen.set(k,s); list.push(s);
    }
    if (!goal) return null;
    const route=[]; for (let s=goal;s;s=s.back) route.unshift(s);
    return {moves:route.length-1,route};
  }

  // ---- rig ---------------------------------------------------------------
  function rigOf(L) {
    const M=BirdCageMesh,D=M.D,A=L.headings,Z=L.levels,turn=2*Math.PI/A,names=M.names,tag="LRB";
    const at=(i,k)=>{ const q={rotate:-k*turn,pivot:[...M.post(i),0]}; return {[names[i]]:q,[names[i].replace("post","cap")]:q}; };
    const lift=z=>({Cage:{dz:z*D.pitch}}),off=M.height(Z)+14;
    const pose=s=>({...Object.assign({},...range(N).map(i=>at(i,s.a[i]))),Cage:s.out?false:{dz:s.z*D.pitch}});
    const moves=s=>s.out?[]:steps(L,s.z,s.a).map(m=>m.i<0?
      {id:(m.e>0?"U":"D")+m.n,to:m.z===Z?{z:Z,a:s.a,out:true}:{z:m.z,a:s.a,out:false},path:m.z===Z?[{},{Cage:{dz:off}},{Cage:false}]:[{},lift(m.z)],
        say:m.z===Z?"Lift the cage right off.":(m.e>0?"Lift":"Lower")+" the cage "+(m.n===1?"one level.":m.n+" levels.")}:
      {id:tag[m.i]+(m.e>0?"+":"-")+m.n,to:{z:s.z,a:m.a,out:false},path:[{},at(m.i,s.a[m.i]+m.e*m.n)],
        say:"Turn the "+names[m.i].toLowerCase()+" "+(m.n===1?"one step":m.n+" steps")+(m.e>0?" to the right.":" to the left.")});
    function blocked(s) {
      if (s.out) return [];
      const out=[],push=(id,...path)=>out.push({id,path}),h=s.z*D.pitch,can=new Set(steps(L,s.z,s.a).filter(m=>m.n===1).map(m=>m.i+":"+m.e));
      for (const i of range(N)) for (const e of [1,-1]) if (!can.has(i+":"+e)) push("turn "+names[i]+" "+e,{},at(i,s.a[i]+e));
      if (!can.has("-1:1")) push("lift one level",{},lift(s.z+1));
      if (!can.has("-1:-1")) push("lower one level",{},lift(s.z-1));
      // Half a move, then another.
      if (can.has("-1:1") && s.z<Z-1) for (const i of range(N)) for (const e of [1,-1]) push("lift half way, turn "+names[i]+" "+e,lift(s.z+.5),at(i,s.a[i]+e));
      for (const i of range(N)) for (const e of [1,-1]) if (can.has(i+":"+e)) for (const d of [1,-1]) push("turn "+names[i]+" half way "+e+", then "+(d>0?"lift":"lower"),at(i,s.a[i]+e/2),lift(s.z+d));
      // Pull things out, tip the cage, squeeze the duck through the bars.
      for (const i of range(N)) push("pull out the "+names[i],{},Object.fromEntries(Object.entries(at(i,s.a[i])).map(([n,p])=>[n,{...p,dz:60}])));
      for (const [x,y] of [[1,0],[-1,0],[0,1],[0,-1]]) { push("cage sideways "+x+y,{},{Cage:{dz:h,dx:12*x,dy:12*y}}); push("duck through the bars "+x+y,{},{Duck:{dx:70*x,dy:70*y},Beak:{dx:70*x,dy:70*y}}); }
      for (const d of [1,-1]) { push("twist the cage "+d,{},{Cage:{dz:h,rotate:.4*d,pivot:[0,0,0]}}); for (const axis of [[1,0,0],[0,1,0]]) push("tip the cage "+axis+d,{},{Cage:{dz:h,rotate:.3*d,axis,pivot:[0,0,M.top+10]}}); }
      if (s.z<Z-1) push("duck up through the cage",{},{Duck:{dz:160},Beak:{dz:160}});
      return out;
    }
    return {start:{z:0,a:[0,0,0],out:false},pose,moves,blocked,won:s=>s.out};
  }
  const idOf=m=>m.i<0?(m.e>0?"U":"D")+m.n:"LRB"[m.i]+(m.e>0?"+":"-")+m.n;

  // ---- parts -------------------------------------------------------------
  const white="#e4e0d6",colors=PuzzleLab.colors;
  function parts(L,c) {
    const M=BirdCageMesh,D=M.D,G=PuzzleGeometry,A=L.headings,out=[];
    // A mesh drawn about its own origin, put at `o`. An inverted one turns over its x axis.
    const put=(name,mesh,color,o,over=false,turn=0)=>{ const {lo,size}=G.bounds(mesh.v),m=lo.map((x,i)=>x+size[i]/2),k=Math.cos(turn),s=Math.sin(turn); if (over) { m[1]=-m[1]; m[2]=-m[2]; } out.push(G.part(name,mesh,color,[o[0]+m[0]*k-m[1]*s,o[1]+m[0]*s+m[1]*k,o[2]+m[2]],turn,over)); };
    put("Base",M.base(c),white,[0,0,M.top],true);
    put("Pond",M.nest(),colors[5],[0,0,M.top+2.4],true);
    for (const i of range(N)) {
      const [x,y]=M.post(i),H=M.height(L.levels),maze={headings:A,levels:L.levels,...L.posts[i]};
      put(M.names[i],M.carved(maze,c,M.at[i]),colors[1],[x,y,M.top+H],true);
      put(M.names[i].replace("post","cap"),M.cap(),white,[x,y,D.base.cup-D.cap.play-D.cap.thick]);
    }
    const face=-1.25,b=D.beak;
    put("Duck",M.duck(),colors[0],[0,0,M.top+2.4],false,face);
    put("Beak",M.beak(),"#e8743b",[b.x*Math.cos(face),b.x*Math.sin(face),M.top+2.4+b.z-b.thick/2],false,face);
    put("Cage",M.cage(c),colors[3],[0,0,M.top]);
    return out;
  }

  // ---- mazes -------------------------------------------------------------
  // Found by a long search, then thinned: every groove that could be filled in
  // without making the way out shorter, or the choices on it fewer, was filled in.
  // One line per set: for each post the level grooves and the upright ones.
  const sizes=[{headings:4,levels:4,minimum:8},{headings:4,levels:5,minimum:14},{headings:5,levels:5,minimum:22},{headings:5,levels:6,minimum:34}];
  const bases=[
    ["0000000000010001 1000100010000001 0000000000000111 1000100010000010 0000000000101100 1000100010110001",
      "0100100000000000 1110001000100010 1001000000000000 0001000100010001 1110000000000010 0010001000100001",
      "0100100000000100 1110001000100100 1100000000000000 0110001000100010 1001000100000000 1000100010001000",
      "0000000000000011 1000100010000010 0000000000001101 1000100010001000 0000000101000010 1000000101110100",
      "0000010010000000 1000111000100010 0000110000000000 1000100010001000 0000011100000001 1000000100011000"],
    ["00110000000000110000 10001000100000100010 00000000010010000011 11001110111000101000 10100001000001110000 10110010001000010001"],
    ["1010001001000100110010000 0111010011100001101000010 1000010011000000000011101 0100000001000010100100010 1000110110000000001000000 0100100010000100001100001",
      "1001001101000000101000101 0101110000100001111101000 1000110001000000000000010 0000100001000010000100001 1011101100000000100010000 0100000100001000100010000",
      "0101100100100001000000000 0111001010100001000010000 0000110111111000001100001 1000010000000100000110000 1000000001100001001001100 0100011001000011101010000",
      "0110010000000001000001001 1110000100001001110000001 1001100000100001110100100 0100001001100000001000010 1000100000000011001000010 0100001000110010101000001",
      "1000100010011000000110000 0100001011000011000010000 0111111000000000100000000 0010000100001000100001000 0110101010000110010010000 0101100100101101000001000"],
    ["000010111100000000001000010000 100000100001000010000100010000 001101000001000000001101000101 101011110100101000011011000001 001010101000010011001000111001 001110100001011000011000010000",
      "001110000001001101001000101100 000100001011111000010100000010 100010100011000100010101010100 010000010010000000010111010000 011000001110001001100010000000 110100100000001001000001000010",
      "000001010001010001000011000111 100000111000010000100001010000 001010101001110000001001001001 001110100001010000101100100100 000000001101010101101000011000 100000001001101100000100000100",
      "000010001000011011000001000000 000010000100010000100000100001 000111000001011111000000000001 000011100100100100001000000001 110100000001001001010000000000 010110101101111100001000010000",
      "010100010101100000101100000101 111110100000010000011010100100 000001101100000100001000010001 100000100001000010000100010000 000000101100000101000001100010 100000111001110111000011000001"]
  ];
  const read=(size,text)=>{ const w=text.split(" ").map(s=>[...s].map(Number)); return {headings:size.headings,levels:size.levels,posts:range(N).map(i=>({h:w[2*i],v:w[2*i+1]}))}; };
  // The same maze seen in a mirror. Heading 0 stays where it is.
  const mirror=(p,A)=>({h:p.h.map((_,j)=>p.h[j-j%A+wrap(-1-j%A,A)]),v:p.v.map((_,j)=>p.v[j-j%A+wrap(-(j%A),A)])});
  const grooves=L=>L.posts.reduce((s,p)=>s+[...p.h,...p.v].reduce((a,b)=>a+b,0),0);
  // A seed picks a set, swaps the posts, mirrors some, and then moves grooves one
  // at a time as long as the shortest way stays as long and no groove is added.
  function make(level,minimum,seed) {
    const rand=random(seed),size=sizes[level],list=bases[level],all=list.map(t=>read(size,t)).map(L=>({L,n:solve(L).moves})).filter(q=>q.n>=minimum);
    if (!all.length) throw Error("The longest way out at this level takes "+Math.max(...list.map(t=>solve(read(size,t)).moves))+" moves. Ask for fewer, or choose a harder level.");
    let {L,n}=all[rand(all.length)]; const A=L.headings,order=range(N); for (let i=N-1;i>0;i--) { const j=rand(i+1); [order[i],order[j]]=[order[j],order[i]]; }
    L={...L,posts:order.map(i=>rand(2)?mirror(L.posts[i],A):L.posts[i])};
    const most=grooves(L),top=Math.max(n,minimum)+3; let wide=survey(L);
    for (let t=0;t<60;t++) {
      const next={...L,posts:L.posts.map(p=>({h:p.h.slice(),v:p.v.slice()}))},p=next.posts[rand(N)],g=rand(2)?p.h:p.v.slice(0,-A),full=g===p.h?p.h:p.v;
      const from=rand(g.length),to=rand(g.length); if (!full[from] || full[to]) continue;
      full[from]=0; full[to]=1; const r=solve(next); if (!r || r.moves<minimum || r.moves>top) continue;
      const q=survey(next); if (q.ways<wide.ways-.05 || q.places<.8*wide.places) continue;
      L=next; wide=q;
    }
    return L;
  }
  // All places that can be reached, and the average number of moves in one.
  function survey(L) {
    const seen=new Set([code(L,0,[0,0,0])]),list=[{z:0,a:[0,0,0]}]; let ways=0;
    for (const s of list) for (const m of steps(L,s.z,s.a)) { ways++; if (m.z===L.levels) continue; const k=code(L,m.z,m.a); if (!seen.has(k)) { seen.add(k); list.push(m); } }
    return {places:list.length,ways:ways/list.length};
  }

  engines.birdcage={
    title:"Caged Bird",
    subtitle:"Lift the cage off",
    fields:[["minimum","Fewest moves to ask for",4,60]],
    printFields:[["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:level=>({minimum:sizes[level].minimum,clearance:.35}),
    build(p,level,seed) {
      const L=make(level,p.minimum,seed),best=solve(L),c=p.clearance,M=BirdCageMesh,about=survey(L);
      const list=parts(L,c),rig=rigOf(L);
      rig.solution=best.route.slice(1).map(s=>idOf(s.m||s));
      rig.press={}; for (const n of M.names) rig.press[n+"|"+n.replace("post","cap")]=.3;
      rig.press["Base|Pond"]=.3; rig.press["Duck|Beak"]=.3; rig.together=[["Duck","Beak"]];
      rig.show={start:rig.pose(rig.start),win:{...rig.pose({...rig.start,a:best.route.at(-1).a}),Cage:{dx:132,dy:-46,dz:-M.top}}};
      rig.grip={Cage:[[0,0,M.top+M.grip()]],...Object.fromEntries(M.names.map((n,i)=>{ const [x,y]=M.post(i),z=M.top+M.height(L.levels)-5,R=M.D.R; return [n,[[[x+R,y,z],[x-R,y,z]]]]; }))};
      const startText="The cage is down and the duck is shut in.",winText="The cage is off. Take the duck out.";
      return {layout:L,parts:list,rig,walkthrough:PuzzleRig.walkthrough(list,rig,{start:startText,end:winText}),path:rig.solution,
        startText,winText,setupText:"Press the beak into the duck and the pond into the base. Stand the duck on the pond, lower the cage over it, push in the three posts from above, and press a cap on each from below.",
        metric:[best.moves,"moves"],secondary:[about.places,"places to be"],difficulty:{metric:"moves",value:best.moves,unit:"moves"},
        difficultyNote:"One move turns one post, or lifts or lowers the cage, any distance.",
        rules:"Lift the cage off the duck. The cage goes up or down only when all three fingers stand in an upright groove. A post turns only when its finger stands in a level groove.",
        print:"Eleven parts, no supports. Posts and base print with their upper side down, the cage standing up. The beak prints on its own.",solution:rig.solution.join(" "),reusable:false};
    },
    page:{
      note:"A duck in a cage on three carved posts. Lift the cage by its ring and turn the posts to let it rise.",
      steps:()=>["Lift the cage off the duck. Hold it by the ring on top.","Turn a post to move its maze past the red finger.","The cage goes up or down only when all three fingers have an upright groove.","Sometimes the way up starts by going down."],
      info:r=>r.metric[0]+" moves · 3 posts",
      kit:()=>"A new seed needs three new posts. Everything else stays."
    }
  };
  globalThis.BirdCage={solve,survey,steps,turns,lifts,read,make,mirror,grooves,sizes,bases,rigOf,parts};
})();
