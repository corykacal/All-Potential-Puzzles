// Synchronized lanes. See research/three_clocks.md for full tilts and
// the omission test. This board uses its own settled-state graph.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab;
  const rooms=["...../.###./###../#...#/..###",".##.#/.##../..##./#..#./##...",
    "#...#/..#../.###./..#../#...#","..###/#...#/###../..##./#...."].map(s=>s.split("/"));
  const goal=[18,16,8,6], n=rooms[0].length;
  const directions={U:[0,-1],R:[1,0],D:[0,1],L:[-1,0]};
  const edge={U:"top",R:"right",D:"bottom",L:"left"};
  function slide(pos,d) {
    const [dx,dy]=directions[d];
    return pos.map((cell,i)=>{
      let x=cell%n, y=Math.floor(cell/n);
      while (rooms[i][y+dy]?.[x+dx]===".") { x+=dx; y+=dy; }
      return n*y+x;
    });
  }

  // Generate only setups reachable from Win. A tilt generally cannot be
  // undone by its opposite. Keep incoming edges (including parallel ones)
  // so reverse BFS counts actual shortest direction sequences.
  let graph;
  function catalog() {
    if (graph) return graph;
    const states=new Map();
    function add(pos) {
      const key=pos.join();
      if (!states.has(key)) states.set(key,{pos,incoming:[],next:{}});
      return states.get(key);
    }
    add(goal);
    for (const node of states.values()) for (const d of Object.keys(directions)) {
      const to=add(slide(node.pos,d));
      to.incoming.push(node);
      node.next[d]=to;
    }
    // Ignoring one puck means stopping at ANY node matching the other
    // three. Lanes are independent, so a projected route always lifts.
    function measure(skip) {
      const queue=[], dist=new Map();
      for (const s of states.values()) if (goal.every((g,i)=>i===skip || s.pos[i]===g)) {
        dist.set(s,0); queue.push(s);
        if (skip<0) s.ways=1;
      }
      for (const s of queue) for (const p of s.incoming) {
        const k=dist.get(s)+1;
        if (!dist.has(p)) {
          dist.set(p,k); queue.push(p);
          if (skip<0) p.ways=0;
        }
        if (skip<0 && dist.get(p)===k) p.ways+=s.ways;
      }
      return dist;
    }
    const full=measure(-1), shorter=goal.map((_,i)=>measure(i));
    if (full.size!==states.size) throw Error("A tilt can strand this tray.");
    const starts=new Map();
    for (const s of states.values()) {
      s.distance=full.get(s);
      s.trio=Math.max(...shorter.map(m=>m.get(s)));
      if (s.pos.some((p,i)=>p===goal[i])) continue;
      if (!starts.has(s.distance)) starts.set(s.distance,[]);
      starts.get(s.distance).push(s);
    }
    return graph={states,starts};
  }
  const commands=Object.keys(directions);
  function settled(start) {
    if (Array.isArray(start) && start.length===4 && start.every(Number.isInteger))
      return catalog().states.get(start.join());
  }
  // Physical slips from research/repair_puzzle.md. Substitute a single
  // edge, finish the remaining directions, then count the shortest repair.
  // A blocked tilt is still a command. All 3 * length slips are tested.
  function cost(from,path) {
    let worst=0,total=0;
    for (let i=0;i<path.length;i++) {
      for (const d of commands) if (d!==path[i]) {
        let p=from.next[d];
        for (let j=i+1;j<path.length;j++) p=p.next[path[j]];
        worst=Math.max(worst,p.distance);
        total+=p.distance;
      }
      from=from.next[path[i]];
    }
    return {worst,total,trials:3*path.length};
  }
  function plan(start) {
    const from=settled(start);
    if (!from) throw Error("Use a settled position on this Tilt tray.");
    if (from.plan) return from.plan;
    // Only descend toward the goal. Score whole paths because changing
    // an early command can make a different suffix much easier to repair.
    const path=[];
    let best;
    function visit(node) {
      if (!node.distance) {
        const {worst,total,trials}=cost(from,path);
        if (!best || worst<best.worst || (worst===best.worst && total<best.total))
          best={path:path.slice(),worst,total,trials};
        return;
      }
      for (const d of commands) if (node.next[d].distance===node.distance-1) {
        path.push(d);
        visit(node.next[d]);
        path.pop();
      }
    }
    visit(from);
    return from.plan=best;
  }
  const solve=start=>plan(start).path.slice();
  function recovery(start) {
    const {worst,total,trials}=plan(start);
    return {worst,total,trials};
  }

  // Lower one edge about the table, moving all five rigid parts in the
  // same frame. Shorter lanes hit their stops first.
  function pose(r,step,t) {
    const after=r.walkthrough[step].parts;
    if (!step || t>=1) return after;
    const before=r.walkthrough[step-1].parts;
    if (t<=0) return before;
    const [u,down]=directions[r.path[step-1]], v=-down;
    const ease=x=>x*x*(3-2*x);
    const angle=Math.PI/20*ease(Math.min(t/.18,(1-t)/.18,1));
    const c=Math.cos(angle), s=Math.sin(angle);
    function rotate([x,y,z],pivot) {
      const w=x*u+y*v-pivot, shift=w*(c-1)+z*s;
      return [x+u*shift,y+v*shift,z*c-w*s];
    }
    const distances=before.map((p,i)=>Math.hypot(...PuzzleGeometry.sub(after[i].center,p.center)));
    const travel=Math.max(...distances)*Math.max(0,Math.min(1,(t-.18)/.64))**2;
    return before.map((p,i)=>{
      const amount=Math.min(distances[i],travel), [x,y,z]=p.center;
      const center=rotate([x+u*amount,y+v*amount,z],before[0].size[0]/2);
      const half=p.size.map(a=>a/2);
      const vertices=p.v.map(q=>rotate(PuzzleGeometry.sub(q,half),0).map((a,j)=>a+half[j]));
      return {...p,center,v:vertices};
    });
  }

  const fields=[["tilts","Shortest solution (tilts)",4,18],
    ["routes","Number of shortest routes",["Any",...PuzzleGeometry.range(13).map(i=>String(i+1))]]];
  const choices=({tilts,routes})=>(catalog().starts.get(tilts)??[])
    .filter(s=>routes==="Any" || s.ways===Number(routes));
  function nextSeed(params,current,fresh) {
    const count=choices(params).length;
    const index=random(current)(count);
    while (count>1 && random(fresh)(count)===index) fresh=(fresh+1)%1000000;
    return fresh;
  }
  const describe=pos=>pos.map((p,i)=>["Top left","Top right","Bottom left","Bottom right"][i]+
    " at row "+(Math.floor(p/n)+1)+", column "+(p%n+1)).join(". ")+".";
  function frames(parts,pitch,start,path,caption) {
    let state=start.slice();
    function frame(caption) {
      const placed=parts.map((p,i)=>i?{...p,center:TiltMesh.center(rooms,i-1,state[i-1],pitch)}:p);
      return {parts:placed,caption,state,duration:970};
    }
    const steps=[frame(caption)];
    for (const d of path) {
      if (!commands.includes(d)) throw Error("Choose one edge of the tray.");
      const previous=state;
      state=slide(state,d);
      const covered=state.filter((p,i)=>goal[i]===p).length;
      const progress=covered===4?"All four covered. You win!":covered+" of 4 rings covered.";
      const action=state.every((p,i)=>p===previous[i])?"All pucks blocked. ":"Lower the "+edge[d]+" edge. ";
      steps.push(frame(action+progress));
    }
    return steps;
  }
  // Keep practice and physical recovery separate from the saved challenge.
  // Reuse the original meshes, including any underside engraving.
  function preview(r,start,path=solve(start)) {
    if (!settled(start)) throw Error("Use a settled position on this Tilt tray.");
    const caption=start.every((p,i)=>p===goal[i])?"All four covered. You win!":
      "Start with the pucks as they are on your tray.";
    const walkthrough=frames(r.parts,r.recipe.params.pitch,start,path,caption);
    return {recipe:r.recipe,walkthrough,path};
  }
  engines.tilt={
    title:"Tilt",subtitle:"Cover four rings",fields,generationFields:fields,solve,recovery,slide,pose,nextSeed,
    preview,isSettled:start=>!!settled(start),
    // Every offered filter keeps at least two distinct starts for shuffle.
    limits:({tilts})=>({routes:{values:fields[1][2].filter(routes=>choices({tilts,routes}).length>1)}}),
    printFields:[["pitch","Lane width (mm)",13,18],["gap","Puck clearance per side (mm)",.25,.6,.05]],
    defaults:(level,size)=>({tilts:[4,8,12,18][level],routes:"Any",pitch:[13,15,18][size],gap:.4}),
    build(params,level,seed) {
      const {tilts,pitch,gap}=params, pool=choices(params);
      if (pool.length<2) throw Error("Choose an available route count for this length or select Any.");
      const {pos,ways,trio}=pool[random(seed)(pool.length)], start=pos.slice(), path=solve(start);
      const parts=TiltMesh.parts(rooms,start,pitch,gap,goal);
      const startText="V-notch at the top. Put one puck in each maze as shown in Start.";
      const winText="All four rings are hidden at the same time.";
      const walkthrough=frames(parts,pitch,start,path,startText);
      return {parts,layout:{rooms:rooms.map(row=>row.slice()),start,goal:goal.slice()},path,walkthrough,reusable:true,
        metric:[tilts,"tilts"],secondary:[ways,ways===1?"shortest route":"shortest routes"],
        difficulty:{metric:"Shortest solution",value:tilts,unit:"tilts"},trio,
        difficultyNote:pool.length+" starts match. "+(trio<tilts?"Any three pucks need at most "+
          trio+" tilts. All four need "+tilts+".":"Each tilt moves all four pucks that have room to slide."),
        startText,winText,setupText:startText,diagrams:[describe(start),describe(goal)],
        rules:"Lower one edge of the whole tray. Every puck slides straight to a wall or stays blocked. Let them all stop before the next tilt. No diagonal tilts or lifting. Cover all four rings at once.",
        print:"Print the tray flat and the four identical pucks on either face. Keep the lanes smooth. Try a gentle tilt on each axis. If a puck sticks, nudge it straight to its stop.",
        solution:"Keep the V-notch at the top. Lower each edge in order and wait for the pucks to settle.\n\n"+
          path.map((d,i)=>(i+1)+". "+edge[d]+" edge").join("\n")};
    }
  };
})();
