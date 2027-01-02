// Synchronized lanes. See research/travel/three_clocks.md for full tilts and
// the omission test. This board uses its own settled-state graph.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab;
  const n=5;
  const directions={U:[0,-1],R:[1,0],D:[0,1],L:[-1,0]};
  const edge={U:"top",R:"right",D:"bottom",L:"left"};
  function slide(rooms,pos,d) {
    const [dx,dy]=directions[d];
    return pos.map((cell,i)=>{
      let x=cell%n, y=Math.floor(cell/n);
      while (rooms[i][y+dy]?.[x+dx]===".") { x+=dx; y+=dy; }
      return n*y+x;
    });
  }

  const commands=Object.keys(directions);
  // Lower one edge about the table, moving all five rigid parts in the
  // same frame. Shorter lanes hit their stops first. Printed pucks start to
  // slide at about 27 to 31 degrees, so the tray tips to 40.
  function pose(r,step,t) {
    const after=r.walkthrough[step].parts;
    if (!step || t>=1) return after;
    const before=r.walkthrough[step-1].parts;
    if (t<=0) return before;
    const [u,down]=directions[r.path[step-1]], v=-down;
    const ease=x=>x*x*(3-2*x);
    const angle=Math.PI/4.5*ease(Math.min(t/.18,(1-t)/.18,1));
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
  const describe=pos=>pos.map((p,i)=>["Top left","Top right","Bottom left","Bottom right"][i]+
    " at row "+(Math.floor(p/n)+1)+", column "+(p%n+1)).join(". ")+".";

  // The same four coordinates on a different seed can mean different
  // moves. Keep transitions, recovery plans and counts local to one board.
  function model(rooms,goal,generated,rand) {
    const move=(pos,d)=>slide(rooms,pos,d);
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
        const to=add(move(node.pos,d));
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
      // For longer routes, try a goal among the last quarter of stops
      // reached by the forward search. Verify it independently below.
      if (rand) goal=Array.from(states.values())[states.size-1-rand(Math.ceil(states.size/4))].pos;
      const full=measure(-1);
      if (full.size!==states.size) return graph={states:new Map(),starts:new Map()};
      const shorter=goal.map((_,i)=>measure(i));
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
    function settled(start) {
      if (Array.isArray(start) && start.length===4 && start.every(Number.isInteger))
        return catalog().states.get(start.join());
    }
    // Physical slips from research/tilt/repair_puzzle.md. Substitute a single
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

    const choices=({tilts,routes})=>(catalog().starts.get(tilts)??[])
      .filter(s=>routes==="Any" || s.ways===Number(routes));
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
        state=move(state,d);
        const covered=state.filter((p,i)=>goal[i]===p).length;
        const progress=covered===4?"All four covered. You win!":covered+" of 4 "+(generated?"flags":"rings")+" covered.";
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
    return {get goal(){return goal;},choices,slide:move,frames,solve,recovery,preview,
      isSettled:start=>!!settled(start)};
  }

  function assemble(layout,graph,node,params,poolSize) {
    const {rooms,start,goal,generated}=layout, {tilts,pitch,gap}=params;
    const {ways,trio}=node, path=graph.solve(start);
    const parts=TiltMesh.parts(rooms,start,pitch,gap,goal,generated);
    const startText=generated?"Put a puck on each circle. Keep the V-notch at the top.":
      "V-notch at the top. Put one puck in each maze as shown in Start.";
    const winText=generated?"Hide all four flags under the pucks at once.":"All four rings are hidden at the same time.";
    const walkthrough=graph.frames(parts,pitch,start,path,startText);
    return {parts,layout,path,walkthrough,reusable:!generated,
      metric:[tilts,"tilts"],secondary:[ways,ways===1?"shortest route":"shortest routes"],
      difficulty:{metric:"Shortest solution",value:tilts,unit:"tilts"},trio,
      difficultyNote:(generated?"":poolSize+" starts match. ")+(trio<tilts?"Any three pucks need at most "+
        trio+" tilts. All four need "+tilts+".":"Each tilt moves all four pucks that have room to slide."),
      startText,winText,setupText:startText,diagrams:[describe(start),describe(goal)],
      rules:"Lower one edge of the whole tray. Every puck slides straight to a wall or stays blocked. Let them all stop before the next tilt. No diagonal tilts or lifting. "+winText,
      print:"Print the tray flat and the four identical pucks on either face. Keep the lanes smooth. Tip the tray steeply, about 40 degrees, and tap the edge. If a puck sticks, nudge it straight to its stop.",
      solution:"Keep the V-notch at the top. Lower each edge in order and wait for the pucks to settle.\n\n"+
        path.map((d,i)=>(i+1)+". "+edge[d]+" edge").join("\n")};
  }

  // Version 1 recipes and shared links use the original reusable tray.
  const rooms=["...../.###./###../#...#/..###",".##.#/.##../..##./#..#./##...",
    "#...#/..#../.###./..#../#...#","..###/#...#/###../..##./#...."].map(s=>s.split("/"));
  const goal=[18,16,8,6];
  const original=model(rooms,goal,false);
  const {choices}=original;
  function nextSeed(params,current,fresh) {
    const count=choices(params).length;
    const index=random(current)(count);
    while (count>1 && random(fresh)(count)===index) fresh=(fresh+1)%1000000;
    return fresh;
  }
  const legacy={
    title:"Tilt",subtitle:"Cover four rings",fields,generationFields:fields,pose,nextSeed,...original,
    // Every offered filter keeps at least two distinct starts for shuffle.
    limits:({tilts})=>({routes:{values:fields[1][2].filter(routes=>choices({tilts,routes}).length>1)}}),
    printFields:[["pitch","Lane width (mm)",13,18],["gap","Puck clearance per side (mm)",.25,.6,.05]],
    defaults:(level,size)=>({tilts:[4,8,12,18][level],routes:"Any",pitch:[13,15,18][size],gap:.4}),
    build(params,level,seed) {
      const pool=choices(params);
      if (pool.length<2) throw Error("Choose an available route count for this length or select Any.");
      const node=pool[random(seed)(pool.length)];
      const layout={rooms:rooms.map(row=>row.slice()),start:node.pos.slice(),goal:goal.slice()};
      return assemble(layout,original,node,params,pool.length);
    }
  };

  // A single winding lane per room. Adding cells at one end and keeping
  // a wall between nonconsecutive cells prevents hidden side shortcuts.
  function carve(rand) {
    const adj=k=>[k<5?-1:k-5,k%5===4?-1:k+1,k>19?-1:k+5,k%5===0?-1:k-1].filter(x=>x>=0);
    for (let attempt=0;attempt<128;attempt++) {
      const a=Array(25).fill("#"), cells=[rand(25)];
      a[cells[0]]=".";
      let bends=0;
      for (;;) {
        const end=cells.at(-1);
        const options=adj(end).filter(k=>{
          if (a[k]==="." || adj(k).some(j=>j!==end && a[j]===".")) return false;
          // Two wall corners may not meet along a vertical edge.
          return cells.every(j=>Math.abs(j%5-k%5)!==1 ||
            Math.abs(Math.floor(j/5)-Math.floor(k/5))!==1 || adj(end).includes(j));
        });
        if (!options.length) break;
        const add=options[rand(options.length)];
        if (cells.length>=2 && add-end!==end-cells.at(-2)) bends++;
        a[add]=".";
        cells.push(add);
      }
      if (cells.length>=11 && bends>=5) return a.join("").match(/.{5}/g);
    }
    return null;
  }

  // Limit exact route filters to repeatable choices at each distance.
  // "Any" leaves the number of shortest solutions unrestricted.
  const routeChoices=tilts=>fields[1][2].slice(0,tilts<8?3:tilts<12?4:5);
  const cache=new WeakMap();
  function forLayout(layout) {
    if (!layout.generated) return original;
    if (!cache.has(layout)) cache.set(layout,model(layout.rooms,layout.goal,true));
    return cache.get(layout);
  }

  function sample(rand,tilts,routes) {
    const rooms=Array.from({length:4},()=>carve(rand));
    if (rooms.some(room=>!room) || new Set(rooms.map(r=>r.join())).size!==4) return;
    let target=rooms.map(rows=>rows.join("").indexOf("."));
    for (let i=0;i<64;i++) target=slide(rooms,target,commands[rand(4)]);
    const graph=model(rooms,target,true,tilts>=10?rand:null);
    const pool=graph.choices({tilts,routes}).filter(s=>tilts<12 || s.trio<tilts);
    if (!pool.length) return;
    const node=pool[rand(pool.length)];
    return {rooms,graph,node};
  }

  function design({tilts,routes},seed) {
    if (!routeChoices(tilts).includes(routes)) throw Error("Choose an available route count for this length.");
    // Mix in the requested distance so switching levels changes the walls
    // even when one graph happens to contain several matching distances.
    const rand=random(seed+tilts*1000000);
    for (let i=0;i<96;i++) {
      const result=sample(rand,tilts,routes);
      if (result) return result;
    }
    // A rare narrow filter can exhaust a random batch. Retry on a tested
    // stream for this filter, still carving and solving every candidate.
    const backup=random(tilts*1000000);
    for (let i=0;i<192;i++) {
      const result=sample(backup,tilts,routes);
      if (result) return result;
    }
    throw Error("No maze matched these settings. Try Any for the route count.");
  }
  engines.tilt={
    title:"Tilt",subtitle:"Cover four flags",fields,generationFields:fields,
    printFields:legacy.printFields,defaults:legacy.defaults,legacy,pose,forLayout,
    limits:({tilts})=>({routes:{values:routeChoices(tilts)}}),
    nextSeed(params,current,fresh) {
      const old=design(params,current), walls=old.rooms.join();
      const route=old.graph.solve(old.node.pos).join("");
      // A repeated word on different walls still feels like the same
      // challenge. The four final seeds give at least three distinct paths
      // and four distinct boards for every supported filter.
      return [fresh,(fresh+1)%1000000,0,1,2,42].find(seed=>{
        if (seed===current) return false;
        const next=design(params,seed);
        return walls!==next.rooms.join() && route!==next.graph.solve(next.node.pos).join("");
      });
    },
    build(params,level,seed) {
      const {rooms,graph,node}=design(params,seed);
      const layout={generated:true,rooms,start:node.pos.slice(),goal:graph.goal.slice()};
      cache.set(layout,graph);
      return assemble(layout,graph,node,params);
    }
  };
})();
