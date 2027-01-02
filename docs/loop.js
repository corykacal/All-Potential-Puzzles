// One Necklace on a printed switch board. See research/puzzles/weave_puzzle.md.
// One turn changes the partners of four track ends. A settled position
// is legal precisely when the track has one connected component.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab;
  const cols=4,rows=3,count=cols*rows,all=(1<<count)-1;
  const indices=PuzzleGeometry.range(count);
  const bits=mask=>indices.filter(i=>mask&(1<<i));
  const size=mask=>bits(mask).length;
  // Four ports per cell, clockwise from north. The outside rim joins
  // successive ports in pairs. A shift of one wraps the last to the first.
  function wiring(shift) {
    const line=new Uint8Array(4*count);
    function join(a,b) { line[a]=b; line[b]=a; }
    for (const i of indices) {
      if (i%cols<cols-1) join(4*i+1,4*i+7);
      if (i<count-cols) join(4*i+2,4*(i+cols));
    }
    const rim=[0,4,8,12,13,29,45,46,42,38,34,35,19,3];
    for (let j=shift;j<rim.length;j+=2) join(rim[j],rim[(j+1)%rim.length]);
    return line;
  }
  const wires=[wiring(0),wiring(1)];
  function trace({shift,crossing},state) {
    const path=[];
    let p=0;
    do {
      path.push(p);
      const bit=1<<(p>>2);
      p=wires[shift][p^(bit&crossing?2:bit&state?3:1)];
    } while (p!==0);
    return path;
  }
  const legal=(layout,state)=>trace(layout,state).length===2*count;
  function search(layout) {
    const {active,start}=layout, moves=bits(active);
    const queue=[start], first={d:0,ways:1}, seen=new Map([[start,first]]);
    for (const s of queue) {
      const from=seen.get(s);
      for (const i of moves) {
        const next=s^(1<<i);
        if (!seen.has(next)) {
          if (!legal(layout,next)) continue;
          queue.push(next);
          seen.set(next,{d:from.d+1,ways:0,prev:s,move:i});
        }
        const to=seen.get(next);
        if (to.d===from.d+1) to.ways+=from.ways;
      }
    }
    return {seen};
  }

  // Read one turn of the track. A dial occurs twice. Two dial labels
  // interlace when exactly one visit to the second is between the visits
  // to the first. A lit dial may turn now without breaking the loop.
  function necklace(board) {
    const path=trace(board,board.start);
    if (path.length!==2*count) return;
    const links=new Int32Array(count), first=new Int32Array(count).fill(-1);
    let lit=0;
    for (let j=0;j<path.length;j++) {
      const i=path[j]>>2;
      if (board.crossing&(1<<i)) continue;
      if (first[i]===-1) { first[i]=j;continue; }
      for (let k=first[i]+1;k<j;k++) links[i]^=1<<(path[k]>>2);
      if (legal(board,board.start^(1<<i))) lit|=1<<i;
    }
    return {links,lit};
  }

  // One Necklace, two ordinary targets. Each of the d helper dials on
  // a shortest link to a lit dial must turn out and back. Both targets
  // turn just once. Search all 64 settings separately when playing.
  function distances(active,{links,lit}) {
    let reached=lit&active, frontier=reached;
    const depth=new Uint8Array(count);
    for (let d=1;reached!==active;d++) {
      let next=0;
      for (let q=frontier;q;q&=q-1) next|=links[31-Math.clz32(q&-q)];
      frontier=next&active&~reached;
      if (!frontier) return;
      for (let q=frontier;q;q&=q-1) depth[31-Math.clz32(q&-q)]=d;
      reached|=frontier;
    }
    return depth;
  }

  const holes=[[],[],[]];
  for (let mask=1;mask<=all;mask++) if (size(mask)<=2) holes[size(mask)].push(mask);
  function shuffle(items,rand) {
    for(let i=items.length;i>1;i--) {
      const j=rand(i);
      [items[i-1],items[j]]=[items[j],items[i-1]];
    }
    return items;
  }
  function design({turns,bridges},seed) {
    const rand=random(seed+turns*1000000);
    // Enumerate without replacement. Try a fresh pattern of overpasses,
    // then a one-loop wiring, then six socket positions. No fixed boards.
    for (const crossing of shuffle(holes[bridges].slice(),rand)) {
      const remaining=all^crossing, sets=[], patterns=[];
      for (let mask=remaining;;mask=(mask-1)&remaining) {
        if (size(mask)===6) sets.push(mask);
        patterns.push(mask,mask+all+1);
        if (!mask) break;
      }
      shuffle(sets,rand);
      for (const pattern of shuffle(patterns,rand)) {
        const start=pattern&all,shift=pattern>>count;
        const m=necklace({shift,crossing,start});
        if (!m || !m.lit) continue;
        for (const active of sets) {
          if (!(active&m.lit)) continue;
          const depth=distances(active,m);
          if (!depth) continue;  // Reject dead knobs.
          const finishes=[];
          for (const i of indices) {
            if (!depth[i]) continue;
            for (let j=i+1;j<count;j++) if (depth[j] && (m.links[i]&(1<<j)) &&
                2+2*Math.min(depth[i],depth[j])===turns)
              finishes.push(start^(1<<i)^(1<<j));
          }
          if (finishes.length) return {cols,rows,shift,crossing,active,start,goal:finishes[rand(finishes.length)]};
        }
      }
    }
    throw Error("No board meets that distance.");
  }

  function solve(layout,state=layout.start) {
    if (!Number.isInteger(state) || state<0 || state>all || ((state^layout.start)&~layout.active) ||
        !legal(layout,state)) throw Error("Start on one continuous loop.");
    const {seen}=search({...layout,start:state});
    const end=seen.get(layout.goal);
    if (!end) throw Error("The flag positions cannot be reached in one loop.");
    const path=[];
    for (let at=layout.goal;at!==state;at=seen.get(at).prev) path.push(seen.get(at).move);
    return {path:path.reverse(),ways:end.ways};
  }
  const cellName=i=>["Top","Middle","Bottom"][Math.floor(i/cols)]+" row, column "+(1+i%cols);
  const startText="Point each handle at its dot. Follow the track straight across each bridge.";
  const winText="One loop. Both flags and all four other dots lined up.";
  function frame(parts,layout,state,caption) {
    const cells=bits(layout.active);
    return {parts:parts.map((p,i)=>i?{...p,rotate:state&(1<<cells[i-1])?Math.PI/2:0}:p),
      state,caption,duration:640};
  }
  function pose(r,step,t) {
    const after=r.walkthrough[step].parts;
    if (!step || t>=1) return after;
    const before=r.walkthrough[step-1].parts;
    if (t<=0) return before;
    return after.map((p,i)=>p.rotate===before[i].rotate?p:
      {...p,rotate:before[i].rotate+(p.rotate-before[i].rotate)*t*t*(3-2*t)});
  }
  function signature(b) {
    // Ignore start and goal marks, even after flipping the board about
    // either axis. The sockets and fixed lines must actually change.
    const views=[];
    for (const dx of [1,-1]) for (const dy of [1,-1]) {
      views.push(indices.map(i=>{
        const x=i%cols,y=Math.floor(i/cols);
        const bit=1<<((dx===1?x:cols-1-x)+cols*(dy===1?y:rows-1-y));
        if (b.active&bit) return "o";
        if (b.crossing&bit) return "+";
        return !!(b.start&bit)===(dx===dy)?"A":"B";
      }).join(""));
    }
    return views.sort()[0];
  }
  function nextSeed(params,current,fresh) {
    const b=design(params,current), path=solve(b).path.join();
    return [fresh,(fresh+1)%1000000,0,1,2,3].find(seed=>{
      if (seed===current) return false;
      const next=design(params,seed);
      return signature(next)!==signature(b) && solve(next).path.join()!==path;
    });
  }
  const fields=[["turns","Shortest solution (turns)",4,10,2],["bridges","Overpasses",1,2]];
  engines.loop={
    title:"Loop",subtitle:"Keep one loop",fields,generationFields:fields,
    printFields:[["pitch","Cell width (mm)",30,36],["gap","Knob clearance per side (mm)",.30,.55,.05]],
    defaults:(level,size)=>({turns:4+2*level,bridges:1,pitch:[30,33,36][size],gap:.4}),
    solve,legal,pose,frame,cellName,nextSeed,design,
    build(params,level,seed) {
      const {turns,pitch,gap}=params;
      const layout=design(params,seed), {path,ways}=solve(layout);
      if (path.length!==turns) throw Error("The loop trace disagrees with the helper count.");
      const parts=LoopMesh.parts(layout,pitch,gap);
      let state=layout.start;
      const walkthrough=[frame(parts,layout,state,startText)];
      for (const i of path) {
        state^=1<<i;
        const caption=cellName(i)+". Turn a quarter turn."+(state===layout.goal?" One loop. You win!":"");
        walkthrough.push(frame(parts,layout,state,caption));
      }
      const helpers=(turns-2)/2;
      return {parts,layout,path,walkthrough,reusable:false,startText,winText,setupText:startText,
        metric:[turns,"turns"],secondary:[ways,ways===1?"shortest order":"shortest orders"],
        difficulty:{metric:"Shortest solution",value:turns,unit:"turns"},
        difficultyNote:"Both flags need one turn. "+(helpers===1?"One other knob must turn twice.":
          helpers+" other knobs must each turn twice.")+" Every stop must leave one loop.",
        rules:"Turn one handle a quarter turn. Follow the track straight across bridges. If it splits into two loops, turn the handle back. Finish with both flags lined up and the other four handles on their dots.",
        print:"Print the board flat and the six identical knobs with handles up. Check the "+(pitch*.19).toFixed(1)+" mm bridge spans in your slicer. Keep the openings clear. Drop the knobs into the round sockets.",
        solution:"Count columns from the left. Turn each handle a quarter turn.\n\n"+
          path.map((i,j)=>(j+1)+". "+cellName(i)+".").join("\n")};
    }
  };
})();
