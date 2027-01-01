// systems.py sliders: one grid step, parallel to the long axis of one bar.
(() => {
  "use strict";
  const {engines,colors,dark,random,choose}=PuzzleLab, G=PuzzleGeometry;
  const label=i=>String.fromCharCode(65+i);

  // A bar's lane and length stay fixed. Only its first occupied cell changes.
  function cells(n,[axis,lane,length],start) {
    return G.range(length).map(k=>axis==="x"?lane*n+start+k:(start+k)*n+lane);
  }
  function sample({side:n,count,long},rand) {
    const occupied=new Uint8Array(n*n), bars=[], start=[];
    const row=Math.floor((n-1)/2), left=rand(n-3);
    function place(axis,lane,length,t) {
      const bar=[axis,lane,length], indices=cells(n,bar,t);
      if (indices.some(i=>occupied[i])) return false;
      indices.forEach(i=>occupied[i]=1);
      bars.push(bar); start.push(t);
      return true;
    }
    place("x",row,2,left);
    // Every puzzle starts blocked. The first blocker can fit below the lane.
    place("y",left+2+rand(n-left-2),2,row-rand(2));
    for (let i=2;i<count;i++) {
      const length=i<2+long?3:2;
      let placed=false;
      for (let trial=0;trial<48 && !placed;trial++) {
        const axis=rand(2)?"x":"y", lane=rand(n);
        if (axis==="x" && lane===row) continue;
        placed=place(axis,lane,length,rand(n-length+1));
      }
      if (!placed) return;
    }
    return {bars,start};
  }

  // BFS over legal translations. A cutoff discards the candidate. Only a
  // goal reached in layer order produces an advertised minimum and witness.
  function solve(n,{bars,start},limit=6000) {
    const base=n-1;
    const strides=bars.map((_,i)=>base**i);
    const key=start.reduce((s,t,i)=>s+t*strides[i],0);
    const queue=[{key}], seen=new Set([key]);
    const positions=new Uint8Array(bars.length);
    // The board fits in 36 bits. Store the whole bar as a numeric sum of
    // disjoint powers of two and test the entering cell in one of two words.
    const slots=bars.map(bar=>G.range(n-bar[2]+1).map(t=>{
      const indices=cells(n,bar,t);
      return {mask:indices.reduce((s,j)=>s+2**j,0),first:indices[0],last:indices[indices.length-1]};
    }));
    for (const node of queue) {
      if (node.key%base===n-2) {
        const path=[];
        for (let at=node;at.prev;at=at.prev) {
          const positive=at.key>at.prev.key;
          const direction=bars[at.i][0]==="x"?(positive?"right":"left"):(positive?"down":"up");
          path.push([label(at.i),direction]);
        }
        return path.reverse();
      }
      let code=node.key, occupied=0;
      for (let i=0;i<bars.length;i++) {
        const t=positions[i]=code%base;
        code=Math.floor(code/base);
        occupied+=slots[i][t].mask;
      }
      const low=occupied|0, high=Math.floor(occupied/4294967296);
      for (let i=0;i<bars.length;i++) for (let step=-1;step<=1;step+=2) {
        const dest=slots[i][positions[i]+step];
        if (!dest) continue;
        const cell=step<0?dest.first:dest.last;
        if ((cell<32?low:high)&(1<<(cell%32))) continue;
        const next=node.key+step*strides[i];
        if (seen.has(next)) continue;
        if (queue.length===limit) return;
        seen.add(next); queue.push({key:next,prev:node,i});
      }
    }
  }

  // Changing dimensions alone never re-runs the combinatorial search.
  let last;
  function select(params,level,seed) {
    const {side:n,count,long,minimum}=params;
    const key=[n,count,long,minimum,level,seed].join();
    if (last?.key===key) return last.answer;
    if (long>count-2) throw Error("Leave two short bars for A and its first blocker.");
    if (2*count+long>n*n-2) throw Error("Use fewer bars or a larger board to leave room to slide.");
    const rand=random(seed), candidates=[];
    for (let i=0;i<160;i++) {
      const layout=sample(params,rand);
      if (!layout) continue;
      const path=solve(n,layout);
      if (path && path.length>=minimum) candidates.push({...layout,path});
    }
    if (!candidates.length) throw Error("No matching slider found in 160 samples. Try a new seed, a lower minimum or fewer bars.");
    const answer=choose(candidates,level,seed,a=>a.path.length);
    last={key,answer};
    return answer;
  }

  function diagram(side,bars,positions) {
    const grid=Array(side*side).fill(".");
    bars.forEach((bar,i)=>cells(side,bar,positions[i]).forEach(j=>grid[j]=label(i)));
    return G.range(side).map(r=>grid.slice(r*side,(r+1)*side).join("")).join("\n");
  }
  function piece(length,p,gap,h,target) {
    const w=length*p-gap,d=p-gap;
    const base=G.rectangle(w,d,1.5), top=G.rectangle(w-1.2,d-1.2,0.9);
    const rings=[[base,0],[base,h-0.6],[top,h]];
    if (target) {
      const grip=G.rectangle(0.85*p,0.4*p,0.18*p);
      rings.push([grip,h],[grip,h+2]);
    }
    return G.loft(...rings);
  }
  engines.sliders={
    title:"Sliders", subtitle:"Clear a lane",
    fields:[["side","Board side (cells)",4,6],["count","Total bars",3,13],
      ["long","Three-cell bars",0,11],["minimum","Minimum slides",2,35],
      ["pitch","Cell width (mm)",12,26,0.5],["gap","Piece gap (mm)",0.2,1,0.05],
      ["depth","Bar height (mm)",5,14,0.5],["floor","Tray floor (mm)",1.6,4,0.2]],
    defaults:(level,size)=>({side:4+level,count:[4,7,11][level],long:[0,2,4][level],
      minimum:2,pitch:[14,18,23][size],gap:0.5,depth:8,floor:2.4}),
    build(params,level,seed) {
      const {side:n,pitch:p,gap,depth:h,floor}=params;
      const {bars,start,path}=select(params,level,seed);
      const rim=h-2;
      const parts=[G.part("Tray",G.tray(n*p,n*p,floor,rim,2.6),dark,[0,0,(floor+rim)/2])];
      bars.forEach(([axis,lane,length],i)=>{
        const mid=start[i]+length/2, vertical=axis==="y";
        const x=vertical?lane+0.5:mid, y=vertical?mid:lane+0.5;
        parts.push(G.part(i?label(i):"A with grip",piece(length,p,gap,h,!i),
          i?colors[1+(i-1)%(colors.length-1)]:colors[0],
          [(x-n/2)*p,(n/2-y)*p,floor+(h+(i?0:2))/2],vertical?Math.PI/2:0));
      });
      return {parts,layout:{side:n,bars:bars.map(b=>b.slice()),start:start.slice()},path:path.map(a=>a.slice()),
        metric:[path.length,"slides"],secondary:[bars.length,"bars"],
        rules:"Set up the bars as shown. Move A, the bar with a raised grip, to the right wall. Only A’s position matters at the finish. Slide one bar by one square along its length each turn. Keep every bar flat in its lane. No lifting or rotating.",
        diagrams:[diagram(n,bars,start),diagram(n,[bars[0]],[n-2])],
        print:"Print flat with the grip facing up. Each bar is two or three cell widths long, minus the gap. The tray walls keep bars inside. Follow the grid and lane rules by hand.",
        solution:path.map(pair=>pair.join(" ")).join(", ")+"."
      };
    }
  };
})();
