// systems.py sliders: one grid step, parallel to the long axis of one bar.
(() => {
  "use strict";
  const {engines,colors,dark,random,choose}=PuzzleLab, G=PuzzleGeometry;
  const label=i=>String.fromCharCode(65+i);

  // A bar's lane and length stay fixed. Only its first occupied cell changes.
  function cells(n,[axis,lane,length],start) {
    return G.range(length).map(k=>axis==="x"?lane*n+start+k:(start+k)*n+lane);
  }
  const wide=(n,count)=>n>6 || count>13;
  function sample({side:n,count,long,four=0,blocked=1},rand) {
    const occupied=new Uint8Array(n*n), bars=[], start=[];
    const forced=wide(n,count)?blocked:1;
    const row=Math.floor((n-1)/2), left=rand(Math.min(n-3,n-1-forced));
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
    const lengths=G.range(count-2).map(i=>i<four?4:i<four+long?3:2);
    // On large boards reserve the requested crossings before filling in
    // the rest. Leave classic seeds on their original random draw sequence.
    if (forced>1) {
      const lanes=G.range(n-left-2).map(i=>i+left+2).filter(x=>x!==bars[1][1]);
      while (bars.length<=forced) {
        const lane=lanes.splice(rand(lanes.length),1)[0], length=lengths.pop();
        const lo=Math.max(0,row+1-length), hi=Math.min(row,n-length);
        place("y",lane,length,lo+rand(hi-lo+1));
      }
    }
    for (const length of lengths) {
      let placed=false;
      for (let trial=0;trial<48 && !placed;trial++) {
        const axis=rand(2)?"x":"y", lane=rand(n);
        if (axis==="x" && lane===row) continue;
        if (axis==="y" && length===4 && n<8 && lane>=left+2) continue;
        placed=place(axis,lane,length,rand(n-length+1));
      }
      if (!placed) return;
    }
    return {bars,start};
  }

  // BFS over legal translations. A cutoff discards the candidate. Only a
  // goal reached in layer order produces an advertised minimum and witness.
  function solve(n,{bars,start},limit=6000) {
    if (wide(n,bars.length)) return solveWide(n,bars,start,limit);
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

  // A must pass each column ahead. Vertical bars cannot pass one another.
  // A blocker moving up must fit above the row with every bar above it.
  // Moving down is symmetric. Count the blocker on both sides. If neither
  // fits, even removing all other horizontal bars cannot free this column.
  function hasSealedColumn(n,bars,start) {
    const row=bars[0][1], front=start[0]+2;
    const above=new Uint8Array(n), below=new Uint8Array(n);
    for (let i=1;i<bars.length;i++) {
      const [axis,column,length]=bars[i];
      if (axis!=="y" || column<front) continue;
      if (start[i]<=row) above[column]+=length;
      if (start[i]+length>row) below[column]+=length;
      if (above[column]>row && below[column]>n-1-row) return true;
    }
    return false;
  }

  // IDA* avoids materializing a whole layer on wide boards. Each state key
  // has one digit per bar (positions 0–7), with no large numeric packing.
  function solveWide(n,bars,start,limit) {
    if (hasSealedColumn(n,bars,start)) return;
    const row=bars[0][1], pos=Uint8Array.from(start), occupied=new Uint8Array(n*n);
    const slots=bars.map((bar,i)=>{
      const [axis,,length]=bar;
      for (const cell of cells(n,bar,start[i])) occupied[cell]=1;
      return G.range(n-length+1).map(t=>{
        const indices=cells(n,bar,t);
        // A must travel to the right rim. Each blocker ahead must travel
        // at least the distance to the nearer accessible side of A's row.
        // Ignoring other collisions can only underestimate the remaining work.
        let cost=0;
        if (!i) cost=n-2-t;
        else if (axis==="y" && t<=row && row<t+length)
          cost=Math.min(length<=row?t+length-row:Infinity,length<n-row?row+1-t:Infinity);
        return {first:indices[0],last:indices[indices.length-1],cost};
      });
    });
    const initial=slots.reduce((s,line,i)=>s+(!i || bars[i][1]>=start[0]+2?line[start[i]].cost:0),0);
    const seen=new Map(), path=[];
    let expanded=0;
    function visit(depth,remaining,bound) {
      if (pos[0]===n-2) return true;
      const key=pos.join("");
      if (seen.get(key)<=depth) return false;
      seen.set(key,depth);
      expanded++;
      for (let i=0;i<bars.length;i++) for (let step=-1;step<=1;step+=2) {
        if (expanded>=limit) return false;
        const from=slots[i][pos[i]], to=slots[i][pos[i]+step];
        if (!to) continue;
        const entering=step<0?to.first:to.last, leaving=step<0?from.last:from.first;
        if (occupied[entering]) continue;
        // A bar behind A can return to the row without blocking the goal.
        // A's own step crosses only an empty cell, so no other cost changes.
        const next=i && bars[i][1]<pos[0]+2?remaining:remaining+to.cost-from.cost;
        if (depth+1+next>bound) continue;
        occupied[entering]=1; occupied[leaving]=0; pos[i]+=step;
        if (visit(depth+1,next,bound)) {
          const direction=bars[i][0]==="x"?(step<0?"left":"right"):(step<0?"up":"down");
          path[depth]=[label(i),direction];
          return true;
        }
        occupied[entering]=0; occupied[leaving]=1; pos[i]-=step;
      }
      return false;
    }
    // A budget exhaustion discards this board. Only a complete failure at
    // every smaller bound permits reporting a shortest path at the next one.
    for (let bound=initial;bound<=100 && expanded<limit;bound++) {
      seen.clear();
      if (visit(0,initial,bound)) return path;
    }
  }

  // Count only bars blocking the target's clear route at setup. Every
  // solution must move each one, regardless of which shortest path BFS finds.
  function blockers({bars,start}) {
    const row=bars[0][1], front=start[0]+2;
    return bars.filter(([axis,lane,length],i)=>axis==="y" && lane>=front &&
      start[i]<=row && row<start[i]+length).length;
  }

  // For lengths > n/2, every vertical placement crosses A's row. Such a
  // bar only fits behind A, one per column. Horizontals fit one per other
  // row, and all cover the common columns [n-length, length-1]. If a
  // blocker must occupy one of those columns, it takes at least two rows
  // from the horizontal capacity when A reaches the goal.
  function capacity(n,length,blocked) {
    if (2*length<=n) return Infinity;
    const behind=Math.min(n-4,n-2-blocked);
    const common=length-Math.max(2,n-length); // blocker columns start at 2
    return behind+n-1-(blocked>n-2-common?2:0);
  }

  // Project stale settings in field order, then bound each control with the
  // other projected values fixed. No search or seed-dependent assumptions.
  function limits(params) {
    const clamp=(value,min,max)=>Number.isFinite(value)?Math.max(min,Math.min(max,Math.round(value))):min;
    const n=clamp(params.side,4,9), cells=n*n-2;
    const count=clamp(params.count,3,Math.min(26,Math.floor(cells/2)));
    // Reserve A and its short blocker. Every other bar starts with two
    // cells and consumes one or two extra cells if extended.
    const extras=cells-2*count, slots=count-2;
    const long=clamp(params.long,0,Math.min(20,slots,extras,capacity(n,3,1)));
    const four=clamp(params.four,0,n===4?0:Math.min(14,slots-long,Math.floor((extras-long)/2),
      capacity(n,3,1)-long,capacity(n,4,1)));
    const tooTall=(n<8?four:0)+(n<6?long:0);
    let fit=Math.min(n-2,count-1-tooTall);
    while (fit>1 && (long+four>capacity(n,3,fit) || four>capacity(n,4,fit))) fit--;
    const blocked=clamp(params.blocked,1,fit);

    // A starts at least two steps from the rim and must cross every initial
    // blocker column. A shortest path visits each non-goal tuple at most once.
    // Counting all tuples, including collisions, gives a safe upper bound.
    const shortest=blocked+Math.max(2,blocked);
    const tuples=(n-2)*(n-1)**(count-long-four-1)*(n-2)**long*(n-3)**four;
    const upper=Math.min(100,tuples);
    // The legacy recipe minimum of 2 is equivalent to this lower bound.
    const minimum=clamp(params.minimum,shortest,upper);
    const maximum=params.maximum?clamp(params.maximum,minimum,upper):upper;
    return {
      side:{min:4,max:9},
      count:{min:Math.max(3,2+long+four,1+blocked+tooTall),
        max:Math.min(26,Math.floor((cells-long-2*four)/2))},
      long:{min:0,max:Math.min(20,slots-four,extras-2*four,capacity(n,3,blocked)-four,
        n<6?count-1-blocked-four:Infinity)},
      four:{min:0,max:n===4?0:Math.min(14,slots-long,Math.floor((extras-long)/2),
        capacity(n,3,blocked)-long,capacity(n,4,blocked),n<8?count-1-blocked-(n<6?long:0):Infinity)},
      blocked:{min:1,max:Math.min(fit,Math.floor(maximum/2))},
      minimum:{min:shortest,max:maximum},
      maximum:{min:minimum,max:upper,allowZero:true}
    };
  }

  function structuralError({side:n,count,long,four=0,blocked=1}) {
    if (long+four>count-2) return "Leave two short bars for A and its first blocker.";
    if (four && n===4) return "Choose at least five cells per side so four-cell bars can slide.";
    if (2*count+long+2*four>n*n-2) return "Use fewer or shorter bars, or a larger board, to leave room to slide.";
    if (blocked>Math.min(n-2,count-1)) return "Reduce the number of bars blocking A or increase the board and bar count.";
    const fit=count-1-(n<8?four:0)-(n<6?long:0);
    if (blocked>fit) return "Too few bars can clear A’s row. Use shorter bars or request fewer blockers.";
    if (long+four>capacity(n,3,blocked) || four>capacity(n,4,blocked))
      return "The long bars cannot fit around the blockers at the finish. Use fewer long bars or blockers.";
  }

  // A single inventory and a fixed grip position keep the tray, notches
  // and every bar interchangeable between all four difficulty levels.
  // This lane arrangement came from sample() with seed 35. Enumerate its
  // entire connected component once, including all possible finishes.
  const bands=[[4,7],[12,17],[25,32],[42,52]];
  const reusable=({side,count,long,four=0,blocked=1})=>
    side===6 && count===11 && long===4 && four===0 && blocked===1;
  let standard;
  function standardStarts() {
    if (standard) return standard;
    const bars=[["x",2,2],["y",3,2],["y",0,3],["x",0,3],["x",3,3],["y",4,3],
      ["y",1,2],["y",2,2],["x",5,2],["y",5,2],["y",5,2]];
    const first=[1,1,1,1,1,2,4,4,3,0,3];
    const slots=bars.map(bar=>G.range(7-bar[2]).map(t=>cells(6,bar,t)));
    const states=new Map(), goals=[];
    function visit(start) {
      const key=start.join("");
      if (!states.has(key)) states.set(key,{start,neighbors:[]});
      return states.get(key);
    }
    visit(first);
    const occupied=new Uint8Array(36);
    for (const node of states.values()) {
      const {start}=node;
      if (start[0]===4) { goals.push(node); node.path=[]; }
      occupied.fill(0);
      start.forEach((t,i)=>{ for (const c of slots[i][t]) occupied[c]=1; });
      for (let i=0;i<bars.length;i++) for (const d of [-1,1]) {
        const dest=slots[i][start[i]+d];
        if (!dest || occupied[d<0?dest[0]:dest.at(-1)]) continue;
        const next=start.slice(); next[i]+=d;
        // Record the reverse move, pointing back towards the BFS source.
        const back=bars[i][0]==="x"?(d<0?"right":"left"):(d<0?"down":"up");
        node.neighbors.push([visit(next),[label(i),back]]);
      }
    }
    // Multi-source BFS gives the minimum to ANY finish. The grip start
    // and initial blocker conditions restrict setups only, never play.
    for (const node of goals) for (const [next,move] of node.neighbors) {
      if (next.path) continue;
      next.path=[move,...node.path];
      goals.push(next);
    }
    standard=[];
    for (const {start,path} of goals) if (start[0]===first[0]) {
      const blocked=blockers({bars,start});
      if (blocked) standard.push({bars,start,path,blocked});
    }
    return standard;
  }

  // Both the UI and the generator draw from this same bounded, seeded batch.
  // Slide filters never affect sampling or require another solver pass.
  let last;
  function batch(params,seed) {
    if (reusable(params)) {
      const layouts=standardStarts();
      return {samples:layouts.length,layouts};
    }
    const {side:n,count,long,four=0,blocked=1}=params;
    const large=wide(n,count), samples=large?48:160;
    const key=[n,count,long,four,large?blocked:1,seed].join();
    if (last?.key!==key) {
      const rand=random(seed), solved=[];
      for (let i=0;i<samples;i++) {
        const layout=sample(params,rand);
        if (!layout) continue;
        const path=solve(n,layout,large?2500:6000);
        if (path) solved.push({...layout,path,blocked:blockers(layout)});
      }
      last={key,solved};
    }
    return {samples,layouts:last.solved.filter(a=>a.blocked>=blocked)};
  }
  function distances(params,level,seed) {
    const {side,count,long,four=0,blocked=1}=params;
    if (![side,count,long,four,blocked,seed].every(Number.isInteger) ||
        side<4 || side>9 || count<3 || count>26 || long<0 || long>20 ||
        four<0 || four>14 || blocked<1 || blocked>7 || structuralError(params)) return [];
    const {layouts}=batch(params,seed);
    return [...new Set(layouts.map(a=>a.path.length))].sort((a,b)=>a-b);
  }
  function select(params,level,seed) {
    const {minimum,maximum=0}=params, issue=structuralError(params);
    if (issue) throw Error(issue);
    if (maximum && maximum<minimum) throw Error("Raise the maximum slides to at least the minimum or set it to 0 for no limit.");
    const {samples,layouts}=batch(params,seed);
    // Editor normalization can raise the open lower bound to four.
    // An explicit narrower move range takes precedence over the presets.
    if (reusable(params) && minimum<=bands[0][0] && !maximum) {
      const [low,high]=bands[level];
      const starts=layouts.filter(a=>a.path.length>=low && a.path.length<=high);
      return starts[random(seed)(starts.length)];
    }
    const candidates=layouts.filter(a=>a.path.length>=minimum && (!maximum || a.path.length<=maximum));
    if (!candidates.length) throw Error("No verified match in "+samples+" samples. Try another seed, fewer bars or wider slide limits.");
    return choose(candidates,level,seed,a=>a.path.length);
  }

  function diagram(side,bars,positions) {
    const grid=Array(side*side).fill(".");
    bars.forEach((bar,i)=>cells(side,bar,positions[i]).forEach(j=>grid[j]=label(i)));
    return G.range(side).map(r=>grid.slice(r*side,(r+1)*side).join("")).join("\n");
  }
  function markedTray(n,p,row,column,floor,rim) {
    const span=n*p, wall=2.6, cut=1.2;
    const middle=(n/2-row-0.5)*p, gripX=(column+1-n/2)*p;
    const marks=[middle-p*0.28,middle,middle+p*0.28];
    // The top and left sight lines cross at the centre of A's raised grip.
    // Match subdivisions on both sides of the rim to cut across its full width.
    function ring(offset) {
      const width=span+2*offset;
      const edge=G.rectangle(width,width,0.25+offset);
      const corner=edge.length/4, single=[2.6,0,-2.6];
      // Insert after the upper left corner, then after the upper right.
      edge.splice(2*corner,0,...single.map(d=>[-width/2,middle+d]));
      edge.splice(corner,0,...single.map(d=>[gripX+d,width/2]));
      for (const y of marks) edge.push([width/2,y-cut],[width/2,y],[width/2,y+cut]);
      return edge;
    }
    const outer=ring(wall),inner=ring(0),top=floor+rim;
    const mesh=G.loft([outer,0],[outer,top],[inner,top],[inner,floor]);
    // Lower only crest vertices. Even the shortest rim retains 1.6 mm of wall.
    for (const v of mesh.v) {
      const [x,y,z]=v;
      if (z<=floor) continue;
      if ((x<=-span/2 && Math.abs(y-middle)<1e-6) ||
          (y>=span/2 && Math.abs(x-gripX)<1e-6)) v[2]-=1.4;
      else if (x>=span/2 && marks.some(m=>Math.abs(y-m)<1e-6)) v[2]-=cut;
    }
    return mesh;
  }
  function piece(length,p,gap,h,target) {
    const w=length*p-gap,d=p-gap;
    const base=G.rectangle(w,d,1.5), top=G.rectangle(w-1.2,d-1.2,0.9);
    const rings=[[base,0],[base,h-0.6],[top,h]];
    if (target) {
      const grip=G.rectangle(0.85*p,0.4*p,0.18*p);
      rings.push([grip,h],[grip,h+2]);
    } else {
      // A dish leads the finger to the middle. Pushed near its edge a bar turns
      // askew and catches.
      rings.push([G.rectangle(w-4,d-4,2),h],[G.rectangle(w-5,d-5,2),h-1.2]);
    }
    return G.bevel(G.loft(...rings));
  }
  function replay(parts,bars,start,path,pitch,startText) {
    const frames=[{caption:startText,parts}], positions=start.slice();
    path.forEach(([letter,direction],step)=>{
      const i=letter.charCodeAt(0)-65;
      const [axis,lane,length]=bars[i], vertical=axis==="y";
      const shift=direction==="right" || direction==="down"?1:-1;
      positions[i]+=shift;
      // The tray occupies index zero. Reuse all geometry and every stationary
      // part, replacing just the moved bar's centre in this frame.
      const next=frames[step].parts.slice(), bar=next[i+1], center=bar.center.slice();
      center[vertical?1:0]+=shift*pitch*(vertical?-1:1);
      next[i+1]={...bar,center};
      const span=(positions[i]+1)+"–"+(positions[i]+length);
      const location=vertical?"column "+(lane+1)+", rows "+span:"row "+(lane+1)+", columns "+span;
      const finish=step===path.length-1?" Solved! A is at the three notches.":"";
      frames.push({caption:"Slide "+letter+" "+direction+" one square to "+location+"."+finish,parts:next});
    });
    return frames;
  }
  engines.sliders={
    title:"Sliders", subtitle:"Clear a lane", solve, limits, distances, hasSealedColumn,
    fields:[["side","Board side (cells)",4,9],["count","Total bars",3,26],
      ["long","Three-cell bars",0,20],["four","Four-cell bars",0,14],
      ["blocked","Min bars blocking A",1,7],
      ["minimum","Minimum slides",2,100],["maximum","Max slides (0 = any)",0,100]],
    printFields:[["pitch","Cell width (mm)",12,26,0.5],["gap","Piece gap (mm)",0.2,1,0.05],
      ["depth","Bar height (mm)",5,14,0.5],["floor","Tray floor (mm)",1.6,4,0.2]],
    defaults:(level,size)=>({side:6,count:11,long:4,four:0,blocked:1,minimum:2,maximum:0,
      pitch:[14,18,23][size],gap:0.5,depth:8,floor:2.4}),
    build(params,level,seed) {
      const {side:n,pitch:p,gap,depth:h,floor}=params;
      const {bars,start,path}=select(params,level,seed);
      const rim=h-2, row=bars[0][1];
      const parts=[G.part("Tray",markedTray(n,p,row,start[0],floor,rim),dark,[0,0,(floor+rim)/2])];
      bars.forEach(([axis,lane,length],i)=>{
        const mid=start[i]+length/2, vertical=axis==="y";
        const x=vertical?lane+0.5:mid, y=vertical?mid:lane+0.5;
        parts.push(G.part(i?label(i):"A with grip",piece(length,p,gap,h,!i),
          i?colors[1+(i-1)%(colors.length-1)]:colors[0],
          [(x-n/2)*p,(n/2-y)*p,floor+(h+(i?0:2))/2],vertical?Math.PI/2:0));
      });
      const from="row "+(row+1)+", columns "+(start[0]+1)+" and "+(start[0]+2);
      const to="row "+(row+1)+", columns "+(n-1)+" and "+n;
      const startText="Turn the three finish notches to the right and lay A horizontally in "+from+". Center its raised grip directly below the top notch and level with the left notch.";
      const winText="Win when the grip bar A rests inside the tray at the three right-hand notches in "+to+". Other bars may finish anywhere.";
      return {parts,layout:{side:n,bars:bars.map(b=>b.slice()),start:start.slice()},path:path.map(a=>a.slice()),
        startText,winText,walkthrough:replay(parts,bars,start,path,p,startText),
        reusable:reusable(params),difficulty:{value:path.length,unit:"slides",metric:"Shortest solution"},
        metric:[path.length,"slides"],secondary:[bars.length,"bars"],
        rules:startText+" Count from 1 at the top left. Match the other bars to Start, one bar per letter. Slide one bar one square along its length each turn. No lifting, turning or changing lanes. Win when A reaches the three notches in "+to+". Keep A inside the tray. Other bars may finish anywhere.",
        diagrams:[diagram(n,bars,start),diagram(n,[bars[0]],[n-2])],
        print:"Print the tray open side up and the bars flat with A’s grip up. Keep all parts at 100% scale. The two wide single notches locate A’s starting grip. The three narrow ones mark the finish. Each square is "+p+" mm wide. Count each bar’s squares in the diagram. Its length is that many squares minus a "+gap+" mm gap. Align the bars by hand.",
        solution:startText+" Each slide is "+p+" mm.\n\n"+path.map(pair=>pair.join(" ")).join(", ")+".\n\nFinish A at the three notches in "+to+"."
      };
    }
  };
})();
