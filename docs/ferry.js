// research/puzzles/ferry.md — exact cover, followed by reverse unit-slide BFS.
(() => {
  "use strict";
  const {engines,colors,dark,random}=PuzzleLab, G=PuzzleGeometry;
  const shapes={D:["XX"], A:["XXX"], B:["XX","X."], L:["XX","X.","X."],
    O:["XX","XX"], T:["X.","XX","X."], P:["XX","XX",".X"], S:[".XX","XX."], I:["XXXX"]};
  const kits={Ferry:"DABLOT",Bend:"DABLOS",Beam:"DABILT"};
  const moveNames=["right","left","down","up"];
  const full=(1<<25)-1;
  // A generated board needs up to 49 bits. Keep recipes JSON-safe and avoid
  // truncating these masks with JS's 32-bit bitwise operators.
  function cells(mask,n=5) {
    return G.range(n*n).filter(i=>Math.floor(mask/2**i)%2).map(i=>[i%n,Math.floor(i/n)]);
  }
  function placements(piece,n=5) {
    let shape=[];
    shapes[piece].forEach((row,y)=>Array.from(row).forEach((s,x)=>{ if(s==="X") shape.push([x,y]); }));
    const result=new Set();
    for (let i=0;i<8;i++) {
      const left=Math.min(...shape.map(p=>p[0])), top=Math.min(...shape.map(p=>p[1]));
      shape=shape.map(([x,y])=>[x-left,y-top]);
      const w=Math.max(...shape.map(p=>p[0])),h=Math.max(...shape.map(p=>p[1]));
      for (let x=0;x<n-w;x++) for(let y=0;y<n-h;y++)
        result.add(shape.reduce((s,[a,b])=>s+2**(a+x+n*(b+y)),0));
      shape=shape.map(([x,y])=>i===3?[-x,y]:[-y,x]);
    }
    return [...result];
  }
  function enumerate(kit) {
    const pieces=Array.from(kits[kit]), choices=G.range(25).map(()=>[]);
    const neighbors=new Map(), berth=new Map(), answers=[];
    pieces.forEach((piece,i)=>{
      for (const mask of placements(piece)) {
        const xy=cells(mask);
        for (const [x,y] of xy) choices[x+5*y].push([i,mask]);
        const moves=[];
        for (const [d,delta] of [1,-1,5,-5].entries()) {
          if (xy.some(([x,y])=>[x===4,x===0,y===4,y===0][d])) continue;
          moves.push([d,delta>0?mask<<delta:mask>>-delta]);
        }
        neighbors.set(mask,moves);
      }
    });
    const state=pieces.map(()=>0);
    function cover(empty,group) {
      if (!empty) { group.push(state.slice()); return; }
      const first=31-Math.clz32(empty&-empty);
      for (const [i,mask] of choices[first]) if (!state[i] && (empty&mask)===mask) {
        state[i]=mask;
        cover(empty^mask,group);
        state[i]=0;
      }
    }
    for (const key of placements("P")) {
      const group=[];
      cover(full^key,group);
      if (group.length) berth.set(key,group);
    }
    for (const [goal,finishes] of berth) {
      const queue=finishes.map(s=>({s,empty:goal,d:0})), seen=new Set(finishes.map(s=>s.join()));
      const hits=new Map();
      for (const node of queue) {
        const {s,empty,d}=node;
        if (empty!==goal && berth.has(empty)) {
          if (!hits.has(empty)) hits.set(empty,{node,count:0});
          hits.get(empty).count++;
        }
        for (let i=0;i<s.length;i++) {
          const free=empty|s[i];
          for (const [direction,mask] of neighbors.get(s[i])) if ((free&mask)===mask) {
            const next=s.slice(); next[i]=mask;
            const id=next.join();
            if (seen.has(id)) continue;
            seen.add(id); queue.push({s:next, empty:free^mask,d:d+1,parent:node,i,direction:direction^1});
          }
        }
      }
      for (const [start,{node,count}] of hits) {
        const path=[];
        for (let p=node;p.parent;p=p.parent) path.push([pieces[p.i],p.direction]);
        // These describe the selected shortest route and the two key masks.
        // Tied routes may slide different sets of pieces.
        const movers=new Set(path.map(([id])=>id)).size;
        const newSquares=cells(goal&~start).length;
        answers.push({start,goal,packing:node.s,count,total:berth.get(start).length,path,movers,newSquares});
      }
    }
    return answers;
  }
  const cache=new Map();
  function catalog(kit) {
    if (!cache.has(kit)) cache.set(kit,enumerate(kit));
    return cache.get(kit);
  }
  // A reusable catalog lid covers a single fixed P berth in the upper
  // left: XXX over XX. All three 5×5 kits can reach this exact opening.
  function candidates(kit,side,count,seed,lid) {
    if (kit==="Generated") return generateKit(side,count,seed);
    return lid?catalog(kit).filter(a=>a.goal===103):catalog(kit);
  }
  // Build a random spanning forest of the cells outside the key. Each merge
  // joins edge neighbors, so every final component is one printable slider.
  function tile(n,count,berths,rand,mode) {
    const width=4+rand(n-3), symmetry=rand(8);
    function at(x,y) {
      if (symmetry&1) x=n-1-x;
      if (symmetry&2) y=n-1-y;
      return symmetry&4 ? y+x*n : x+y*n;
    }
    const start=mode===0?[at(0,0),at(1,0),at(0,1),at(1,1),at(1,2)]
      .reduce((s,i)=>s+2**i,0):berths[rand(berths.length)];
    // Some samples reserve two mobile strips. Shifting the upper two rows
    // two cells left and the third row one cell left frees another P berth.
    const strip=(x,y)=>mode===0 && x>=2 && x<width && y<3 ? (y===2?2:1) : 0;
    const edges=[], parent=G.range(n*n);
    const free=i=>!(Math.floor(start/2**i)%2);
    for(let y=0;y<n;y++) for(let x=0;x<n;x++) {
      const i=at(x,y);
      if(!free(i)) continue;
      for (const [u,v] of [[x+1,y],[x,y+1]]) {
        if(u>=n || v>=n || strip(x,y)!==strip(u,v)) continue;
        const j=at(u,v);
        if(free(j)) edges.push([i,j]);
      }
    }
    function root(i) {
      while(parent[i]!==i) i=parent[i];
      return i;
    }
    let remaining=n*n-5;
    while (remaining>count && edges.length) {
      const i=rand(edges.length), [a,b]=edges[i];
      edges[i]=edges.at(-1); edges.pop();
      const u=root(a),v=root(b);
      if (u!==v) { parent[u]=v; remaining--; }
    }
    if (remaining!==count) return;
    const groups=new Map();
    for (let i=0;i<n*n;i++) if (free(i)) {
      const id=root(i);
      groups.set(id,(groups.get(id)||0)+2**i);
    }
    return {start,packing:[...groups.values()]};
  }

  // Shortest routes from a specified packing. Index translations by the
  // top-left corner of each slider's bounding box. Only newly occupied
  // cells can collide, and the vacancy mask changes by exact addition.
  function routes(n,sample,goals,limit,answers) {
    const {start,packing}=sample, positions=[], destinations=[];
    for (const mask of packing) {
      const points=cells(mask,n), {lo,size}=G.bounds(points.map(([x,y])=>[x,y,0]));
      positions.push(lo[0]+n*lo[1]);
      const offsets=points.map(([x,y])=>x-lo[0]+n*(y-lo[1]));
      const options=[];
      for(let y=0;y<n-size[1];y++) for(let x=0;x<n-size[0];x++) {
        const index=x+n*y;
        const occupied=offsets.map(i=>index+i);
        options[index]={occupied,mask:occupied.reduce((a,i)=>a+2**i,0),moves:[]};
      }
      options.forEach(({occupied,moves},i)=>{
        for(const [d,delta] of [1,-1,n,-n].entries()) {
          const next=i+delta;
          if(!options[next] || (d<2 && Math.floor(next/n)!==Math.floor(i/n))) continue;
          const enter=options[next].occupied.filter(k=>!occupied.includes(k));
          moves.push({d,next,enter});
        }
      });
      destinations.push(options);
    }
    const id=s=>String.fromCharCode(...s);
    const seen=new Set([id(positions)]), found=new Set([start]);
    const queue=[{s:positions,empty:start,distance:0}], occupied=new Uint8Array(n*n);
    for (const node of queue) {
      const {s,empty,distance}=node;
      if (!found.has(empty) && goals.has(empty)) {
        found.add(empty);
        const path=[];
        for(let q=node;q.parent;q=q.parent) path.push([String.fromCharCode(65+q.piece),q.d]);
        const movers=new Set(path.map(([id])=>id)).size;
        const newSquares=cells(empty,n).filter(([x,y])=>!(Math.floor(start/2**(x+n*y))%2)).length;
        answers.push({...sample,goal:empty,path:path.reverse(),movers,newSquares});
      }
      // A budget cutoff omits new states. Never infer impossibility from it.
      if (distance>=40 || queue.length>=limit) continue;
      occupied.fill(0);
      for(let i=0;i<s.length;i++)
        for(const j of destinations[i][s[i]].occupied) occupied[j]=1;
      for(let i=0;i<s.length;i++) {
        const opts=destinations[i], from=opts[s[i]];
        for(const {d,next,enter} of from.moves) {
          if(enter.some(j=>occupied[j])) continue;
          const t=s.slice(); t[i]=next;
          const key=id(t);
          if(seen.has(key)) continue;
          seen.add(key);
          queue.push({s:t,empty:empty+from.mask-opts[next].mask,distance:distance+1,parent:node,piece:i,d});
        }
      }
    }
  }
  let recent;
  function generateKit(n,count,seed) {
    // Keep the large-kit search independent of difficulty. All four levels
    // choose from exactly the same set of verified shortest paths.
    const extend=n===7 && count===9;
    const id=[n,count,seed].join();
    if (recent?.id===id) return recent.answers;
    const rand=random(seed), berths=placements("P",n);
    const goals=new Set(berths), answers=[];
    for(let i=0;i<(extend?192:48);i++) {
      if (i && i%48===0 && answers.some(a=>a.path.length>16)) break;
      const sample=tile(n,count,berths,rand,i%3);
      if(sample) routes(n,sample,goals,1200,answers);
    }
    recent={id,answers};
    return answers;
  }
  // Project the solver's actual routes into the four dependent controls.
  // For a new kit or seed, repair a stale range first, then the two minimums.
  // Keep 1 available as the neutral setting for each optional minimum.
  function limits({kit,side,count,packing,minimum,maximum,minMovers,minNewSquares},level,seed,lid=false) {
    const generated=kit==="Generated";
    if (generated && (![side,count,seed].every(Number.isInteger) ||
        side<4 || side>7 || count<4 || count>11 || seed<0 || seed>999999)) return {};
    const all=candidates(kit,side,count,seed,lid);
    const pool=generated || packing==="Any"?all:all.filter(a=>a.count===1);
    if (!pool.length) return {};
    function domain(numbers) {
      const values=[...new Set(numbers)].sort((a,b)=>a-b);
      return {min:values[0],max:values.at(-1),values};
    }
    const lengths=domain(pool.map(a=>a.path.length));
    const lo=lengths.values.find(d=>d>=(minimum||1))??lengths.max;
    const hi=Math.max(lo,lengths.values.filter(d=>d<=(maximum||40)).at(-1)??lo);
    const between=a=>a.path.length>=lo && a.path.length<=hi;
    const range=pool.filter(between);
    const movers=Math.min(minMovers||1,Math.max(...range.map(a=>a.movers)));
    const eligible=range.filter(a=>a.movers>=movers);
    const squares=Math.min(minNewSquares||1,Math.max(...eligible.map(a=>a.newSquares)));
    const slides=pool.filter(a=>a.movers>=movers && a.newSquares>=squares);
    const allowed={
      minimum:domain(slides.filter(a=>a.path.length<=hi).map(a=>a.path.length)),
      maximum:domain(slides.filter(a=>a.path.length>=lo).map(a=>a.path.length)),
      minMovers:domain([1,...range.filter(a=>a.newSquares>=squares).map(a=>a.movers)]),
      minNewSquares:domain([1,...eligible.map(a=>a.newSquares)])
    };
    if (!generated) {
      const unique=slides.some(a=>a.count===1 && between(a));
      allowed.packing={values:unique?["One","Any"]:["Any"]};
    }
    return allowed;
  }
  const grid=(masks,labels,n=5)=>G.range(n).map(y=>G.range(n).map(x=>{
    const i=masks.findIndex(m=>Math.floor(m/2**(x+n*y))%2);
    return i<0?".":labels[i];
  }).join("")).join("\n");
  // The only cell with one neighbor is the tip of P. Use it to orient
  // a canonical key whose tip extends up from the right half of the body.
  function keyMesh(xy,pitch,gap,height,radius) {
    const tip=xy.find(([x,y])=>xy.filter(([u,v])=>Math.abs(u-x)+Math.abs(v-y)===1).length===1);
    const {lo,hi}=G.bounds(xy.filter(cell=>cell!==tip));
    const cx=(lo[0]+hi[0]+1)/2, cy=(lo[1]+hi[1]+1)/2;
    const dx=tip[0]+.5-cx,dy=tip[1]+.5-cy;
    const vertical=Math.abs(dy)>Math.abs(dx);
    const pose=([x,y])=>[cx*pitch+Math.sign(dx)*(vertical?x:y),
                         cy*pitch+Math.sign(dy)*(vertical?y:x)];
    // Split across the bore. The two cap seams cancel, leaving flat faces
    // on both sides and the same inset perimeter as a solid G.blocks key.
    const r=pitch-gap/2, ring=G.circle(radius,72);
    const upper=[[r,0],[r,r+pitch],[gap/2,r+pitch],[gap/2,r],[-r,r],[-r,0],
      ...ring.slice(0,37).reverse()];
    const lower=[[-r,0],[-r,-r],[r,-r],[r,0],ring[0],...ring.slice(36).reverse()];
    const halves=[upper.map(pose),lower.map(pose)];
    return G.bevelBoth(G.extrude(halves,height),height,halves);
  }
  // Match the key about its bounding-box center in the same order as
  // G.assemble: flip about X first, then turn counterclockwise about Z.
  function keyPose(key,start,goal,pitch,n) {
    function centered(mask) {
      const mid=(n-1)/2;
      const xy=cells(mask,n).map(([x,y])=>[x-mid,mid-y,0]);
      const {lo,hi}=G.bounds(xy);
      const cx=(lo[0]+hi[0])/2,cy=(lo[1]+hi[1])/2;
      return {cx,cy,points:xy.map(([x,y])=>[x-cx,y-cy])};
    }
    const {cx,cy,points:target}=centered(goal);
    const center=[cx*pitch,cy*pitch,key.center[2]];
    const wanted=new Set(target.map(p=>p.join()));
    const source=centered(start).points;
    for (const invert of [false,true]) {
      let points=source.map(([x,y])=>[x,invert?-y:y]);
      for (let turn=0;turn<4;turn++) {
        if (points.every(p=>wanted.has(p.join()))) {
          const action=["","Turn P 90° counterclockwise. ","Turn P 180°. ","Turn P 90° clockwise. "][turn];
          return {part:{...key,center,rotate:turn*Math.PI/2,invert},
            caption:(invert?"Flip P top to bottom. ":"")+action+"Seat P in the open space to fill the tray."};
        }
        points=points.map(([x,y])=>[-y,x]);
      }
    }
    throw Error("The key cannot match the target.");
  }
  function walkthrough(parts,{start,goal,path},pitch,n) {
    const [tray,key]=parts;
    const steps=[{caption:"Pack the tray as shown, with the gold key P in its starting position.",parts}];
    function place(i,part,caption) {
      const next=steps.at(-1).parts.slice();
      next[i]=part;
      steps.push({caption,parts:next});
    }
    place(1,{...key,center:[(tray.size[0]+key.size[0])/2+pitch/2,0,key.size[2]/2]},
      "Lift P by its round hole and set it beside the tray. Leave every other piece in place.");
    for (const [id,d] of path) {
      const i=parts.findIndex(part=>part.name===id);
      const part=steps.at(-1).parts[i], [x,y,z]=part.center;
      const center=[x+pitch*[1,-1,0,0][d],y+pitch*[0,0,-1,1][d],z];
      place(i,{...part,center},"Slide "+id+" one square "+moveNames[d]+".");
    }
    const finish=keyPose(key,start,goal,pitch,n);
    place(1,finish.part,finish.caption);
    return steps;
  }
  engines.ferry={
    title:"Ferry", subtitle:"Pack & slide", catalog, limits,
    fields:[["kit","Piece set",[...Object.keys(kits),"Generated"]],
      ["side","Board side (cells)",4,7],["count","Sliders (without P)",4,11],
      ["packing","Viable packings",["One","Any"]],
      ["minimum","Minimum slides",1,40],["maximum","Maximum slides",1,40],
      ["minMovers","Distinct sliders on route (min)",1,11],
      ["minNewSquares","New squares for P (min)",1,5]],
    printFields:[["pitch","Cell width (mm)",12,30,0.5],["gap","Piece gap (mm)",0.2,1,0.05],
      ["depth","Piece height (mm)",5,14,0.5],["floor","Tray floor (mm)",1.6,4,0.2]],
    inactive:({kit})=>kit==="Generated"?["packing"]:["side","count"],
    defaults(level,size) {
      return {kit:"Ferry",side:5,count:6,
        packing:"One",minimum:1,maximum:40,minMovers:1,minNewSquares:1,
        pitch:[14,18,23][size],gap:0.5,depth:8,floor:2.4};
    },
    build({kit,side=5,count=6,packing,minimum,maximum,minMovers=1,minNewSquares=1,pitch:p,gap,depth:h,floor},level,seed,lid=false) {
      const generated=kit==="Generated", n=generated?side:5;
      const pieces="P"+(generated?"ABCDEFGHIJK".slice(0,count):kits[kit]);
      if (minimum>maximum) throw Error("Minimum slides cannot exceed maximum slides.");
      if (minMovers>maximum) throw Error("Allow at least one slide per distinct slider.");
      if (minMovers>=pieces.length) throw Error("This kit has only "+(pieces.length-1)+" sliders. Lower the distinct slider minimum.");
      const pool=candidates(kit,n,count,seed,lid);
      const viable=pool.filter(a=>(generated || packing==="Any" || a.count===1) &&
        a.path.length>=minimum && a.path.length<=maximum &&
        a.movers>=minMovers && a.newSquares>=minNewSquares);
      if (generated && !viable.length) throw Error("No sampled Ferry route matched. Try a new seed, more sliders or wider move limits.");
      if (!viable.length) throw Error("No solution meets these filters. Broaden the range.");
      // Rank distinct BFS minima, independent of how many packings tie.
      // Exact slide limits deliberately take precedence over difficulty.
      const lengths=[...new Set(viable.map(x=>x.path.length))].sort((a,b)=>a-b);
      // A single lid opening gives very few tied starts. Allow all the
      // verified lengths in each non-overlapping quarter for more variety.
      const targets=lid && !generated && lengths.length>=4?
        lengths.slice(Math.ceil(level*lengths.length/4),Math.ceil((level+1)*lengths.length/4)):
        [lengths[Math.round(level*(lengths.length-1)/3)]];
      const choices=viable.filter(x=>targets.includes(x.path.length));
      const a=choices[random(seed)(choices.length)];
      const masks=[a.start,...a.packing], rim=h-2;
      const radius=Math.min(9,.6*p);
      const parts=[G.part("Tray",G.tray(n*p,n*p,floor,rim,2.6),dark,[0,0,(floor+rim)/2])];
      masks.forEach((mask,i)=>{
        const xy=cells(mask,n).map(([x,y])=>[x,n-1-y,0]);
        const mesh=i?G.bevelBoth(G.blocks(xy,p,gap,h),h):keyMesh(xy,p,gap,h,radius);
        const {lo,hi}=G.bounds(mesh.v);
        const color=i===0?colors[0]:colors[1+(i-1)%(colors.length-1)];
        parts.push(G.part(i?pieces[i]:"Key P",mesh,color,
          [(lo[0]+hi[0]-n*p)/2,(lo[1]+hi[1]-n*p)/2,floor+h/2]));
      });
      const layout={pieces,start:a.start,goal:a.goal,packing:a.packing};
      if (generated) layout.side=n;
      return {parts,layout,
        startText:"Pack the tray as shown, then lift the gold key P by its round hole. Slide one piece one square at a time without turning or lifting it.",
        winText:"Make room for P in the position shown. You can turn or flip P before putting it back.",
        walkthrough:walkthrough(parts,a,p,n),
        metric:[a.path.length,"slides"],secondary:generated?[count,"sliders"]:[a.count+" / "+a.total,"viable starts"],
        difficulty:{value:a.path.length,unit:"slides",metric:"Shortest solution"},
        rules:generated?"Copy the pictured starting arrangement exactly. Lift only P. Slide one piece one square at a time without turning or lifting it. Fit P into the target on the right. The minimum applies to this packing only. Other packings were not counted.":
          "Seat key P as shown on the left. Pack the rest, turning or flipping freely. Lift only P. Slide one piece one square at a time, without turning or lifting. Fit P into the target on the right. For the sliding challenge alone, start from the assembled preview.",
        diagrams:[generated?grid(masks,pieces,n):grid([a.start],"P"),grid([a.goal],"P",n)],
        print:"Print flat. Leave P’s "+Number((2*radius).toFixed(1))+" mm finger hole open so you can find and lift the key. The pieces stand 2 mm above the rim. The listed gap is between neighboring parts, with half that at each tray wall."+
          (lid && !generated?" The lid opening is the same for every catalog seed and level.":""),
        solution:"Starting arrangement\n"+grid(masks,pieces,n)+"\n\nLift P. "+a.path.map(([id,d])=>id+" "+moveNames[d]).join(", ")+". Seat P at the target.",
        path:a.path};
    }
  };
  const base=engines.ferry;
  base.lid={
    defaults:(level,size)=>({...base.defaults(level,size),packing:"Any"}),
    limits:(params,level,seed)=>limits(params,level,seed,true),
    build:(params,level,seed)=>base.build(params,level,seed,true)
  };
})();
