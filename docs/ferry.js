// research/ferry.md — exact cover, followed by reverse unit-slide BFS.
(() => {
  "use strict";
  const {engines,colors,dark,choose}=PuzzleLab, G=PuzzleGeometry;
  const shapes={D:["XX"], A:["XXX"], B:["XX","X."], L:["XX","X.","X."],
    O:["XX","XX"], T:["X.","XX","X."], P:["XX","XX",".X"], S:[".XX","XX."], I:["XXXX"]};
  const kits={Ferry:"DABLOT",Bend:"DABLOS",Beam:"DABILT"};
  const moveNames=["right","left","down","up"];
  const full=(1<<25)-1;
  function cells(mask) { return G.range(25).filter(i=>mask&(1<<i)).map(i=>[i%5,Math.floor(i/5)]); }
  function placements(piece) {
    let shape=[];
    shapes[piece].forEach((row,y)=>Array.from(row).forEach((s,x)=>{ if(s==="X") shape.push([x,y]); }));
    const result=new Set();
    for (let i=0;i<8;i++) {
      const left=Math.min(...shape.map(p=>p[0])), top=Math.min(...shape.map(p=>p[1]));
      shape=shape.map(([x,y])=>[x-left,y-top]);
      const w=Math.max(...shape.map(p=>p[0])),h=Math.max(...shape.map(p=>p[1]));
      for (let x=0;x<5-w;x++) for(let y=0;y<5-h;y++)
        result.add(shape.reduce((s,[a,b])=>s|(1<<(a+x+5*(b+y))),0));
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
  const grid=(masks,labels)=>G.range(5).map(y=>G.range(5).map(x=>{
    const i=masks.findIndex(m=>m&(1<<(x+5*y)));
    return i<0?".":labels[i];
  }).join("")).join("\n");
  // Match the key about its bounding-box center in the same order as
  // G.assemble: flip about X first, then turn counterclockwise about Z.
  function keyPose(key,start,goal,pitch) {
    function centered(mask) {
      const xy=cells(mask).map(([x,y])=>[x-2,2-y,0]);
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
  function walkthrough(parts,{start,goal,path},pitch) {
    const [tray,key]=parts;
    const steps=[{caption:"Pack the tray as shown, with the gold key P in its starting position.",parts}];
    function place(i,part,caption) {
      const next=steps.at(-1).parts.slice();
      next[i]=part;
      steps.push({caption,parts:next});
    }
    place(1,{...key,center:[(tray.size[0]+key.size[0])/2+pitch/2,0,key.size[2]/2]},
      "Lift out P and set it beside the tray. Leave every other piece in place.");
    for (const [id,d] of path) {
      const i=parts.findIndex(part=>part.name===id);
      const part=steps.at(-1).parts[i], [x,y,z]=part.center;
      const center=[x+pitch*[1,-1,0,0][d],y+pitch*[0,0,-1,1][d],z];
      place(i,{...part,center},"Slide "+id+" one square "+moveNames[d]+".");
    }
    const finish=keyPose(key,start,goal,pitch);
    place(1,finish.part,finish.caption);
    return steps;
  }
  engines.ferry={
    title:"Ferry", subtitle:"Pack & slide", catalog,
    fields:[["kit","Piece set",Object.keys(kits)],["packing","Viable packings",["One","Any"]],
      ["minimum","Minimum slides",1,40],["maximum","Maximum slides",1,40],
      ["minMovers","Distinct sliders on route (min)",1,6],
      ["minNewSquares","New squares for P (min)",1,5]],
    printFields:[["pitch","Cell width (mm)",12,30,0.5],["gap","Piece gap (mm)",0.2,1,0.05],
      ["depth","Piece height (mm)",5,14,0.5],["floor","Tray floor (mm)",1.6,4,0.2]],
    defaults:(level,size)=>({kit:"Ferry",packing:"One",minimum:1,maximum:40,minMovers:1,minNewSquares:1,
      pitch:[14,18,23][size],gap:0.5,depth:8,floor:2.4}),
    build({kit,packing,minimum,maximum,minMovers=1,minNewSquares=1,pitch:p,gap,depth:h,floor},level,seed) {
      if (minimum>maximum) throw Error("Minimum slides cannot exceed maximum slides.");
      if (minMovers>maximum) throw Error("Allow at least one slide per distinct slider.");
      const viable=catalog(kit).filter(a=>(packing==="Any" || a.count===1) &&
        a.path.length>=minimum && a.path.length<=maximum &&
        a.movers>=minMovers && a.newSquares>=minNewSquares);
      const a=choose(viable,level,seed,x=>x.path.length);
      const pieces="P"+kits[kit], masks=[a.start,...a.packing], rim=h-2;
      const parts=[G.part("Tray",G.tray(5*p,5*p,floor,rim,2.6),dark,[0,0,(floor+rim)/2])];
      masks.forEach((mask,i)=>{
        const xy=cells(mask).map(([x,y])=>[x,4-y,0]);
        const mesh=G.blocks(xy,p,gap,h);
        const {lo,hi}=G.bounds(mesh.v);
        parts.push(G.part(i?pieces[i]:"Key P",mesh,colors[i],
          [(lo[0]+hi[0]-5*p)/2,(lo[1]+hi[1]-5*p)/2,floor+h/2]));
      });
      return {parts,layout:{pieces,start:a.start,goal:a.goal,packing:a.packing},
        startText:"Pack the tray as shown, then lift out the gold key P. Slide one piece one square at a time without turning or lifting it.",
        winText:"Make room for P in the position shown. You can turn or flip P before putting it back.",
        walkthrough:walkthrough(parts,a,p),
        metric:[a.path.length,"slides"],secondary:[a.count+" / "+a.total,"viable starts"],
        rules:"Seat key P as shown on the left. Pack the rest, turning or flipping freely. Lift only P. Slide one piece one square at a time, without turning or lifting. Fit P into the target on the right. For the sliding challenge alone, start from the assembled preview.",
        diagrams:[grid([a.start],"P"),grid([a.goal],"P")],
        print:"Print flat. The tall pieces stand 2 mm above the rim. Push them along the grid by hand. The listed gap is between neighboring parts, with half that at each tray wall.",
        solution:"Starting arrangement\n"+grid(masks,pieces)+"\n\nLift P. "+a.path.map(([id,d])=>id+" "+moveNames[d]).join(", ")+". Seat P at the target.",
        path:a.path};
    }
  };
})();
