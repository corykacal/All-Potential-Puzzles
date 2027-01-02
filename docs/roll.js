// Roll · grow a new bridge network and measure its one-to-six challenge.
// Based on the cube frame construction in research/puzzles/rolling_mission.md.
(() => {
  "use strict";
  const G=PuzzleGeometry, {engines,random,colors,dark}=PuzzleLab;
  const delta={N:[0,1],E:[1,0],S:[0,-1],W:[-1,0]};
  const direction={N:"away from you",S:"toward you",E:"right",W:"left"};
  const opposite={N:"S",S:"N",E:"W",W:"E"};
  const deck=5.2, home=[3,5,1];
  // Keep the three-lane, two-face puzzle for recipes made before the
  // one-to-six board. Its track and start orientations are fixed by v1.
  const lanes=["NENESEES","EEEE","SEESEENN"];
  const graph=new Map();
  function join(a,b,d) {
    if (!graph.has(a)) graph.set(a,new Map());
    graph.get(a).set(d,b);
  }
  for (const lane of lanes) {
    let at=0;
    for (const d of lane) {
      const [x,y]=delta[d], next=at+x+10*y;
      join(at,next,d);
      join(next,at,opposite[d]);
      at=next;
    }
  }
  // East, north and top faces determine the complete orientation.
  function tip([x,y,z],d) {
    switch (d) {
      case "N": return [x,z,7-y];
      case "S": return [x,7-z,y];
      case "E": return [z,y,7-x];
      case "W": return [7-z,y,x];
    }
    throw Error("Choose a direction along a bridge.");
  }
  function search(start) {
    const queue=[{at:0,face:start,word:"",ways:1}], seen=new Map([["0,"+start,queue[0]]]);
    for (const node of queue) for (const [d,at] of graph.get(node.at)) {
      const face=tip(node.face,d), key=at+","+face, old=seen.get(key);
      if (!old) {
        const next={at,face,word:node.word+d,ways:node.ways};
        seen.set(key,next);
        queue.push(next);
      } else if (old.word.length===node.word.length+1) old.ways+=node.ways;
    }
    return queue.filter(s=>s.at===4);
  }
  const frames=[home];
  for (const frame of frames) for (const d of ["E","N"]) {
    const f=tip(frame,d);
    if (!frames.some(a=>a.join()===f.join())) frames.push(f);
  }
  function solve(start,goal) {
    if (!frames.some(a=>a.join()===start.join())) throw Error("Invalid starting faces.");
    const answer=search(start).find(q=>q.face.join()===goal.join());
    if (!answer) throw Error("That face combination cannot reach the finish.");
    return answer.word.split("");
  }

  // Number squares from the top left. Each live bridge is a pair of
  // opposite bits, so exploring in reverse is always legal.
  const side=5, from=10, to=14, cells=side*side;
  const steps=[1,-1,side,-side], names="EWSN", grid=[];
  for (let i=0;i<cells;i++) {
    if (i%side<side-1) grid.push([i,i+1,0]);
    if (i<cells-side) grid.push([i,i+side,2]);
  }
  function connect(track,a,b,d) {
    track[a]|=1<<d;
    track[b]|=1<<(d^1);
  }
  function grow(rand,loops) {
    // Shuffle the grid edges, build a random spanning tree, then open
    // extra links to let the die reorient. Peel off dead-end branches:
    // backing out of a tree always undoes every roll made on entry.
    const pool=grid.slice(), parent=G.range(cells), track=new Uint8Array(cells), spare=[];
    function root(i) {
      while (i!==parent[i]) i=parent[i]=parent[parent[i]];
      return i;
    }
    for (let i=pool.length-1;i>=0;i--) {
      const j=rand(i+1), [a,b,d]=pool[j];
      pool[j]=pool[i];
      const u=root(a),v=root(b);
      if (u===v) {spare.push([a,b,d]);continue;}
      parent[u]=v;
      connect(track,a,b,d);
    }
    while (loops-->0) connect(track,...spare.pop());
    let size=cells;
    for (let i=0;i<cells;i++) {
      let at=i;
      while (at!==from && at!==to && track[at] && !(track[at]&(track[at]-1))) {
        const d=31-Math.clz32(track[at]);
        track[at]=0;
        at+=steps[d];
        track[at]&=~(1<<(d^1));
        size--;
      }
    }
    return size>=14?track:null;
  }

  // Only the location of the one-pip face matters. East, west, north,
  // south, up, down encode its six possibilities. Every move permutes
  // these six independently of the die's starting yaw. Six is up iff
  // one is down. A search over these states preserves every winning word.
  const turn=[[5,4,2,3,0,1],[4,5,2,3,1,0],[0,1,4,5,3,2],[0,1,5,4,2,3]];
  function route(track) {
    const start=6*from+4, end=6*to+5;
    const queue=[start], distance=new Int16Array(cells*6).fill(-1);
    const ways=new Float64Array(cells*6), parent=new Int16Array(cells*6);
    distance[start]=0; ways[start]=1;
    let walk;
    for (const current of queue) {
      const at=Math.floor(current/6), face=current%6, cost=distance[current];
      if (at===to && walk===undefined) walk=cost;
      if (current===end) {
        const path=[];
        for (let i=end;i!==start;i=parent[i])
          path.push(names[steps.indexOf(Math.floor(i/6)-Math.floor(parent[i]/6))]);
        return {walk,path:path.reverse(),ways:ways[end]};
      }
      for (let d=0;d<4;d++) if (track[at]&(1<<d)) {
        const next=6*(at+steps[d])+turn[d][face];
        if (distance[next]===-1) {
          distance[next]=cost+1; parent[next]=current;
          queue.push(next);
        }
        if (distance[next]===cost+1) ways[next]+=ways[current];
      }
    }
  }

  function solveBoard(layout) {
    const track=new Uint8Array(cells);
    for (const [a,b] of layout.edges) {
      const d=steps.indexOf(b-a);
      if (!Number.isInteger(a) || !Number.isInteger(b) || a<0 || b>=cells ||
          !(d===2 || (d===0 && b%side))) throw Error("Choose a bridge between adjacent squares.");
      connect(track,a,b,d);
    }
    const answer=route(track);
    if (!answer) throw Error("Six cannot finish on top on this track.");
    return answer.path;
  }

  const recent=new Map();
  function design(seed,rolls) {
    if (!Number.isInteger(rolls) || rolls<8 || rolls>32 || rolls%2)
      throw Error("Choose an even number of rolls from 8 to 32.");
    const key=seed+","+rolls;
    if (recent.has(key)) return recent.get(key);
    // The second stream is a deterministic bounded fallback. The tests
    // check seed zero for every selectable minimum, including 32.
    for (const source of [seed,0]) {
      const rand=random(source);
      for (let tries=0;tries<16384;tries++) {
        const track=grow(rand,rolls>=18?2:2+rand(4));
        if (!track) continue;
        const answer=route(track);
        // A shortest crossing must fail the face test. The player always
        // needs to work out how to change the orientation along the way.
        if (!answer || answer.path.length!==rolls || answer.walk===rolls) continue;
        const edges=grid.filter(([a,,d])=>track[a]&(1<<d)).map(([a,b])=>[a,b]);
        const result={...answer,edges};
        if (recent.size>=8) recent.delete(recent.keys().next().value);
        recent.set(key,result);
        return result;
      }
    }
    throw Error("No track matches that distance.");
  }
  function nextSeed({rolls},current,fresh) {
    // A different canonical solution requires different bridges. Even
    // if two candidates repeat, 0 and 1 differ at every distance.
    const old=design(current,rolls).path.join("");
    return [fresh,(fresh+1)%1000000,0,1].find(seed=>design(seed,rolls).path.join("")!==old);
  }

  const marks={offset:.25,one:.12,six:.085,pad:.41,bridge:.19,half:2.7};
  // Join each patch perimeter to a beveled, round pip. Include every
  // grid cut on the perimeter so the adjacent pads and bridges stay welded.
  function pip(m,p,X,Y,cx,cy,r) {
    const low=X[0],high=X.at(-1),bottom=Y[0],top=Y.at(-1);
    const border=[...X.slice(0,-1).map(x=>[x,bottom]),...Y.slice(0,-1).map(y=>[high,y]),
      ...X.slice(1).reverse().map(x=>[x,top]),...Y.slice(1).reverse().map(y=>[low,y])];
    const angle=([x,y])=>Math.atan2(y-cy,x-cx);
    const point=([x,y])=>[x*p,y*p,deck];
    const ring=(a,inner=false)=>{
      const radius=inner?r-.028:r;
      return [(cx+radius*Math.cos(a))*p,(cy+radius*Math.sin(a))*p,deck-(inner ? .85 : 0)];
    };
    for (let i=0;i<border.length;i++) {
      const a=border[i], b=border[(i+1)%border.length];
      const start=angle(a), sweep=(angle(b)-start+G.tau)%G.tau;
      const n=2*Math.ceil(sweep*2);
      const arc=G.range(n+1).map(k=>start+sweep*k/n);
      m.tri(point(a),point(b),ring(arc[n/2]));
      for (let j=0;j<n;j++) {
        const u=ring(arc[j]), v=ring(arc[j+1]);
        const w=ring(arc[j],true), z=ring(arc[j+1],true);
        m.tri(point(j<n/2?a:b),v,u);
        m.quad(u,v,z,w);
        m.tri(w,z,[cx*p,cy*p,deck-.85]);
      }
    }
  }

  // Raised squares touch only via narrower bridges at the rolling plane.
  // All other faces are lower. A die can pivot about a full-width edge
  // with its middle section supported by the bridge for the entire tip.
  function board(p,edges) {
    const pads=[], m=new G.Mesh();
    if (edges) {
      const {pad,bridge}=marks;
      for (const cell of new Set(edges.flat())) pads.push([cell%side-2,2-Math.floor(cell/side),pad,pad]);
      for (const [a,b] of edges) {
        const x=a%side-2,y=2-Math.floor(a/side);
        pads.push(b-a===1?[x+.5,y,.5-pad,bridge]:[x,y-.5,bridge,.5-pad]);
      }
    } else for (const [at,links] of graph) {
      const y=Math.round(at/10), x=at-10*y-2;
      pads.push([x,y,.41,.41]);
      if (links.has("E")) pads.push([x+.5,y,.09,.19]);
      if (links.has("N")) pads.push([x,y+.5,.19,.09]);
    }
    const notches=[-.29,0,.29];
    const cuts=axis=>{
      const values=[-marks.half,marks.half];
      for (const r of pads) for (const sign of [-1,1])
        values.push(r[axis]+sign*r[axis+2]);
      if (edges) values.push(...(axis?[-marks.offset/2,marks.offset/2]:[2]));
      else if (axis) for (const y of notches) values.push(y-.105,y,y+.105);
      return [...new Set(values.map(v=>Math.round(v*1000)/1000))].sort((a,b)=>a-b);
    };
    const X=cuts(0), Y=cuts(1);
    const height=X.slice(1).map((x,i)=>Y.slice(1).map((y,j)=>
      pads.some(([a,b,w,h])=>Math.abs((X[i]+x)/2-a)<w && Math.abs((Y[j]+y)/2-b)<h)?deck:2.8));
    // The original track has a single rim cut on the left and three on the right.
    function point([x,y],z) {
      if (!edges && z===2.8 && (x===-2.7 && y===0 || x===2.7 && notches.includes(y))) z=1.1;
      return [x*p,y*p,z];
    }
    height.forEach((row,i)=>row.forEach((z,j)=>{
      const a=X[i], b=X[i+1], c=Y[j], e=Y[j+1];
      const corners=[[a,c],[b,c],[b,e],[a,e]];
      const marked=edges && Math.abs(Math.abs((a+b)/2)-2)<marks.pad && Math.abs((c+e)/2)<marks.pad;
      if (!marked) m.quad(...corners.map(q=>point(q,z)));
      m.quad(...corners.map(q=>point(q,0)).reverse());
      [row[j-1],height[i+1]?.[j],row[j+1],height[i-1]?.[j]].forEach((lo=0,k)=>{
        if (lo>=z) return;
        const u=corners[k],v=corners[(k+1)%4];
        m.quad(point(u,lo),point(v,lo),point(v,z),point(u,z));
      });
    }));
    if (edges) {
      const {pad,offset,one,six}=marks;
      const xs=(a,b)=>X.filter(x=>x>=a && x<=b), ys=(a,b)=>Y.filter(y=>y>=a && y<=b);
      pip(m,p,xs(-2-pad,-2+pad),ys(-pad,pad),-2,0,one);
      const rows=[-pad,-offset/2,offset/2,pad];
      for (const s of [-1,1]) for (let row=0;row<3;row++)
        pip(m,p,s<0?xs(2-pad,2):xs(2,2+pad),ys(rows[row],rows[row+1]),
          2+s*offset,(row-1)*offset,six);
    }
    return m;
  }

  // One indexed shell. Divide every side into nine equal square patches.
  // The same edge subdivisions on all six faces keep the corners welded.
  function die(p) {
    const m=new G.Mesh(), r=p/2;
    for (let axis=0;axis<3;axis++) for (const s of [-1,1]) {
      const n=s>0?home[axis]:7-home[axis];
      const dots=[[],[4],[0,8],[0,4,8],[0,2,6,8],[0,2,4,6,8],[0,2,3,5,6,8]][n];
      for (let k=0;k<9;k++) {
        const cx=(k%3-1)*p/3, cy=(Math.floor(k/3)-1)*p/3;
        const point=(x,y,depth=0)=>{
          const v=[];
          v[axis]=s*(r-depth); v[(axis+1)%3]=cx+x; v[(axis+2)%3]=s*(cy+y);
          return v;
        };
        const ring=G.range(16).map(i=>{
          const a=i*G.tau/16, x=Math.cos(a), y=Math.sin(a);
          const b=p/6/Math.max(Math.abs(x),Math.abs(y));
          return [point(b*x,b*y),point(.109*p*x,.109*p*y),point(.079*p*x,.079*p*y,.85)];
        });
        for (let i=0;i<16;i++) {
          const [a,b,c]=ring[i], [d,e,f]=ring[(i+1)%16];
          if (dots.includes(k)) {
            m.quad(a,d,e,b);
            m.quad(b,e,f,c);
            m.tri(c,f,point(0,0,.85));
          } else m.tri(a,d,point(0,0));
        }
      }
    }
    return m;
  }

  function orient(tile,face,x,y) {
    const p=tile.size[0];
    const permutation=face.map(n=>home.indexOf(n)>=0?home.indexOf(n):home.indexOf(7-n));
    return {...tile,center:[x*p,y*p,deck+p/2],v:tile.v.map(q=>
      permutation.map((i,k)=>home[i]===face[k]?q[i]:p-q[i]))};
  }
  function pose(result,step,t) {
    const after=result.walkthrough[step].parts;
    if (!step || t>=1) return after;
    const before=result.walkthrough[step-1].parts;
    if (t<=0) return before;
    const [base,tile]=before, [u,v]=delta[result.path[step-1]], r=tile.size[0]/2;
    const a=Math.PI/2*t*t*(3-2*t), c=Math.cos(a), s=Math.sin(a);
    // Rotate around the shared bottom edge. The center rises by
    // (sqrt(2)-1) half-widths halfway through a quarter turn.
    const advance=r*(1-c+s);
    const center=[tile.center[0]+u*advance,tile.center[1]+v*advance,deck+r*(s+c)];
    const vertices=tile.v.map(([x,y,z])=>{
      const along=(x-r)*u+(y-r)*v;
      const shift=(c-1)*along+s*(z-r);
      return [x+u*shift,y+v*shift,r+c*(z-r)-s*along];
    });
    return [base,{...tile,center,v:vertices}];
  }
  const describe=f=>f[2]+" on top and "+(7-f[1])+" facing you";
  const fields=[["rolls","Shortest solution (rolls)",4,32,4]];
  const scores=[4,8,16,20,24,32];
  const legacy={
    title:"Roll",subtitle:"Match the die",fields,generationFields:fields,
    printFields:[["pitch","Die edge (mm)",18,30]],
    defaults:(level,size)=>({rolls:[8,16,20,32][level],pitch:[18,22,28][size]}),
    limits:()=>({rolls:{values:scores}}),
    solve,tip,pose,
    build({rolls,pitch},level,seed) {
      const rand=random(seed), start=frames[rand(frames.length)].slice();
      const choices=search(start).filter(s=>s.word.length===rolls);
      if (!choices.length) throw Error("Choose 4, 8, 16, 20, 24 or 32 rolls.");
      const {face:goal,word,ways}=choices[rand(choices.length)], path=word.split("");
      const base=G.part("Track",board(pitch),dark,[0,0,deck/2]);
      const tile=G.part("Die",die(pitch),colors[0],[-2*pitch,0,deck+pitch/2]);
      const startText="Put the single notch on the left. Start beside it with "+describe(start)+".";
      const winText="Reach the three notches on the right with "+describe(goal)+".";
      let x=-2,y=0,face=start;
      const frame=caption=>({parts:[base,orient(tile,face,x,y)],caption,duration:780});
      const walkthrough=[frame(startText)];
      for (const d of path) {
        x+=delta[d][0]; y+=delta[d][1]; face=tip(face,d);
        walkthrough.push(frame("Roll "+direction[d]+". "+describe(face)+"."));
      }
      walkthrough.at(-1).caption+=" Both faces match. You win!";
      return {parts:[base,tile],layout:{start,goal},path,walkthrough,reusable:true,
        metric:[rolls,"rolls"],secondary:[ways,ways===1?"shortest path":"shortest paths"],
        difficulty:{metric:"Shortest solution",value:rolls,unit:"rolls"},difficultyNote:"Exact minimum on the same track. Every turn counts, including backtracking.",
        startText,winText,setupText:startText,diagrams:[describe(start),describe(goal)],
        rules:"Tip over one edge onto the next connected square. You may go back. Never slide, spin or lift the die. Only the narrow bridges connect squares.",
        print:"Print the track flat and the die on one face. The die edge must match the track pitch. Check the shallow pip bridges in your slicer. Rub contrasting paint into the dots if desired.",
        solution:path.map((d,i)=>(i+1)+". Roll "+direction[d]+".").join("\n")};
    }
  };

  const controls=[["rolls","Shortest solution (rolls)",8,32,2]];
  engines.roll={
    title:"Roll",subtitle:"One up to six up",fields:controls,generationFields:controls,
    printFields:legacy.printFields,defaults:legacy.defaults,tip,pose,solve:solveBoard,legacy,marks,nextSeed,
    build({rolls,pitch},level,seed) {
      const chosen=design(seed,rolls);
      const edges=chosen.edges.map(pair=>pair.slice()), path=chosen.path.slice();
      const base=G.part("Track",board(pitch,edges),dark,[0,0,deck/2]);
      const tile=G.part("Die",die(pitch),colors[0],[-2*pitch,0,deck+pitch/2]);
      const startText="Put the die on the single dot with 1 on top. Any side can face you.";
      const winText="Land on the six dots with 6 on top.";
      let x=-2,y=0,face=home.slice();
      const frame=caption=>({parts:[base,orient(tile,face,x,y)],caption,duration:780});
      const walkthrough=[frame(startText)];
      for (const d of path) {
        x+=delta[d][0]; y+=delta[d][1]; face=tip(face,d);
        walkthrough.push(frame("Roll "+direction[d]+"."));
      }
      walkthrough.at(-1).caption+=" Six on top. You win!";
      const layout={generated:true,side,from,to,edges,start:home.slice(),goal:face};
      return {parts:[base,tile],layout,path,walkthrough,reusable:false,
        metric:[rolls,"rolls"],secondary:[chosen.ways,chosen.ways===1?"shortest path":"shortest paths"],
        difficulty:{metric:"Shortest solution",value:rolls,unit:"rolls"},
        difficultyNote:"The shortest crossing takes "+chosen.walk+" rolls. Finishing with 6 on top takes "+rolls+".",
        startText,winText,setupText:startText,diagrams:["One dot, 1 up","Six dots, 6 up"],
        rules:"Tip the die over one edge at a time. Cross only the narrow bridges. You can roll back. No lifting, sliding or spinning.",
        print:"Print the track flat and the die on one face. The die edge must match the track pitch. Check the shallow pip bridges in your slicer. A new challenge needs a new track. Reuse the die at the same pitch.",
        solution:"Put the single dot on the left. Start with 1 up.\n\n"+
          path.map((d,i)=>(i+1)+". Roll "+direction[d]+".").join("\n")};
    }
  };
})();
