// Roll · two eight-roll lanes and a straight crossing on a single board.
// Based on the cube frame construction in research/rolling_mission.md.
(() => {
  "use strict";
  const G=PuzzleGeometry, {engines,random,colors,dark}=PuzzleLab;
  const lanes=["NENESEES","EEEE","SEESEENN"];
  const delta={N:[0,1],E:[1,0],S:[0,-1],W:[-1,0]};
  const direction={N:"away from you",S:"toward you",E:"right",W:"left"};
  const opposite={N:"S",S:"N",E:"W",W:"E"};
  const deck=5.2, home=[3,5,1];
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

  // Raised squares touch only via narrower bridges at the rolling plane.
  // All other faces are lower. A die can pivot about a full-width edge
  // with its middle section supported by the bridge for the entire tip.
  function board(p) {
    const pads=[], m=new G.Mesh();
    for (const [at,links] of graph) {
      const y=Math.round(at/10), x=at-10*y-2;
      pads.push([x,y,.41,.41]);
      if (links.has("E")) pads.push([x+.5,y,.09,.19]);
      if (links.has("N")) pads.push([x,y+.5,.19,.09]);
    }
    const marks=[-.29,0,.29];
    const cuts=axis=>{
      const values=[-2.7,2.7];
      for (const r of pads) for (const sign of [-1,1])
        values.push(r[axis]+sign*r[axis+2]);
      if (axis) for (const y of marks) values.push(y-.105,y,y+.105);
      return [...new Set(values.map(v=>Math.round(v*1000)/1000))].sort((a,b)=>a-b);
    };
    const X=cuts(0), Y=cuts(1);
    const height=X.slice(1).map((x,i)=>Y.slice(1).map((y,j)=>
      pads.some(([a,b,w,h])=>Math.abs((X[i]+x)/2-a)<w && Math.abs((Y[j]+y)/2-b)<h)?deck:2.8));
    // One tactile cut on the left and three on the right.
    function point([x,y],z) {
      if (z===2.8 && (x===-2.7 && y===0 || x===2.7 && marks.includes(y))) z=1.1;
      return [x*p,y*p,z];
    }
    height.forEach((row,i)=>row.forEach((z,j)=>{
      const a=X[i], b=X[i+1], c=Y[j], e=Y[j+1];
      const corners=[[a,c],[b,c],[b,e],[a,e]];
      m.quad(...corners.map(q=>point(q,z)));
      m.quad(...corners.map(q=>point(q,0)).reverse());
      [row[j-1],height[i+1]?.[j],row[j+1],height[i-1]?.[j]].forEach((lo=0,k)=>{
        if (lo>=z) return;
        const u=corners[k],v=corners[(k+1)%4];
        m.quad(point(u,lo),point(v,lo),point(v,z),point(u,z));
      });
    }));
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
  engines.roll={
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
})();
