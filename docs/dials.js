// Synchronized radial tracks. See research/{height_bounds,dial_transfer,slot_construction}.md.
(() => {
  "use strict";
  const G=PuzzleGeometry, {engines,colors,dark,random,choose}=PuzzleLab;
  const tick=G.tau/24, start=20, axle=5, foot=3, cap=4;
  const reference=[
    {levels:[0,4,1,4,1,4,3,5], ticks:[0,3,6,9,13,15,19]},
    {levels:[0,3,2,3,2,3,2,5], ticks:[0,4,6,9,11,13,16]},
    {levels:[0,3,1,4,1,3,1,5], ticks:[0,3,6,9,12,15,18]}
  ];
  // Enumerate strict profiles once per sample batch. Distinct profiles
  // prevent a second copy of a track from merely repeating a constraint.
  function profiles(H,pairs) {
    const pool=[];
    function visit(levels) {
      if (levels.length===2*pairs+1) { pool.push([...levels,H]); return; }
      for (let high=levels.at(-1)+1;high<H;high++)
        for (let low=1;low<high;low++) visit([...levels,high,low]);
    }
    visit([0]);
    return pool;
  }
  function expand({levels,ticks}) {
    const heights=[0], edges=[];
    ticks.forEach((heading,i)=>{
      let z=levels[i];
      while (z!==levels[i+1]) {
        z+=Math.sign(levels[i+1]-z);
        edges.push(heading);
        heights.push(z);
      }
    });
    return {heights,edges};
  }
  // One unit event changes every index by one, independently forward or
  // backward. The radial direction is common. All edges have cost one.
  function solve(tracks) {
    const words=tracks.map(expand), initial=words.map(()=>0);
    const queue=[{pos:initial}], seen=new Set([initial.join()]);
    for (let j=0;j<queue.length;j++) {
      const node=queue[j], pos=node.pos;
      if (pos.every((x,i)=>x===words[i].edges.length)) {
        const path=[];
        for (let p=node;p;p=p.prev) path.push(p.pos);
        return path.reverse();
      }
      for (const sign of [1,-1]) {
        const target=words[0].heights[pos[0]]+sign, next=[];
        function visit(i) {
          if (i===words.length) {
            const id=next.join();
            if (!seen.has(id)) {
              seen.add(id);
              queue.push({pos:next.slice(),prev:node});
            }
            return;
          }
          for (const k of [pos[i]+1,pos[i]-1]) if (words[i].heights[k]===target) {
            next[i]=k;
            visit(i+1);
          }
        }
        visit(0);
      }
    }
    throw Error("No synchronized escape.");
  }
  // Strict endpoints give one joint edge at either extreme. In each of
  // at most five interior bands, each of three tracks crosses at most
  // seven times. This is a safe filter ceiling, not an attainable record.
  const crossingLimit=2+5*7**3;
  function design({profile,discs,pairs,levels,minimum=7,maximum=crossingLimit,samples=24},level,seed) {
    if (profile==="Research 57") return {tracks:reference,path:solve(reference)};
    const nested=profile==="Nested", pick=random(seed);
    if (nested && levels<2*discs+1) throw Error("Nested tracks need at least "+(2*discs+1)+" levels for "+discs+" discs.");
    if (!nested && minimum>maximum) throw Error("Minimum crossings must be no greater than maximum crossings.");
    const pool=nested?null:profiles(levels,pairs);
    const candidates=G.range(nested?1:samples).map(()=>{
      const tracks=G.range(discs).map(i=>{
        const ticks=[0];
        // Spokes at least 30 degrees apart, leaving four ticks for the seam.
        for (let n=0;n<2*pairs;n++)
          ticks.push(ticks.at(-1)+2+pick(Math.floor(10/pairs)-1));
        if (nested) return {ticks,levels:[0,...G.range(pairs).flatMap(()=>[levels-i-1,i+1]),levels]};
        const k=i+pick(pool.length-i);
        [pool[i],pool[k]]=[pool[k],pool[i]];
        return {ticks,levels:pool[i]};
      });
      return {tracks,path:solve(tracks)};
    });
    if (nested) return candidates[0];
    const matches=candidates.filter(({path})=>path.length-1>=minimum && path.length-1<=maximum);
    if (!matches.length) {
      const counts=[...new Set(candidates.map(({path})=>path.length-1))].sort((a,b)=>a-b);
      throw Error("No sampled solution fits the crossing range. This batch found "+counts.join(", ")+". Change the range, sample count or seed.");
    }
    return choose(matches,level,seed,a=>a.path.length);
  }

  // Clockwise angle from +Y. Arc chords deviate by <0.011 mm at these
  // radii. Slot corners sampled in 9-degree steps stay within 0.008 mm.
  const point=(a,r,x=0)=>[r*Math.sin(a)+x*Math.cos(a),r*Math.cos(a)-x*Math.sin(a)];
  function arc(r,a,b) {
    const n=Math.ceil(Math.abs(b-a)/(G.tau/200));
    return G.range(n+1).map(i=>point(a+(b-a)*i/n,r));
  }
  function disc({levels,ticks},index,D,pitch,w,bore,thickness) {
    const angles=ticks.map(t=>t*tick), exit=angles.at(-1);
    function side(sigma) {
      const wall=[point(0,start,sigma*w)];
      for (let j=1;j<angles.length;j++) {
        const a=angles[j-1], b=angles[j], R=start+levels[j]*pitch;
        const s=Math.sign(levels[j]-levels[j-1]);
        if (sigma===s) {
          // Inner offset meets the straight side directly.
          const radius=R-s*w, trim=Math.asin(w/radius);
          wall.push(...arc(radius,a+trim,b-trim));
        } else {
          // Outer offset includes two quarter-circles tangent to the arc.
          for (let k=0;k<10;k++) {
            const u=k*G.tau/40;
            wall.push(point(a,R+s*w*Math.sin(u),-w*Math.cos(u)));
          }
          wall.push(...arc(R+s*w,a,b));
          for (let k=1;k<=10;k++) {
            const u=k*G.tau/40;
            wall.push(point(b,R+s*w*Math.cos(u),w*Math.sin(u)));
          }
        }
      }
      return wall;
    }
    const lip=Math.asin(w/D), seam=-tick, end=exit+tick;
    // Each layer has its own notch count. The rightmost notch is zero.
    const rim=[], half=tick/12;
    let angle=seam;
    for (let i=index;i>=0;i--) {
      const a=-i*tick/3;
      rim.push(...arc(D,angle,a-half),point(a,D-0.8));
      angle=a+half;
    }
    const capPoints=G.range(19).map(i=>{
      const a=(i+1)*G.tau/40;
      return point(0,start-w*Math.sin(a),-w*Math.cos(a));
    });
    const slotted=[...rim,...arc(D,angle,exit-lip),...side(-1).reverse(),
      ...capPoints,...side(1),...arc(D,exit+lip,end),...arc(bore,end,seam)];
    const plain=[...arc(D,end,G.tau+seam),...arc(bore,G.tau+seam,end)];
    return G.extrude([slotted,plain],thickness);
  }

  // A heading is clockwise on a flat disc. Rotating that disc the same
  // angle counterclockwise brings the spoke back to the fixed +Y ray.
  function pose(parts,headings,radius) {
    return parts.map((p,i)=>{
      if (i===parts.length-1) return {...p,center:[0,radius,p.center[2]]};
      if (i>=headings.length) return p; // spindle
      const rotate=headings[i]*tick, c=Math.cos(rotate), s=Math.sin(rotate);
      // An open slot makes the bounding-box centre slightly eccentric.
      // Its offset must turn with the disc to keep the bore on the axle.
      const [x,y,z]=p.center;
      return {...p,rotate,center:[x*c-y*s,x*s+y*c,z]};
    });
  }

  function directions(tracks,path,pitch,parts) {
    const words=tracks.map(expand), turns=[];
    let prev=tracks.map(()=>0);
    for (let i=1;i<path.length;i++) {
      const a=path[i-1], b=path[i];
      const headings=words.map((w,k)=>w.edges[Math.min(a[k],b[k])]);
      const changes=headings.map((h,k)=>h-prev[k]).flatMap((dt,k)=>dt?
        ["ABC"[k]+" "+Math.abs(dt)*15+"° "+(dt>0?"CCW":"CW")]:[]);
      const sign=words[0].heights[b[0]]-words[0].heights[a[0]];
      if (!turns.length || changes.length || sign!==turns.at(-1).sign)
        turns.push({changes,sign,headings,count:0});
      turns.at(-1).count++;
      turns.at(-1).height=words[0].heights[b[0]];
      prev=headings;
    }
    const startText="Align the closed inner ends of all slots. Insert the upright pin through the stack, 20 mm from the spindle axis.";
    const winText="The pin has slid through all the aligned exits and cleared every rim. The stack stays on the spindle.";
    const walkthrough=[{caption:startText,parts}];
    for (const {changes,sign,headings,count,height} of turns) {
      const rotation=changes.length?"From above, turn "+changes.join(", ")+". ":"";
      const travel=+(pitch*count).toFixed(1);
      const caption=rotation+"Slide the pin "+(sign>0?"outward":"inward")+" along the same ray by "+
        count+" interval"+(count===1?"":"s")+" ("+travel+" mm).";
      walkthrough.push({caption,parts:pose(parts,headings,start+height*pitch)});
    }
    // The final scored station is only 1 mm beyond the rim. Continue
    // far enough for the entire 6 mm radius head to clear it as well.
    walkthrough.push({caption:"Keep the discs still. Slide the pin another 7 mm outward along the same ray to clear every rim.",
      parts:pose(parts,prev,start+turns.at(-1).height*pitch+7)});
    const steps=turns.map(({changes,sign,count},i)=>
      (i+1)+". "+[...changes,(sign>0?"out ":"in ")+count].join(", ")).join("\n");
    return {steps:"Keep the pin on the same ray. Turn each listed disc as viewed from above. CW means clockwise, CCW counterclockwise. Move the pin the stated number of "+pitch+" mm intervals. Continue past the rim on the final move.\n\n"+steps,
      runs:turns.length,walkthrough,startText,winText};
  }
  engines.dials={
    title:"Dials", subtitle:"Synchronized tracks", solve,
    // The offline Research Kit consumes both groups via the legacy list.
    get fields() { return [...this.generationFields,...this.printFields]; },
    generationFields:[["profile","Track design",["Generated","Nested","Research 57"]],
      ["discs","Disc count",2,3],["pairs","Turn pairs per disc",1,3],
      ["levels","Radial intervals",5,7],["minimum","Minimum crossings",7,crossingLimit],
      ["maximum","Maximum crossings",7,crossingLimit],["samples","Candidate layouts",1,96]],
    printFields:[["pitch","Level pitch (mm)",6,9,0.2],
      ["thickness","Disc thickness (mm)",2,4,0.2],["diameter","Pin diameter (mm)",3,3.8,0.2],
      ["gap","Pin clearance per side (mm)",0.2,0.5,0.05],["play","Axle clearance per side (mm)",0.15,0.4,0.05]],
    inactive({profile}) {
      const filters=["minimum","maximum","samples"];
      if (profile==="Research 57") return ["discs","pairs","levels",...filters];
      return profile==="Nested"?filters:[];
    },
    defaults:(level,size)=>({profile:"Generated",discs:level?3:2,pairs:level+1,levels:5,
      minimum:7,maximum:crossingLimit,samples:24,
      pitch:[6,6.8,8.4][size],thickness:2.4,diameter:3.6,gap:0.4,play:0.2}),
    build(params,level,seed) {
      const {tracks,path}=design(params,level,seed);
      const {profile,pitch,thickness,diameter,gap,play}=params;
      const stack=thickness*tracks.length, H=tracks[0].levels.at(-1), D=start+H*pitch-1;
      const parts=tracks.map((track,i)=>{
        const mesh=disc(track,i,D,pitch,diameter/2+gap,axle+play,thickness);
        const {lo,hi}=G.bounds(mesh.v);
        return G.part("Disc "+"ABC"[i],mesh,colors[i+1],
          [(lo[0]+hi[0])/2,(lo[1]+hi[1])/2,foot+stack-(i+0.5)*thickness]);
      });
      const height=foot+stack+2, pinLength=stack+1.6+cap;
      parts.push(G.part("Spindle",G.peg(14,axle,foot,height),dark,[0,0,height/2]),
        G.part("Pin",G.peg(6,diameter/2,cap,pinLength),colors[0],
          [0,start,foot+stack+cap-pinLength/2],0,true));
      const {steps,runs,walkthrough,startText,winText}=directions(tracks,path,pitch,parts);
      const fixed=profile==="Research 57"?"The reference fixes three discs, three turn pairs and five intervals. Only the print dimensions vary. ":"";
      return {parts,layout:{tracks},metric:[path.length-1,"crossings"],secondary:[runs,"radial runs"],
        rules:fixed+"Keep all discs flat on the spindle. Turn them independently and move the upright pin inward or outward until it clears every rim. Never lift the pin or separate the stack. Each full radial interval counts once. Turning is free.",
        print:"Print flat, with both pegs on their wide ends. Stack the discs on the spindle, bed faces down and A on top. Count one edge notch for A, two for B and three for C. Align the closed inner slot ends. Insert the pin there from above through all layers. This loose prototype relies on hand guidance.",
        solution:steps,path,walkthrough,startText,winText};
    }
  };
})();
