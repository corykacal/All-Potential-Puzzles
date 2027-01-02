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
  // Count completions rather than storing a potentially enormous list.
  // Indexing this tree in depth-first order reproduces the original pool.
  function profiles(H,pairs) {
    const counts=G.range(pairs+1).map(()=>[]);
    function count(left,last) {
      if (!left) return 1;
      if (counts[left][last]!==undefined) return counts[left][last];
      let n=0;
      for (let high=last+1;high<H;high++)
        for (let low=1;low<high;low++) n+=count(left-1,low);
      return counts[left][last]=n;
    }
    function profile(rank) {
      const levels=[0];
      search: for (let left=pairs;left;left--) {
        for (let high=levels.at(-1)+1;high<H;high++) for (let low=1;low<high;low++) {
          const n=count(left-1,low);
          if (rank<n) { levels.push(high,low); continue search; }
          rank-=n;
        }
        throw Error("Track index exceeds the profile count.");
      }
      return [...levels,H];
    }
    // Sparse partial shuffle. A stack never contains duplicate profiles.
    const length=count(pairs,0), swaps=new Map();
    return (i,pick)=>{
      const k=i+pick(length-i), rank=swaps.get(k)??k;
      swaps.set(k,swaps.get(i)??i);
      swaps.set(i,rank);
      return profile(rank);
    };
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
  // Stop oversized trials without treating them as impossible. A path
  // returned by this routine always reaches the goal at exact BFS depth.
  const stateLimit=50000, batchLimit=600000, runLimit=4096;
  function search(tracks,limit,refine=false) {
    const words=tracks.map(expand), initial=words.map(()=>0);
    // Mixed-radix keys fit exactly in Number even at (13 + 10×11 + 1)^6.
    let radix=1;
    const stride=words.map(w=>{
      const m=radix;
      radix*=w.heights.length;
      return m;
    });
    const queue=[{pos:initial,id:0,depth:0}], seen=new Map([[0,queue[0]]]);
    for (let j=0;j<queue.length;j++) {
      const node=queue[j], pos=node.pos;
      if (node.id===radix-1) {
        const path=[];
        for (let p=node;p;p=p.prev) path.push(p.pos);
        return {path:path.reverse(),states:seen.size,
          guide:refine?bestTurns(words,queue,j):undefined};
      }
      if (seen.size>=limit) return {path:null,states:seen.size};
      for (const sign of [1,-1]) {
        const target=words[0].heights[pos[0]]+sign, next=[];
        function visit(i,id) {
          if (i===words.length) {
            const found=seen.get(id);
            if (!found && seen.size<limit) {
              const child={pos:next.slice(),prev:node,id,depth:node.depth+1};
              seen.set(id,child);
              queue.push(child);
            } else if (refine && found?.depth===node.depth+1) {
              (found.parents??=[found.prev]).push(node);
            }
            return;
          }
          for (let d=1;d>=-1;d-=2) if (words[i].heights[pos[i]+d]===target) {
            next[i]=pos[i]+d;
            visit(i+1,id+d*stride[i]);
          }
        }
        visit(0,node.id);
      }
    }
    throw Error("No synchronized escape.");
  }
  // See research/gates/convex_words.md, "A network of sliding passages".
  // A unit crossing fixes every heading. At a bend we can connect those
  // headings directly along the slot. First minimize turns, then total
  // angle, among walks with the fewest crossings. Keep a separate prefix
  // per incoming edge: two visits at the same indices can face differently.
  function bestTurns(words,queue,goal) {
    queue[goal].needed=true;
    for (let j=goal;j>0;j--) {
      const node=queue[j];
      if (node.needed)
        for (const p of node.parents??[node.prev]) p.needed=true;
    }
    queue[0].arrivals=[{pos:queue[0].pos,heading:words.map(()=>0),turns:0,ticks:0}];
    for (let j=1;j<=goal;j++) {
      const node=queue[j];
      if (!node.needed) continue;
      node.arrivals=(node.parents??[node.prev]).map(p=>{
        const heading=words.map((w,i)=>w.edges[Math.min(p.pos[i],node.pos[i])]);
        let best;
        for (const prev of p.arrivals) {
          let {turns,ticks}=prev;
          for (let i=0;i<heading.length;i++) {
            const change=Math.abs(heading[i]-prev.heading[i]);
            if (change) { turns++; ticks+=change; }
          }
          if (!best || turns<best.turns || (turns===best.turns && ticks<best.ticks))
            best={pos:node.pos,heading,turns,ticks,prev};
        }
        return best;
      });
    }
    // Each outer rim has just one exit, so the last crossing is unique.
    const path=[];
    for (let p=queue[goal].arrivals[0];p;p=p.prev) path.push(p.pos);
    return path.reverse();
  }
  function routes(tracks) {
    const {path,guide}=search(tracks,stateLimit,true);
    if (!path) throw Error("The search reached its state limit. Reduce the disc count or turn pairs.");
    return {tracks,path,guide};
  }
  const solve=tracks=>routes(tracks).guide;
  // Collapse free radial motion. A tuple of spokes can visit every point
  // of their common interval. A single disc can change spokes precisely
  // when their joining bend is in that interval. Simultaneous rotations
  // can be made one at a time at the same radius, charging one per disc.
  // Thus ordinary BFS here minimizes disc turns, independently of the
  // unit-crossing search above. At most 11^6 tuples fit the editor limits.
  function minimumTurns(tracks) {
    let total=1;
    const stride=tracks.map(({ticks})=>{
      const step=total;
      total*=ticks.length;
      return step;
    });
    const seen=new Uint8Array(total), queue=new Uint32Array(total), pos=[];
    let head=0,tail=1,turns=0;
    seen[0]=1;
    while (head<tail) {
      const end=tail;
      while (head<end) {
        const id=queue[head++];
        if (id===total-1) return turns;
        let lo=0, hi=Infinity;
        for (let i=0;i<tracks.length;i++) {
          const {levels,ticks}=tracks[i];
          const j=pos[i]=Math.floor(id/stride[i])%ticks.length;
          lo=Math.max(lo,Math.min(levels[j],levels[j+1]));
          hi=Math.min(hi,Math.max(levels[j],levels[j+1]));
        }
        for (let i=0;i<tracks.length;i++) {
          const {levels,ticks}=tracks[i], j=pos[i];
          for (let d=-1;d<=1;d+=2) {
            if (j+d<0 || j+d>=ticks.length) continue;
            const bend=levels[Math.max(j,j+d)], next=id+d*stride[i];
            if (bend<lo || bend>hi || seen[next]) continue;
            seen[next]=1;
            queue[tail++]=next;
          }
        }
      }
      turns++;
    }
    throw Error("No route through the spoke intervals.");
  }

  // Hold disc count, radial span and bends per disc fixed. Progressively
  // nest the return bands: separate, one inside another, two inside one,
  // then all three nested. This forces revisits of other discs' bends.
  // Original recipes use at most 96 random candidates. Append four
  // constructed ones so their random sequence and layout remain intact.
  const bands=[
    [[2,1],[4,3],[6,5]], [[4,1],[3,2],[6,5]],
    [[6,1],[3,2],[5,4]], [[6,1],[5,2],[4,3]]
  ];
  const randomCount=96, fullCount=randomCount+bands.length;
  const calibrated=(discs,pairs,levels)=>discs===3 && pairs===3 && levels===7;
  function sampler(discs,pairs,levels,seed,nested=false) {
    const pick=random(seed);
    const pool=nested?null:profiles(levels,pairs);
    let sample=0;
    return ()=>{
      const tier=sample++-randomCount;
      const fixed=tier>=0 && calibrated(discs,pairs,levels)?bands[tier].slice():null;
      return G.range(discs).map(i=>{
        const ticks=[0];
        // Preserve the original draw order for one to three turn pairs.
        // Denser tracks distribute spare ticks over 30-degree turns, leaving
        // at least three ticks across the seam for the exit and notch bank.
        if (pairs<=3) {
          for (let n=0;n<2*pairs;n++)
            ticks.push(ticks.at(-1)+2+pick(Math.floor(10/pairs)-1));
        } else {
          const spans=G.range(2*pairs).map(()=>2);
          for (let spare=pick(22-4*pairs);spare;spare--) spans[pick(spans.length)]++;
          for (const span of spans) ticks.push(ticks.at(-1)+span);
        }
        if (nested) return {ticks,levels:[0,...G.range(pairs).flatMap(()=>[levels-i-1,i+1]),levels]};
        if (fixed) {
          const [band]=fixed.splice(pick(fixed.length),1);
          return {ticks,levels:[0,...G.range(pairs).flatMap(()=>band),levels]};
        }
        return {ticks,levels:pool(i,pick)};
      });
    };
  }
  // Count edges per radial band without searching the joint graph.
  // A solution must cross each band at least as often as every disc.
  // A shortest walk repeats no edge, and the joint edges in that band
  // are precisely the Cartesian product of the individual crossings.
  function limits({profile,discs,pairs,levels,minimum,maximum,samples},level,seed) {
    if (profile==="Research 57" || !Number.isInteger(discs) || discs<2 || discs>6) return {};
    if (profile==="Nested") {
      let maxPairs=5;
      while ((2*maxPairs+1)**discs>runLimit) maxPairs--;
      return {pairs:{min:1,max:maxPairs},levels:{min:2*discs+1,max:13}};
    }
    if (![pairs,levels,samples].every(Number.isInteger) ||
        pairs<1 || pairs>5 || levels<5 || levels>13 || samples<1 || samples>fullCount) return {};
    const draw=sampler(discs,pairs,levels,seed);
    let low=Infinity, high=0;
    const sum=a=>a.reduce((s,x)=>s+x,0);
    for (let j=0;j<samples;j++) {
      const peak=Array(levels).fill(1), product=peak.slice();
      for (const {levels:turns} of draw()) {
        const counts=Array(levels).fill(1);
        // Each descending run adds a crossing each way to its bands.
        for (let i=1;i<turns.length-1;i+=2)
          for (let h=turns[i+1];h<turns[i];h++) counts[h]+=2;
        for (let h=0;h<levels;h++) {
          peak[h]=Math.max(peak[h],counts[h]);
          product[h]*=counts[h];
        }
      }
      low=Math.min(low,sum(peak));
      high=Math.max(high,sum(product));
    }
    // Distinct profiles cannot all move strictly forward in the minimum
    // possible single-disc length. Every detour adds two crossings.
    low=Math.max(low,levels+2*pairs+2);
    high=Math.min(high,runLimit-levels%2);
    const clamp=x=>Math.min(high,Math.max(low,x));
    const from=Number.isInteger(minimum)?clamp(minimum):low;
    const to=Number.isInteger(maximum)?clamp(maximum):high;
    return {minimum:{min:low,max:to-(to-low)%2},
      maximum:{min:from+(from-low)%2,max:high}};
  }
  // Store only the most recent search. Changing the difficulty ranking,
  // crossing range or print settings does not change the sampled graphs.
  let lastBatch;
  function batch({discs,pairs,levels,samples=24},seed) {
    const key=[discs,pairs,levels,samples,seed].join();
    if (lastBatch?.key===key) return lastBatch;
    const draw=sampler(discs,pairs,levels,seed), candidates=[];
    let budget=batchLimit;
    for (let sample=0;sample<samples && budget>0;sample++) {
      const tracks=draw();
      const {path,states}=search(tracks,Math.min(budget,stateLimit));
      budget-=states;
      if (path) candidates.push({tracks,path});
    }
    const counts=[...new Set(candidates.map(({path})=>path.length-1))].sort((a,b)=>a-b);
    lastBatch={key,candidates,counts};
    return lastBatch;
  }
  function distances(params,level,seed) {
    const {profile,discs,pairs,levels,samples=24}=params;
    if (profile!=="Generated" || ![discs,pairs,levels,samples,seed].every(Number.isInteger) ||
        discs<2 || discs>6 || pairs<1 || pairs>5 || levels<5 || levels>13 ||
        samples<1 || samples>fullCount || seed<0 || seed>999999) return [];
    return batch(params,seed).counts.filter(n=>n<=runLimit);
  }
  function design(params,level,seed) {
    const {profile,discs,pairs,levels,minimum=7,maximum=runLimit,samples=24}=params;
    if (profile==="Research 57") return routes(reference);
    const nested=profile==="Nested";
    if (nested && levels<2*discs+1) throw Error("Nested tracks need at least "+(2*discs+1)+" levels for "+discs+" discs.");
    // In the nested construction every layer multiplies the number of
    // radial runs by its pass count. Reject excessive walkthroughs early.
    const passes=2*pairs+1, runs=passes**discs;
    if (nested && runs>runLimit)
      throw Error("This nested stack needs "+runs+" radial runs. The walkthrough limit is "+runLimit+". Reduce discs or turn pairs.");
    if (!nested && minimum>maximum) throw Error("Minimum crossings must be no greater than maximum crossings.");
    if (nested) {
      const tracks=sampler(discs,pairs,levels,seed,true)();
      const result=routes(tracks);
      const crossings=2*(runs-1)/(passes-1)+(levels-2*discs)*runs;
      if (result.path.length-1!==crossings) throw Error("Nested track verification failed.");
      return result;
    }
    const {candidates,counts}=batch(params,seed);
    if (!candidates.length) throw Error("No track search finished within the state limit. Try fewer discs or turn pairs, or another seed.");
    const matches=candidates.filter(({path})=>path.length-1>=minimum && path.length-1<=maximum);
    if (calibrated(discs,pairs,levels) && samples===fullCount) {
      const preset=candidates[randomCount+level];
      if (matches.includes(preset)) return preset;
    }
    if (!matches.length) {
      throw Error("No sampled solution fits the crossing range. This batch found "+counts.join(", ")+". Change the range, sample count or seed.");
    }
    return {...choose(matches,level,seed,a=>a.path.length),
      notice:candidates.length<samples?"The search finished "+candidates.length+" of "+samples+" layouts within its state limits. ":""};
  }

  // Clockwise angle from +Y. Arc chords deviate by <0.011 mm at these
  // radii. Slot corners sampled in 9-degree steps stay within 0.008 mm.
  const point=(a,r,x=0)=>[r*Math.sin(a)+x*Math.cos(a),r*Math.cos(a)-x*Math.sin(a)];
  function arc(r,a,b) {
    const n=Math.ceil(Math.abs(b-a)/Math.min(G.tau/200,2*Math.acos(1-0.011/r)));
    return G.range(n+1).map(i=>point(a+(b-a)*i/n,r));
  }
  // Choose grip centres in 15-degree ticks. Each disc has a different
  // fractional phase, so two centres can never coincide at a station.
  // Favour wide initial spacing and few overlaps on the solved walk.
  function gripAngles(tracks,path,D) {
    const n=tracks.length, chosen=[], ideal=24/n;
    const width=2*Math.asin(8/(D+1.2))/tick;
    const distance=(a,b)=>Math.abs((a-b+60)%24-12);
    const headings=tracks.map((track,i)=>{
      const {edges}=expand(track);
      return path.slice(1).map((p,k)=>edges[Math.min(p[i],path[k][i])]);
    });
    for (let i=0;i<n;i++) {
      const exit=tracks[i].ticks.at(-1), phase=(i+0.5)/n;
      let best=-Infinity, centre;
      for (let k=2;k<=20;k++) {
        const a=k+phase;
        // Keep 30 degrees to the exit and at least 15 to either seam.
        if (distance(a,exit)<2) continue;
        const spacing=Math.min(ideal,...chosen.map(b=>distance(a,b)));
        if (spacing<1.3) continue;
        let overlaps=0;
        for (let j=0;j<i;j++) for (let t=0;t<headings[i].length;t++) {
          const d=distance(a-headings[i][t],chosen[j]-headings[j][t]);
          if (d<width) overlaps+=1-d/width;
        }
        const score=spacing/ideal-0.03*distance(a,(i+0.5)*ideal)-overlaps/headings[i].length;
        if (score>best+1e-9) { best=score; centre=a; }
      }
      if (centre===undefined) throw Error("No clear rim position for this grip.");
      chosen.push(centre);
    }
    return chosen.map(t=>t*tick);
  }
  // An integral tab with a 13.6 mm neck, 1.2 mm tangent root fillets
  // and 3.4 mm outer corners. The section stays outside the nominal rim.
  const gripRise=7;
  function gripRim(D,a,b,grip) {
    if (grip<a || grip>b) return arc(D,a,b);
    const root=1.2, corner=3.4, half=Math.asin(8/(D+root));
    const cy=(D+root)*Math.cos(half), left=[];
    for (let k=1;k<=10;k++) {
      const u=half+(Math.PI/2-half)*k/10;
      left.push([-8+root*Math.sin(u),cy-root*Math.cos(u)]);
    }
    for (let k=0;k<=10;k++) {
      const u=Math.PI*k/20;
      left.push([-corner*(1+Math.cos(u)),D+gripRise-corner*(1-Math.sin(u))]);
    }
    const tab=[...left,...left.slice().reverse().map(([x,y])=>[-x,y])];
    return [...arc(D,a,grip-half),...tab.map(([x,y])=>point(grip,y,x)),...arc(D,grip+half,b)];
  }
  function disc({levels,ticks},index,D,pitch,w,bore,thickness,grip) {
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
    const lip=Math.asin(w/D), seam=index<3?-tick:-2*tick;
    const end=exit+(ticks.at(-1)===21?tick/2:tick);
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
    const slotted=[...rim,...gripRim(D,angle,exit-lip,grip),...side(-1).reverse(),
      ...capPoints,...side(1),...arc(D,exit+lip,end),...arc(bore,end,seam)];
    const plain=[...gripRim(D,end,G.tau+seam,grip),...arc(bore,G.tau+seam,end)];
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
        ["ABCDEF"[k]+" "+Math.abs(dt)*15+"° "+(dt>0?"CCW":"CW")]:[]);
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
    // until the 6 mm radius head clears even the outermost grip corner.
    const release=7+gripRise;
    walkthrough.push({caption:"Keep the discs still. Slide the pin another "+release+" mm outward along the same ray to clear the entire stack.",
      parts:pose(parts,prev,start+turns.at(-1).height*pitch+release)});
    const steps=turns.map(({changes,sign,count},i)=>
      (i+1)+". "+[...changes,(sign>0?"out ":"in ")+count].join(", ")).join("\n");
    return {steps:"Keep the pin on the same ray. Turn each listed disc as viewed from above. CW means clockwise, CCW counterclockwise. Move the pin the stated number of "+pitch+" mm intervals. Continue past the rim on the final move.\n\n"+steps,
      runs:turns.length,rotations:turns.reduce((n,t)=>n+t.changes.length,0),walkthrough,startText,winText};
  }
  engines.dials={
    title:"Dials", subtitle:"Synchronized tracks", solve, minimumTurns, limits, distances,
    // The Research Kit converts these tracks to sliding cards. Preserve
    // that hardware's original limits on its combined field list.
    get fields() {
      const limits={discs:3,pairs:3,levels:7};
      const legacy=this.generationFields.map(f=>Object.hasOwn(limits,f[0])?
        [f[0],f[1],f[2],limits[f[0]]]:f);
      return [...legacy,...this.printFields];
    },
    generationFields:[["profile","Track design",["Generated","Nested","Research 57"]],
      ["discs","Disc count",2,6],["pairs","Turn pairs per disc",1,5],
      ["levels","Radial intervals",5,13],["minimum","Minimum crossings",7,runLimit],
      ["maximum","Maximum crossings",7,runLimit],["samples","Candidate layouts",1,fullCount]],
    printFields:[["pitch","Level pitch (mm)",6,9,0.2],
      ["thickness","Disc thickness (mm)",2,4,0.2],["diameter","Pin diameter (mm)",3,3.8,0.2],
      ["gap","Pin clearance per side (mm)",0.2,0.5,0.05],["play","Axle clearance per side (mm)",0.15,0.4,0.05]],
    inactive({profile}) {
      const filters=["minimum","maximum","samples"];
      if (profile==="Research 57") return ["discs","pairs","levels",...filters];
      return profile==="Nested"?filters:[];
    },
    defaults(level,size) {
      return {profile:"Generated",discs:3,pairs:3,levels:7,
        minimum:7,maximum:runLimit,samples:fullCount,
        pitch:[6,6.8,8.4][size],thickness:2.4,diameter:3.6,gap:0.4,play:0.2};
    },
    build(params,level,seed) {
      // Preserve the original route for tab placement on existing prints.
      // Refine only the chosen stack, never the whole candidate batch.
      const {tracks,path:original,guide,notice=""}=design(params,level,seed);
      const path=guide??solve(tracks);
      const {profile,pitch,thickness,diameter,gap,play}=params;
      const stack=thickness*tracks.length, H=tracks[0].levels.at(-1), D=start+H*pitch-1;
      const grips=gripAngles(tracks,original,D);
      const parts=tracks.map((track,i)=>{
        const mesh=disc(track,i,D,pitch,diameter/2+gap,axle+play,thickness,grips[i]);
        const {lo,hi}=G.bounds(mesh.v);
        return G.part("Disc "+"ABCDEF"[i],mesh,colors[i+1],
          [(lo[0]+hi[0])/2,(lo[1]+hi[1])/2,foot+stack-(i+0.5)*thickness]);
      });
      const height=foot+stack+2, pinLength=stack+1.6+cap;
      parts.push(G.part("Spindle",G.peg(14,axle,foot,height),dark,[0,0,height/2]),
        G.part("Pin",G.peg(6,diameter/2,cap,pinLength),colors[0],
          [0,start,foot+stack+cap-pinLength/2],0,true));
      const {steps,runs,rotations,walkthrough,startText,winText}=directions(tracks,path,pitch,parts);
      const value=minimumTurns(tracks);
      const scoring="One turn moves one disc to the next spoke. Moving the pin costs no turns. A crossing is one radial interval. "+
        (value===rotations?"":"The fewest-crossing route shown uses "+rotations+" turns. ");
      const fixed=profile==="Research 57"?"The reference fixes three discs, three turn pairs and five intervals. Only the print dimensions vary. ":"";
      return {parts,layout:{tracks},metric:[path.length-1,"crossings"],secondary:[runs,"radial runs"],
        difficulty:{value,unit:"turns",metric:"Shortest solution"},
        rules:fixed+notice+"Keep all discs flat on the spindle. Turn each disc by its rounded tab and slide the upright pin inward or outward until it clears every rim. Never lift the pin or separate the stack. "+scoring.trim(),
        print:"Print flat, with both pegs on their wide ends. Stack the discs on the spindle, bed faces down. Put A with one edge notch on top. Each disc below has one more notch. Align the closed inner slot ends. Insert the pin there from above through all layers. This loose prototype relies on hand guidance.",
        solution:steps,path,walkthrough,startText,winText};
    }
  };
})();
