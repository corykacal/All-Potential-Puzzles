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
  // The first printed design. Saved links and the Research Kit still use it.
  const legacy={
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

  // Branched slots. Every slot is a tree on the polar grid, open at the rim,
  // so its disc stays in one piece. A disc offers a choice wherever its slot
  // branches, and the pin can cross a ring only where every disc lets it.
  // Two such trees always share an escape, which the search then lengthens.
  const ring=24, wrap=t=>((t%ring)+ring)%ring;
  // Long parallel arcs leave thin flexible walls between them.
  const wallRun=5, arcSpan=6;
  function tree(pick,levels,trunk,fill) {
    const owner=G.range(levels).map(()=>Array(ring).fill(-1)), arcs=[], spokes=[];
    let cells=0;
    const taken=(l,t)=>owner[l]?.[wrap(t)]>=0;
    function sturdy(l,t) {
      return [l-1,l+1].every(k=>{
        if (!owner[k]) return true;
        const both=u=>(u===t || taken(l,u)) && taken(k,u);
        if (!both(t)) return true;
        let a=t,b=t;
        while (b-a<ring && both(a-1)) a--;
        while (b-a<ring && both(b+1)) b++;
        return b-a<wallRun;
      });
    }
    function open(level,tick,depth) {
      owner[level][wrap(tick)]=arcs.length;
      cells++;
      return arcs.push({level,from:tick,to:tick,depth})-1;
    }
    function extend(id,d) {
      const a=arcs[id], t=(d>0?a.to:a.from)+d;
      // The pin starts at the closed end that runs clockwise only.
      if ((!id && d<0) || a.to-a.from>=arcSpan || taken(a.level,t) ||
          taken(a.level,t+d) || !sturdy(a.level,t)) return false;
      owner[a.level][wrap(t)]=id;
      if (d>0) a.to=t; else a.from=t;
      cells++;
      return true;
    }
    function branch(id,d,tick) {
      const a=arcs[id], l=a.level+d;
      if ((!id && !tick) || l<0 || l>=levels || [-1,0,1].some(k=>taken(l,tick+k)) ||
          !sturdy(l,tick)) return -1;
      const next=open(l,tick,a.depth+1);
      spokes.push({level:Math.min(l,a.level),tick,inner:d>0?id:next,outer:d>0?next:id});
      return next;
    }
    open(0,0,0);
    for (let n=2+pick(3);n;n--) extend(0,1);
    // Wander in and out first. This gives the two discs different detours.
    let at=0, way=1;
    for (let misses=0;arcs.length<trunk && misses<40;) {
      const d=at && pick(2)?-1:1;
      if (at) for (let n=1+pick(4);n;n--) extend(at,d);
      if (pick(10)<3) way=-way;
      const tick=d>0?arcs[at].to:arcs[at].from;
      let next=branch(at,way,tick);
      if (next<0) { way=-way; next=branch(at,way,tick); }
      if (next<0) misses++; else { at=next; misses=0; }
    }
    const exits=G.range(arcs.length).filter(i=>arcs[i].level===levels-1)
      .sort((a,b)=>arcs[b].depth-arcs[a].depth);
    if (!exits.length) return null;
    const last=arcs[exits[0]], tick=pick(2)?last.from:last.to;
    // Leave the rim clear for the seam and the index notches.
    if (wrap(tick)<2 || wrap(tick)>21) return null;
    spokes.push({level:levels-1,tick,inner:exits[0],outer:-1});
    for (let misses=0;misses<300 && cells<fill;) {
      const id=pick(arcs.length), a=arcs[id];
      const grew=pick(2)?extend(id,pick(2)?1:-1):
        branch(id,pick(2)?1:-1,a.from+pick(a.to-a.from+1))>=0;
      misses=grew?0:misses+1;
    }
    // Each spoke's tick is stored on the unwrapped scale of both its arcs,
    // because a new arc takes the tick of the arc it grew from.
    return {levels:[0,levels],arcs:arcs.map(({level,from,to})=>({level,from,to})),spokes};
  }
  // Cut every narrow wall between neighbouring rings. Whatever then falls off
  // the main body hangs on those walls alone, so it must be a small piece.
  const flap=.05;
  function sound({levels,arcs,spokes}) {
    const H=levels[1], at=(l,t)=>l*ring+wrap(t), slot=new Set(), taken=new Set(), radial=new Set();
    for (const {level,from,to} of arcs) for (let t=from;t<=to;t++) {
      taken.add(at(level,t));
      if (t<to) slot.add(at(level,t));
    }
    for (const {level,tick} of spokes) radial.add(at(level,tick));
    // Face 0 is the hub. The others lie outside ring l, between two ticks.
    const face=(l,t)=>l<0?0:1+at(l,t), root=G.range(1+H*ring);
    const find=i=>{ while (root[i]!==i) i=root[i]=root[root[i]]; return i; };
    const join=(a,b)=>{ root[find(a)]=find(b); };
    for (let l=0;l<H;l++) for (let t=0;t<ring;t++) {
      if (!slot.has(at(l,t))) join(face(l-1,t),face(l,t));
      if (!radial.has(at(l,t)) && !(l<H-1 && taken.has(at(l,t)) && taken.has(at(l+1,t))))
        join(face(l,t-1),face(l,t));
    }
    // Areas use the middle size. The rings keep their proportions at the others.
    const R=l=>start+Math.min(l*8,H*8-1), area=new Map([[find(0),start*start]]);
    for (let l=0;l<H;l++) for (let t=0;t<ring;t++) {
      const i=find(face(l,t));
      area.set(i,(area.get(i)??0)+(R(l+1)**2-R(l)**2)/ring);
    }
    return ([...area.values()].sort((a,b)=>b-a)[1]??0)<flap*R(H)**2;
  }
  function links({arcs,spokes}) {
    const doors=arcs.map(()=>({1:[],"-1":[]}));
    for (const {tick,inner,outer} of spokes) {
      doors[inner][1].push({tick,to:outer});
      if (outer>=0) doors[outer][-1].push({tick,to:inner});
    }
    return doors;
  }
  function product(lists) {
    return lists.reduce((all,list)=>all.flatMap(a=>list.map(x=>[...a,x])),[[]]);
  }
  // One crossing changes the level of every disc together. Two stations are
  // the same when each disc holds the pin in the same arc.
  function explore(tracks) {
    const doors=tracks.map(links), home=tracks.map(()=>0);
    const seen=new Map([[home.join(),{at:home,depth:0}]]), queue=[seen.get(home.join())];
    let goal;
    for (const node of queue) {
      const ways=new Set();
      for (const d of [1,-1]) for (const to of product(node.at.map((a,i)=>[...new Set(doors[i][a][d].map(x=>x.to))]))) {
        const out=to.filter(x=>x<0).length;
        if (out && out<to.length) continue;
        const key=to.join();
        ways.add(key);
        if (out) { goal??={at:to,depth:node.depth+1,prev:node}; continue; }
        if (seen.has(key)) continue;
        const next={at:to,depth:node.depth+1,prev:node};
        seen.set(key,next);
        queue.push(next);
      }
      node.ways=ways.size;
    }
    if (!goal) return null;
    let choices=0;
    for (let p=goal.prev;p;p=p.prev) if (p.ways-(p.prev?1:0)>=2) choices++;
    return {crossings:goal.depth,choices,stations:seen.size,
      ends:queue.filter(n=>n.ways===1 && n.prev).length};
  }
  // Exact lexicographic shortest path. Costs are crossings, disc turns and
  // ticks turned, in the given order. A node also records each heading.
  function escape(tracks,order=[0,1,2]) {
    const doors=tracks.map(links), less=(a,b)=>{
      for (const k of order) if (a[k]!==b[k]) return a[k]-b[k];
      return 0;
    };
    const home={at:tracks.map(()=>0),heading:tracks.map(()=>0),cost:[0,0,0]};
    const name=n=>n.at.join()+":"+n.heading.join(), best=new Map([[name(home),home]]);
    const heap=[home], done=new Set();
    function push(n) {
      let i=heap.push(n)-1;
      for (let p;i && less(n.cost,heap[p=(i-1)>>1].cost)<0;i=p) { heap[i]=heap[p]; heap[p]=n; }
    }
    function pop() {
      const top=heap[0], n=heap.pop();
      if (heap.length) {
        let i=0;
        for (;;) {
          let c=2*i+1;
          if (c>=heap.length) break;
          if (c+1<heap.length && less(heap[c+1].cost,heap[c].cost)<0) c++;
          if (less(n.cost,heap[c].cost)<=0) break;
          heap[i]=heap[c]; i=c;
        }
        heap[i]=n;
      }
      return top;
    }
    while (heap.length) {
      const node=pop(), id=name(node);
      if (done.has(id)) continue;
      done.add(id);
      if (node.at[0]<0) {
        const path=[];
        for (let p=node;p;p=p.prev) path.push({level:p.prev?p.level:0,heading:p.heading,at:p.at});
        return {path:path.reverse(),crossings:node.cost[0],turns:node.cost[1],ticks:node.cost[2]};
      }
      const level=node.prev?node.level:0;
      for (const d of [1,-1]) for (const way of product(node.at.map((a,i)=>doors[i][a][d]))) {
        const at=way.map(x=>x.to), out=at.filter(x=>x<0).length;
        if (out && out<at.length) continue;
        const heading=way.map(x=>x.tick), cost=node.cost.slice();
        cost[0]++;
        heading.forEach((t,i)=>{ const u=Math.abs(t-node.heading[i]); if (u) { cost[1]++; cost[2]+=u; } });
        const next={at,heading,cost,level:level+d,prev:node}, key=name(next), old=best.get(key);
        if (old && less(old.cost,cost)<=0) continue;
        best.set(key,next);
        push(next);
      }
    }
    throw Error("No synchronized escape.");
  }
  // Improve one disc at a time toward the wanted length, with choices along
  // the route and dead ends beside it. The same seed repeats the same search.
  const decisions=crossings=>Math.floor(crossings*.4);
  // Crossings and disc turns that each difficulty level asks for.
  const lengths=[[10,14],[20,25],[24,30],[36,46]], efforts=[[0,24],[26,40],[42,57],[59,200]];
  function compose({discs,levels,minimum,maximum},level,seed) {
    if (minimum>maximum) throw Error("Minimum crossings must be no greater than maximum crossings.");
    const pick=random(seed+level*1000003), middle=(minimum+maximum)/2;
    // The turns of neighbouring levels must not overlap at their own settings.
    const preset=minimum===lengths[level][0] && maximum===lengths[level][1];
    const draw=()=>{
      for (;;) {
        const t=tree(pick,levels,2*levels+Math.min(8,2+2*level),Math.round(.46*levels*ring));
        if (t && sound(t)) return t;
      }
    };
    const rate=r=>!r?-Infinity:
      -4*Math.max(0,minimum-r.crossings,r.crossings-maximum)-.1*Math.abs(r.crossings-middle)
      +2*Math.min(r.choices,decisions(r.crossings))+.3*Math.min(r.ends,2*discs*levels);
    for (let round=0;round<12;round++) {
      let tracks=G.range(discs).map(draw), found=explore(tracks), score=rate(found);
      for (let i=0;i<400;i++) {
        const trial=tracks.slice();
        trial[i%discs]=draw();
        const r=explore(trial), s=rate(r);
        if (s>=score) { tracks=trial; found=r; score=s; }
      }
      if (found && found.crossings>=minimum && found.crossings<=maximum &&
          found.choices>=decisions(found.crossings)) {
        const turns=escape(tracks,[1,0,2]).turns;
        if (!preset || turns>=efforts[level][0] && turns<=efforts[level][1]) return {tracks,...found,turns};
      }
    }
    throw Error("No branched stack fits this crossing range. Widen the range or try another seed.");
  }

  // Trace the slot with its wall on the right, from one side of the exit to
  // the other. Headings are 0 outward, 1 clockwise, 2 inward, 3 back.
  const startHole=.9;
  function branchedDisc({levels,arcs,spokes},index,D,pitch,w,bore,thickness,grip) {
    const H=levels[1], cells=new Map(), key=(l,t)=>l+","+wrap(t);
    for (const {level,from,to} of arcs) for (let t=from;t<=to;t++) {
      const c=cells.get(key(level,t))??Array(4).fill(false);
      if (t<to) c[1]=true;
      if (t>from) c[3]=true;
      cells.set(key(level,t),c);
    }
    for (const {level,tick} of spokes) {
      cells.get(key(level,tick))[0]=true;
      if (level+1<H) cells.get(key(level+1,tick))[2]=true;
    }
    const exit=wrap(spokes.find(s=>s.outer<0).tick), lip=Math.asin(w/D);
    const wall=[point(exit*tick,Math.sqrt(D*D-w*w),-w)];
    let l=H-1, t=exit, h=2, cut, other;
    const around=(a,R,radius,from,to)=>{
      const n=Math.max(1,Math.ceil(Math.abs(to-from)/(G.tau/40)-1e-9));
      for (let k=0;k<=n;k++) {
        const u=from+(to-from)*k/n;
        wall.push(point(a,R+radius*Math.sin(u),radius*Math.cos(u)));
      }
    };
    // Where the slot walls meet the wider starting hole.
    const mouth=rho=>{
      const e=w+startHole, y=(rho*rho+start*start-e*e)/(2*start);
      return [Math.sqrt(rho*rho-y*y),y];
    };
    for (;;) {
      const c=cells.get(key(l,t)), a=t*tick, R=start+l*pitch, theta=-h*G.tau/4;
      const turn=[1,0,3,2].find(k=>c[(h+k)%4]), g=(h+turn)%4;
      if (turn===1) {
        // Two straight walls meet at an inner corner.
        const arcwise=h%2?h:g, side=h%2?g:h;
        const rho=arcwise===1?R-w:R+w, x=side===0?w:-w;
        wall.push(point(a,Math.sqrt(rho*rho-w*w),x));
      } else if (turn===0) {
        if (h%2) wall.push(point(a,h===1?R-w:R+w));
      } else if (turn===3) around(a,R,w,theta,theta+G.tau/4);
      else if (!l && !t) {
        // A wider round end shows where the pin starts.
        const e=w+startHole, meet=rho=>{
          const [x,y]=mouth(rho);
          return Math.atan2(y-R,x);
        };
        around(a,R,e,meet(R+w),G.tau*3/4);
        cut=wall.length-1;
        wall.pop();
        around(a,R,e,G.tau*3/4,G.tau+meet(R-w));
      } else around(a,R,w,theta,theta+G.tau/2);
      h=g;
      if (h%2) {
        // The corner at the far end supplies its own point.
        const d=h===1?1:-1, rho=h===1?R-w:R+w;
        const near=turn===1?Math.asin(w/rho):!l && !t?Math.asin(mouth(rho)[0]/rho):0;
        const ahead=cells.get(key(l,t+d)), far=ahead[(h+1)%4]?Math.asin(w/rho):
          !l && !wrap(t+d)?Math.asin(mouth(rho)[0]/rho):0;
        wall.push(...arc(rho,a+d*near,a+d*(tick-far)).slice(1,-1));
        t=wrap(t+d);
        if (!l && t===1 && d===1) other=wall.length;
      } else {
        l+=h===0?1:-1;
        if (l===H) break;
      }
    }
    wall.push(point(exit*tick,Math.sqrt(D*D-w*w),w));
    const rim=[], from=exit*tick+lip, half=tick/12;
    let angle=from;
    const tab=grip<from?grip+G.tau:grip;
    const notches=G.range(index+1).reverse().map(i=>G.tau-i*tick/3);
    for (const [at,notch] of [...notches.map(a=>[a,true]),[tab,false]].sort((a,b)=>a[0]-b[0])) {
      if (!notch) {
        // Stop midway so the tab and its fillets sit inside one stretch.
        const stop=at+2*Math.asin(8/(D+1.2));
        if (stop<G.tau+exit*tick-lip && !notches.some(a=>a>at && a<stop)) {
          rim.push(...gripRim(D,angle,stop,at)); angle=stop;
        } else throw Error("No clear rim position for this grip.");
      } else {
        rim.push(...arc(D,angle,at-half),point(at,D-.8));
        angle=at+half;
      }
    }
    rim.push(...arc(D,angle,G.tau+exit*tick-lip));
    // The bore needs two cuts to the slot. Both end at the start arc.
    const loop=[...wall,...rim];
    const small=[...loop.slice(cut,other+1),...arc(bore,tick,0)];
    const large=[...loop.slice(other),...loop.slice(0,cut+1),...arc(bore,G.tau,tick)];
    const sectors=[small,large].map(s=>s.filter((p,i)=>{
      const q=s[(i+1)%s.length];
      return Math.hypot(p[0]-q[0],p[1]-q[1])>1e-5;
    }));
    // The first layer spreads on the bed. Keep that lip off the spindle.
    return G.bevel(G.extrude(sectors,thickness),([x,y])=>Math.hypot(x,y)<bore+1e-3,sectors);
  }
  function branchedGrips(tracks,path,D) {
    const n=tracks.length, ideal=ring/n, chosen=[];
    const width=2*Math.asin(8/(D+1.2))/tick, apart=(a,b)=>Math.abs(wrap(a-b+12)-12);
    tracks.forEach(({spokes},i)=>{
      const exit=wrap(spokes.find(s=>s.outer<0).tick);
      let best=-Infinity, centre;
      for (let k=2;k<=20;k++) {
        const a=k+(i+.5)/n;
        if (apart(a,exit)<2.2) continue;
        const spacing=Math.min(ideal,...chosen.map(b=>apart(a,b)));
        if (spacing<1.3) continue;
        let overlaps=0;
        for (let j=0;j<i;j++) for (const {heading} of path) {
          const d=apart(a-heading[i],chosen[j]-heading[j]);
          if (d<width) overlaps+=1-d/width;
        }
        const score=spacing/ideal-overlaps/path.length;
        if (score>best+1e-9) { best=score; centre=a; }
      }
      if (centre===undefined) throw Error("No clear rim position for this grip.");
      chosen.push(centre);
    });
    return chosen.map(t=>t*tick);
  }
  function branchedSteps(path,pitch,parts) {
    const moves=[];
    for (let i=1;i<path.length;i++) {
      const a=path[i-1], b=path[i], sign=Math.sign(b.level-a.level);
      const changes=b.heading.flatMap((h,k)=>h===a.heading[k]?[]:
        ["ABC"[k]+" "+Math.abs(h-a.heading[k])*15+"° "+(h>a.heading[k]?"CCW":"CW")]);
      if (!moves.length || changes.length || moves.at(-1).sign!==sign)
        moves.push({changes,sign,heading:b.heading,count:0});
      Object.assign(moves.at(-1),{count:moves.at(-1).count+1,level:b.level});
    }
    const startText="Line up the round starting holes of all the slots. Stand the pin in them.";
    const winText="The pin has left every slot and cleared every rim. The stack stays on the spindle.";
    const walkthrough=[{caption:startText,parts}];
    for (const {changes,sign,heading,count,level} of moves)
      walkthrough.push({caption:(changes.length?"From above, turn "+changes.join(", ")+". ":"")+
        "Slide the pin "+(sign>0?"outward":"inward")+" by "+count+" ring"+(count===1?"":"s")+" ("+
        +(pitch*count).toFixed(1)+" mm).",parts:pose(parts,heading,start+level*pitch)});
    const release=7+gripRise, last=moves.at(-1);
    walkthrough.push({caption:"Keep the discs still. Slide the pin another "+release+" mm outward to clear the whole stack.",
      parts:pose(parts,last.heading,start+last.level*pitch+release)});
    return {walkthrough,startText,winText,solution:"Look from above and keep the pin on one straight line from the spindle. CW means clockwise, CCW counterclockwise. One ring is "+pitch+" mm.\n\n"+
      moves.map(({changes,sign,count},i)=>(i+1)+". "+[...changes,(sign>0?"out ":"in ")+count].join(", ")).join("\n")};
  }
  engines.dials={
    title:"Dials", subtitle:"Branching slots", legacy, solve:tracks=>escape(tracks).path, explore, escape, sound,
    generationFields:[["discs","Disc count",2,3],["levels","Rings",5,6],
      ["minimum","Minimum crossings",8,60],["maximum","Maximum crossings",8,60]],
    printFields:[["pitch","Ring spacing (mm)",7,10,.2],
      ["thickness","Disc thickness (mm)",2.4,4,.2],...legacy.printFields.slice(2)],
    get fields() { return [...this.generationFields,...this.printFields]; },
    defaults(level,size) {
      return {discs:level<2?2:3,levels:5,minimum:lengths[level][0],maximum:lengths[level][1],
        pitch:[7,8,9.2][size],thickness:3,diameter:3.6,gap:.4,play:.2};
    },
    build(params,level,seed) {
      const {tracks,choices,ends,turns}=compose(params,level,seed);
      const {pitch,thickness,diameter,gap,play}=params;
      const {path,crossings}=escape(tracks);
      const H=tracks[0].levels[1], D=start+H*pitch-1, stack=thickness*tracks.length;
      const grips=branchedGrips(tracks,path,D);
      const parts=tracks.map((track,i)=>{
        const mesh=branchedDisc(track,i,D,pitch,diameter/2+gap,axle+play,thickness,grips[i]);
        const {lo,hi}=G.bounds(mesh.v);
        return G.part("Disc "+"ABC"[i],mesh,colors[i+1],
          [(lo[0]+hi[0])/2,(lo[1]+hi[1])/2,foot+stack-(i+.5)*thickness]);
      });
      const height=foot+stack+2, pinLength=stack+1.6+cap;
      parts.push(G.part("Spindle",G.peg(14,axle,foot,height),dark,[0,0,height/2]),
        G.part("Pin",G.peg(6,diameter/2,cap,pinLength),colors[0],
          [0,start,foot+stack+cap-pinLength/2],0,true));
      return {parts,layout:{tracks,branched:true},metric:[crossings,"crossings"],
        secondary:[choices,"choices on the way"],
        difficulty:{value:turns,unit:"turns",metric:"Shortest solution"},
        rules:"Free the pin. Turn the discs by their tabs and slide the pin along the slots, in or out, until it leaves the rim. Every slot branches, and "+
          ends+" places are dead ends. Never lift the pin. A crossing moves the pin by one ring.",
        print:"Print the discs flat and both pegs on their wide ends. Each slot runs clockwise from its round starting hole when the disc is the right way up. Put the disc with two edge notches on the spindle first and the disc with one notch on top. Line up the round holes and stand the pin in them, wide end up.",
        path,...branchedSteps(path,pitch,parts)};
    }
  };
})();
