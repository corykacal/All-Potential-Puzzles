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
      if (/^Pin/.test(p.name)) return {...p,center:[0,radius,p.center[2]]};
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
      return {parts,bed:216,layout:{tracks},metric:[path.length-1,"crossings"],secondary:[runs,"radial runs"],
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
  // Slots meet on a regular web: every ring, every 30 degrees. Each place on
  // the web is used, so a disc reads as a round maze with no empty patches.
  const cell=2, arcSpan=8;
  // Long parallel arcs leave thin flexible walls between them.
  const wallRun=3, unused=2;
  function tree(pick,levels) {
    const arcs=[{level:0,from:0,to:0}], spokes=[], used=new Set([0]), edges=new Set();
    const at=(l,t)=>l*ring+wrap(t);
    function sturdy(l,t) {
      return [l-1,l+1].every(k=>{
        if (k<0 || k>=levels) return true;
        const both=u=>(u===t || edges.has(at(l,u))) && edges.has(at(k,u));
        if (!both(t)) return true;
        let n=1;
        for (const d of [-cell,cell]) for (let u=t+d;n<wallRun && both(u);u+=d) n++;
        return n<wallRun;
      });
    }
    // Headings are 0 outward, 1 clockwise, 2 inward, 3 back.
    function grow({level,tick,id},h) {
      const a=arcs[id];
      if (h%2) {
        const t=tick+(h===1?cell:-cell), from=Math.min(t,tick);
        // The pin starts at the closed end that runs clockwise only.
        if ((!id && h===3) || used.has(at(level,t)) || a.to-a.from>=arcSpan || !sturdy(level,from)) return null;
        edges.add(at(level,from));
        used.add(at(level,t));
        if (h===1) a.to=t; else a.from=t;
        return {level,tick:t,id};
      }
      const l=level+1-h;
      if (l<0 || l>=levels || used.has(at(l,tick)) || (!id && !tick)) return null;
      const next=arcs.push({level:l,from:tick,to:tick})-1;
      used.add(at(l,tick));
      spokes.push({level:Math.min(l,level),tick,inner:h?next:id,outer:h?id:next});
      return {level:l,tick,id:next};
    }
    const live=[grow({level:0,tick:0,id:0},1)];
    // Mostly go on from the newest place. That gives long winding corridors.
    while (live.length) {
      const i=pick(10)<8?live.length-1:pick(live.length), ways=[0,1,2,3];
      let next=null;
      while (ways.length && !next) next=grow(live[i],ways.splice(pick(ways.length),1)[0]);
      if (next) live.push(next); else live.splice(i,1);
    }
    if (used.size<levels*ring/cell-unused) return null;
    // Leave the rim clear for the seam and the index notches.
    const exits=arcs.flatMap(({level,from,to},id)=>level<levels-1?[]:
      G.range((to-from)/cell+1).map(k=>[id,from+k*cell]).filter(([,t])=>wrap(t)>=4 && wrap(t)<=20));
    if (!exits.length) return null;
    const [inner,tick]=exits[pick(exits.length)];
    spokes.push({level:levels-1,tick,inner,outer:-1});
    // Each spoke's tick is stored on the unwrapped scale of both its arcs,
    // because a new arc takes the tick of the arc it grew from.
    return {levels:[0,levels],arcs,spokes};
  }
  // Cut every narrow wall between neighbouring rings. Whatever then falls off
  // the main body hangs on those walls alone, so it must be a small piece.
  const flap=.1;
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
  // A station is packed into one number, because the search compares many.
  function explore(tracks) {
    const size=tracks.map(t=>t.arcs.length), total=size.reduce((a,b)=>a*b,1);
    // Every way from an arc, as its share of the packed number. -1 leaves.
    let unit=1;
    const discs=tracks.map((track,i)=>{
      const u=unit, ways=links(track).map(d=>[1,-1].map(k=>
        [...new Set(d[k].map(x=>x.to))].map(to=>to<0?-1:to*u)));
      unit*=size[i];
      return {u,n:size[i],ways};
    });
    const depth=new Int32Array(total).fill(-1), prev=new Int32Array(total), count=new Int32Array(total);
    const queue=[0];
    let goal=-1;
    depth[0]=0;
    for (const at of queue) {
      let ways=0;
      for (const k of [0,1]) {
        let next=[0], out=true;
        for (const {u,n,ways:all} of discs) {
          const to=all[Math.floor(at/u)%n][k], more=[];
          out&&=to.includes(-1);
          for (const a of next) for (const b of to) if (b>=0) more.push(a+b);
          next=more;
        }
        ways+=next.length;
        if (out) { ways++; if (goal<0) goal=at; }
        for (const b of next) if (depth[b]<0) {
          depth[b]=depth[at]+1;
          prev[b]=at;
          queue.push(b);
        }
      }
      count[at]=ways;
    }
    if (goal<0) return null;
    let choices=0;
    for (let p=goal;;p=prev[p]) {
      if (count[p]-(p?1:0)>=2) choices++;
      if (!p) break;
    }
    return {crossings:depth[goal]+1,choices,stations:queue.length,
      ends:queue.filter(p=>p && count[p]===1).length};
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
  const lengths=[[11,15],[20,25],[26,33],[34,46]], efforts=[[0,18],[20,32],[34,46],[48,200]];
  function compose({discs,levels,minimum,maximum},level,seed) {
    if (minimum>maximum) throw Error("Minimum crossings must be no greater than maximum crossings.");
    const pick=random(seed+level*1000003), middle=(minimum+maximum)/2;
    // The turns of neighbouring levels must not overlap at their own settings.
    const preset=minimum===lengths[level][0] && maximum===lengths[level][1];
    const draw=()=>{
      for (;;) {
        const t=tree(pick,levels);
        if (t && sound(t)) return t;
      }
    };
    // Gates that stood in line from the start would look like a finished puzzle.
    const exit=t=>wrap(t.spokes.find(s=>s.outer<0).tick);
    const spread=tracks=>tracks.every((a,i)=>tracks.slice(i+1).every(b=>Math.abs(exit(a)-exit(b))>=4));
    const rate=(tracks,r=explore(tracks))=>!r?-Infinity:-(spread(tracks)?0:99)
      -4*Math.max(0,minimum-r.crossings,r.crossings-maximum)-.1*Math.abs(r.crossings-middle)
      +2*Math.min(r.choices,decisions(r.crossings))+.3*Math.min(r.ends,2*discs*levels);
    for (let round=0;round<20;round++) {
      // A shelf of discs is quick to fill. Swap one disc of the stack at a time.
      const shelf=G.range(48).map(draw);
      let chosen=G.range(discs), score=-Infinity;
      for (let i=0;i<2*discs;i++) for (let j=0;j<shelf.length;j++) {
        if (chosen.includes(j)) continue;
        const trial=chosen.slice();
        trial[i%discs]=j;
        const s=rate(trial.map(i=>shelf[i]));
        if (s>score) { chosen=trial; score=s; }
      }
      const tracks=chosen.map(i=>shelf[i]), found=explore(tracks);
      if (found && spread(tracks) && found.crossings>=minimum && found.crossings<=maximum &&
          found.choices>=decisions(found.crossings)) {
        const turns=escape(tracks,[1,0,2]).turns;
        if (!preset || turns>=efforts[level][0] && turns<=efforts[level][1]) return {tracks,...found,turns};
      }
    }
    throw Error("No branched stack fits this crossing range. Widen the range or try another seed.");
  }

  // Trace the slot with its wall on the right, from one side of the exit to
  // the other. Headings are 0 outward, 1 clockwise, 2 inward, 3 back.
  const startHole=.9, ease=.8;
  // The flange of the pin hangs between the stack and the base, so the stack
  // stands a little higher than in the first design. The play under the cap
  // lets the discs tip, and the foot of the pin must still miss the table.
  const lift=5.4, hub=12.5;
  // Half of the gate at the exit, from the slot out to the rim. Two horns
  // stand out from the disc. They show the way out and turn the disc.
  function gateSide(D,w) {
    const tip=2.8, flare=1.4, root=2, X=w+flare+2*tip, y=D+gripRise-tip;
    const cy=Math.sqrt((D+root)**2-(X+root)**2), foot=Math.atan2(X+root,cy), out=[[w,D]];
    for (let k=0;k<=16;k++) {
      const u=Math.PI*k/16;
      out.push([w+flare+tip*(1-Math.cos(u)),y+tip*Math.sin(u)]);
    }
    for (let k=0;k<=8;k++) {
      const u=Math.PI-(Math.PI/2-foot)*k/8;
      out.push([X+root+root*Math.cos(u),cy-root*Math.sin(u)]);
    }
    return out;
  }
  // Slot walls stay within .02 mm of a true circle.
  function bend(r,a,b) {
    const n=Math.ceil(Math.abs(b-a)/(2*Math.acos(1-.02/r)));
    return G.range(n+1).map(i=>point(a+(b-a)*i/n,r));
  }
  function branchedDisc({levels,arcs,spokes},index,D,pitch,w,bore,thickness) {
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
    const exit=wrap(spokes.find(s=>s.outer<0).tick), gate=gateSide(D,w);
    const wall=gate.slice().reverse().map(([x,y])=>point(exit*tick,y,-x));
    let l=H-1, t=exit, h=2, cut, other;
    const around=(a,R,radius,from,to)=>{
      const n=Math.max(1,Math.ceil(Math.abs(to-from)/(G.tau/28)-1e-9));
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
        // Two straight walls meet at a corner. Round it for the pin.
        const arcwise=h%2?h:g, side=h%2?g:h;
        const rho=arcwise===1?R-w:R+w, x=side===0?w:-w;
        const step=g=>[[0,1],[1,0],[0,-1],[-1,0]][g], y=Math.sqrt(rho*rho-w*w);
        const end=(g,s)=>step(g)[0]?[x+s*ease*step(g)[0],Math.sqrt(rho*rho-(w+ease)**2)]:[x,y+s*ease*step(g)[1]];
        const [p,q]=[end(h,-1),end(g,1)];
        for (let k=0;k<=4;k++) {
          const t=k/4, mix=i=>(1-t)**2*p[i]+2*t*(1-t)*[x,y][i]+t*t*q[i];
          wall.push(point(a,mix(1),mix(0)));
        }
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
        const near=turn===1?Math.asin((w+ease)/rho):!l && !t?Math.asin(mouth(rho)[0]/rho):0;
        const ahead=cells.get(key(l,t+d)), far=ahead[(h+1)%4]?Math.asin((w+ease)/rho):
          !l && !wrap(t+d)?Math.asin(mouth(rho)[0]/rho):0;
        wall.push(...bend(rho,a+d*near,a+d*(tick-far)).slice(1,-1));
        t=wrap(t+d);
        if (!l && t===1 && d===1) other=wall.length;
      } else {
        l+=h===0?1:-1;
        if (l===H) break;
      }
    }
    wall.push(...gate.map(([x,y])=>point(exit*tick,y,x)));
    const rim=[], [x,y]=gate.at(-1), lip=Math.atan2(x,y), half=tick/12;
    let angle=exit*tick+lip;
    for (const at of G.range(index+1).reverse().map(i=>G.tau-i*tick/3)) {
      rim.push(...arc(D,angle,at-half),point(at,D-.8));
      angle=at+half;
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
    // The first layer spreads on the bed. Keep that lip off spindle and pin.
    return G.bevel(G.extrude(sectors,thickness),undefined,sectors);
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
    const winText="The gates are in line and the pin has left between them. The stack stays on the spindle.";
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
  // Play one move at a time. A disc turns by one place of the web while the
  // pin stays in its arc. The pin slides only where every slot lets it.
  const practice={
    names:n=>n===2?["Top disc","Bottom disc"]:["Top disc","Middle disc","Bottom disc"],
    start:tracks=>({level:0,at:tracks.map(()=>0),heading:tracks.map(()=>0)}),
    solved:state=>state.at[0]<0,
    act(tracks,state,{disc,turn,slide}) {
      const names=this.names(tracks.length), fail=why=>({state,why});
      if (this.solved(state)) return fail("The pin is already free.");
      if (!slide) {
        const heading=state.heading.slice(), {from,to}=tracks[disc].arcs[state.at[disc]];
        heading[disc]+=turn*cell;
        if (heading[disc]<from || heading[disc]>to)
          return fail("The pin stops the "+names[disc].toLowerCase()+". Its slot ends here on that side.");
        return {state:{...state,heading}};
      }
      const ways=tracks.map((track,i)=>links(track)[state.at[i]][slide].find(x=>x.tick===state.heading[i]));
      const shut=names.filter((_,i)=>!ways[i]);
      if (shut.length) return fail("The pin cannot slide "+(slide>0?"out":"in")+" here. "+
        (shut.length===1?"The "+shut[0].toLowerCase()+" blocks it.":
          shut.length===3?"All three discs block it.":names.length===2?"Both discs block it.":
          "The "+shut.map(x=>x.split(" ")[0].toLowerCase()).join(" and ")+" discs block it."));
      const at=ways.map(x=>x.to), out=at.filter(x=>x<0).length;
      if (out && out<at.length) return fail("Not every gate is at the pin. Bring all the gates together first.");
      return {state:{...state,level:state.level+slide,at}};
    },
    // The fewest moves of this kind from any position to the way out.
    route(tracks,from) {
      const name=s=>s.at.join()+":"+s.heading.join(), seen=new Set([name(from)]), queue=[{state:from}];
      const moves=[{slide:1},{slide:-1},...tracks.flatMap((_,disc)=>[{disc,turn:1},{disc,turn:-1}])];
      for (const node of queue) {
        if (this.solved(node.state)) {
          const path=[];
          for (let p=node;p.prev;p=p.prev) path.push(p.move);
          return path.reverse();
        }
        for (const move of moves) {
          const {state,why}=this.act(tracks,node.state,move);
          if (why || seen.has(name(state))) continue;
          seen.add(name(state));
          queue.push({state,move,prev:node});
        }
      }
      return null;
    },
    frame(result,state,caption) {
      const radius=start+state.level*result.recipe.params.pitch+(this.solved(state)?7+gripRise:0);
      return {parts:pose(result.walkthrough[0].parts,state.heading,radius),caption,duration:this.solved(state)?800:420};
    }
  };
  engines.dials={
    title:"Dials", subtitle:"Branching slots", legacy, practice, solve:tracks=>escape(tracks).path, explore, escape, sound,
    generationFields:[["discs","Disc count",2,3],["levels","Rings",5,6],
      ["minimum","Minimum crossings",8,60],["maximum","Maximum crossings",8,60]],
    printFields:[["pitch","Ring spacing (mm)",7,10,.2],
      ["thickness","Disc thickness (mm)",2.4,4,.2],...legacy.printFields.slice(2,4),
      ["play","Axle clearance per side (mm)",.2,.4,.05]],
    get fields() { return [...this.generationFields,...this.printFields]; },
    defaults(level,size) {
      return {discs:level<2?2:3,levels:level<3?5:6,minimum:lengths[level][0],maximum:lengths[level][1],
        pitch:[7,8,9.2][size],thickness:3,diameter:3.6,gap:.4,play:.3};
    },
    build(params,level,seed) {
      const {tracks,choices,ends,turns}=compose(params,level,seed);
      const {pitch,thickness,diameter,gap,play}=params;
      const {path,crossings}=escape(tracks);
      const H=tracks[0].levels[1], D=start+H*pitch-1, stack=thickness*tracks.length;
      const parts=tracks.map((track,i)=>{
        const mesh=branchedDisc(track,i,D,pitch,diameter/2+gap,axle+play,thickness);
        const {lo,hi}=G.bounds(mesh.v);
        return G.part("Disc "+"ABC"[i],mesh,colors[[1,3,5][i]],
          [(lo[0]+hi[0])/2,(lo[1]+hi[1])/2,lift+stack-(i+.5)*thickness]);
      });
      const height=lift+stack+2, pinLength=stack+1.6+cap;
      parts.push(G.part("Spindle",G.peg(hub,axle,lift,height),dark,[0,0,height/2]),
        G.part("Pin",G.peg(6,diameter/2,cap,pinLength),colors[0],
          [0,start,lift+stack+cap-pinLength/2],0,true));
      return {parts,bed:216,pinHole:diameter/2+gap+startHole,layout:{tracks,branched:true},metric:[crossings,"crossings"],
        secondary:[choices,"choices on the way"],
        difficulty:{value:turns,unit:"turns",metric:"Shortest solution"},
        rules:"Free the pin. Bring the two-horned gates of all the discs together and slide the pin out between them. Turn the discs by their gates and slide the pin along the slots, in or out. Every slot branches, and "+
          ends+" places are dead ends. The pin has a wide foot under the stack and a screw cap on top, so it leaves only through the gates. A crossing moves the pin by one ring.",
        print:"Print the discs flat and both pegs on their wide ends, caps opening up. Each slot runs clockwise from its round starting hole when the disc is the right way up. Put the disc with two edge notches on the spindle first and the disc with one notch on top. Lower every disc over the pin as well, through its round hole, then screw the small cap onto the pin. Use strongly different colors for the discs. The slots of the lower disc then show through the upper one. Clear filament for the top disc makes an easier game.",
        path,...branchedSteps(path,pitch,parts)};
    }
  };
})();
