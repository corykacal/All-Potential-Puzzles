// Radial split-ring puzzles. See search.py and research/puzzles/wire_projection.md.
// Millimetres, unwrapped radians, positive angles counterclockwise from +X.
(() => {
  "use strict";
  const {engines}=PuzzleLab, {range,tau}=PuzzleGeometry;
  const mod=(x,n)=>((x%n)+n)%n;
  const wrap=a=>mod(a+Math.PI,tau)-Math.PI;
  function model(rails=2,sectors=4,scale=1) {
    if (![2,3,4].includes(rails) || ![3,4].includes(sectors) ||
        !Number.isFinite(scale) || scale<0.8 || scale>1.4)
      throw Error("Choose two to four rails, three or four sectors and a supported scale.");
    const pitch=22*scale, d=8*scale, gap=4.8*scale, base=3.5*scale;
    const angle=tau/sectors, outer=rails*pitch, L=outer/2, h=(gap+d)/2;
    const offset=L-Math.sqrt(L*L-h*h), rodRadius=3.75*scale;
    if (!(base<=rodRadius && rodRadius<=d/2 && h<2*base && h<L && pitch/2>d &&
          pitch/2>offset+h && pitch*Math.sin(angle/2-Math.asin(h/pitch))>d))
      throw Error("Insufficient spacing between rail, spoke and opening.");
    return {rails,sectors,scale,pitch,d,gap,base,angle,outer,L,h,offset,rodRadius,
      periphery:(rails-2)*sectors+1,end:(rails-1)*sectors+1};
  }
  const band=(m,u)=>u?Math.floor((u-1)/m.sectors)+1:0;
  function edgesFor(m) {
    const edges=[];
    function cell(k,j) {
      if (k===0) return 0;
      return k===m.rails?m.end:(k-1)*m.sectors+mod(j,m.sectors)+1;
    }
    for (let k=1;k<=m.rails;k++) for (let j=0;j<m.sectors;j++)
      edges.push([cell(k-1,j),cell(k,j),"arc",k,j]);
    for (let k=1;k<m.rails;k++) for (let j=0;j<m.sectors;j++)
      edges.push([cell(k,j-1),cell(k,j),"spoke",k,j]);
    return edges;
  }
  function adjacency(m,edges,ids) {
    const neighbors=range(m.end+1).map(()=>[]);
    for (const id of ids) {
      const [a,b]=edges[id];
      neighbors[a].push([b,id]); neighbors[b].push([a,id]);
    }
    return neighbors;
  }
  function routeInTree(m,edges,cuts) {
    if (!Array.isArray(cuts) || cuts.length!==m.end || new Set(cuts).size!==m.end ||
        cuts.some(i=>!Number.isInteger(i) || i<0 || i>=edges.length))
      throw Error("Check the number and IDs of the gate cuts.");
    const neighbors=adjacency(m,edges,cuts), queue=[m.periphery], prev=[], gate=[];
    prev[m.periphery]=-1;
    for (const u of queue) for (const [v,i] of neighbors[u]) if (prev[v]===undefined) {
      prev[v]=u; gate[v]=i; queue.push(v);
    }
    // A connected graph with one fewer edge than vertices is a tree.
    if (queue.length!==m.end+1) throw Error("The cuts do not form a spanning tree.");
    const cells=[m.end], route=[];
    for (let u=m.end;u!==m.periphery;u=prev[u]) {
      cells.push(prev[u]); route.push(gate[u]);
    }
    return {cells:cells.reverse(),route:route.reverse()};
  }
  function score(m,edges,cells,route) {
    let prior=0,reversals=0,switches=0,straight=0;
    route.forEach((id,i)=>{
      const delta=band(m,cells[i+1])-band(m,cells[i]);
      if (delta) {
        if (prior && prior!==delta) reversals++;
        prior=delta;
      }
      if (!i) return;
      if (edges[id][2]!==edges[route[i-1]][2]) switches++;
      else if (delta && cells[i]) straight++;
    });
    return [route.length,reversals,switches,straight?-straight:0];
  }
  function compare(a,b) {
    for (let i=0;i<a.length;i++) if (a[i]!==b[i]) return a[i]-b[i];
    return 0;
  }

  // Match the repository's reflection filter, score and tie-breaking order.
  const catalogs=new Map();
  function catalog(rails=2,sectors=4) {
    const key=rails+"/"+sectors;
    if (catalogs.has(key)) return catalogs.get(key);
    const m=model(rails,sectors), edges=edgesFor(m), rows=[];
    const flips=edges.map(([,,kind,,j],i)=>i-j+mod(-j-(kind==="arc"?1:0),sectors));
    const cuts=[];
    function record() {
      const sorted=cuts.slice().sort((a,b)=>a-b);
      const reflected=cuts.map(i=>flips[i]).sort((a,b)=>a-b);
      if (compare(sorted,reflected)>0) return;
      const {cells,route}=routeInTree(m,edges,sorted);
      rows.push({cuts:sorted,score:score(m,edges,cells,route)});
    }
    if (rails<4) {
      // Enumerate only acyclic subsets. Roll back the component merge on return.
      const parent=range(m.end+1);
      function root(x) { while (x!==parent[x]) x=parent[x]; return x; }
      function extend(first) {
        if (cuts.length===m.end) return record();
        for (let i=first;i<=edges.length-m.end+cuts.length;i++) {
          const a=root(edges[i][0]), b=root(edges[i][1]);
          if (a===b) continue;
          parent[a]=b; cuts.push(i);
          extend(i+1);
          cuts.pop(); parent[a]=a;
        }
      }
      extend(0);
    } else {
      // Four rails: search just the maximum-length family. Every pocket
      // must occur once on a simple path from the starting pocket to outside.
      const neighbors=adjacency(m,edges,range(edges.length)), seen=new Set([m.periphery]);
      function visit(u) {
        if (u===m.end) { if (cuts.length===m.end) record(); return; }
        for (const [v,i] of neighbors[u]) if (!seen.has(v)) {
          seen.add(v); cuts.push(i); visit(v); cuts.pop(); seen.delete(v);
        }
      }
      visit(m.periphery);
    }
    rows.sort((a,b)=>compare(b.score,a.score)||compare(a.cuts,b.cuts));
    catalogs.set(key,rows);
    return rows;
  }

  // Both the mesh maker and the clearance certificate use these primitives.
  function geometry(m,cuts) {
    const arcs=[], rods=[], holes=new Set(cuts);
    for (let k=1;k<=m.rails;k++) {
      const r=k*m.pitch, a=Math.asin(m.h/r), angles=[];
      for (let j=0;j<m.sectors;j++) if (holes.has((k-1)*m.sectors+j))
        angles.push((j+0.5)*m.angle);
      if (!angles.length) arcs.push([r,0,tau]);
      angles.forEach((p,i)=>arcs.push([r,p+a,(angles[i+1]??angles[0]+tau)-a]));
      if (k===m.rails) continue;
      for (let j=0;j<m.sectors;j++) {
        const angle=j*m.angle;
        if (holes.has((m.rails+k-1)*m.sectors+j)) {
          const c=r+m.pitch/2+m.offset;
          rods.push([angle,r,c-m.h],[angle,c+m.h,r+m.pitch]);
        } else rods.push([angle,r,r+m.pitch]);
      }
    }
    return {arcs,rods};
  }
  function motionsFor(m,edges,cells,route) {
    const motions=[[(m.rails-0.5)*m.pitch,m.angle/2]], crossings=[];
    function add(r,t,id=null) {
      const [a,b]=motions.at(-1);
      const phi=b+wrap(t-b);
      if (Math.abs(r-a)+Math.abs(phi-b)<=1e-8) return;
      motions.push([r,phi]); crossings.push(id);
    }
    route.forEach((id,i)=>{
      const [,q,kind,k,j]=edges[id], u=cells[i], v=cells[i+1];
      if (kind==="arc") {
        add((band(m,u)+0.5)*m.pitch,(j+0.5)*m.angle);
        add((band(m,v)+0.5)*m.pitch,(j+0.5)*m.angle,id);
      } else add((k+0.5)*m.pitch,(j+(v===q?0.5:-0.5))*m.angle,id);
    });
    const [r,t]=motions.at(-1);
    add(r+12*m.scale,t);
    return {motions,crossings};
  }

  function angularDistance(a,b,c,d) {
    if (d-c>=tau-1e-12) return 0;
    return Math.max(0,Math.abs(wrap((a+b-c-d)/2))-(Math.abs(a-b)+d-c)/2);
  }
  function closest(lo,hi,u,v,angle) {
    const c=Math.cos(angle),s=Math.sin(angle);
    function edge(x,l,h) {
      const y=Math.min(h,Math.max(l,x*c));
      return Math.hypot(y-x*c,x*s);
    }
    return Math.min(edge(lo,u,v),edge(hi,u,v),edge(u,lo,hi),edge(v,lo,hi));
  }
  // Squared distance to the hoop is affine in the cosine of its local
  // parameter. Minimize at both extremes over the entire slide or sweep.
  function clearance(m,{arcs,rods},[a,t],[b,w]) {
    if (Math.min(a,b)<=0 || (Math.abs(a-b)>1e-7 && Math.abs(t-w)>1e-7))
      throw Error("Expected one radial slide or one orbital sweep.");
    let best=Infinity;
    const lo=Math.min(a,b),hi=Math.max(a,b);
    function obstacle(x,y,l,h) {
      const angle=angularDistance(t,w,l,h);
      best=Math.min(best,Math.hypot(m.h,closest(lo+m.offset,hi+m.offset,x,y,angle)),
        closest(lo+2*m.L,hi+2*m.L,x,y,angle));
    }
    for (const [r,l,h] of arcs) obstacle(r,r,l,h);
    for (const [phi,x,y] of rods) obstacle(x,y,phi,phi);
    return best-m.d;
  }
  function solve(input,cuts) {
    // Accept either the six fields of a checked-in design.json model or
    // the derived browser model. Always recompute the geometry from pitch.
    if (!input || !Number.isInteger(input.rails) || !Number.isInteger(input.sectors) ||
        !Number.isFinite(input.pitch)) throw Error("Incomplete wire model.");
    const m=model(input.rails,input.sectors,input.pitch/22);
    for (const [key,value] of Object.entries(m)) if (Object.hasOwn(input,key) &&
        (!Number.isFinite(input[key]) || Math.abs(input[key]-value)>1e-8))
      throw Error("Wire dimensions must scale together. Check "+key+".");
    const edges=edgesFor(m), {cells,route}=routeInTree(m,edges,cuts);
    const {motions,crossings}=motionsFor(m,edges,cells,route), shapes=geometry(m,cuts);
    const margins=motions.slice(1).map((to,i)=>clearance(m,shapes,motions[i],to));
    const minClearance=Math.min(...margins);
    if (!(minClearance>=0.8)) throw Error("The route misses the 0.8 mm clearance requirement.");
    return {model:m,cuts:cuts.slice(),edges,cells,route,motions,crossings,
      score:score(m,edges,cells,route),clearance:margins,minClearance};
  }

  function limits({rails,sectors,crossings}) {
    const rows=catalog(rails,sectors);
    const values=[...new Set(rows.map(a=>a.score[0]))].sort((a,b)=>a-b);
    const length=values.reduce((best,x)=>Math.abs(crossings-x)<Math.abs(crossings-best)?x:best);
    const count=rows.filter(a=>a.score[0]===length).length;
    // Keep rank 1 valid for saved recipes even when the editor has only
    // one distinct layout and therefore offers no manual rank override.
    return {crossings:{values},rank:count===1?{values:[0]}:{min:0,max:Math.min(64,count)}};
  }
  const fields=[["rails","Concentric rails",2,4],["sectors","Sectors",3,4],
    ["crossings","Gate crossings",1,13],["rank","Top rank (0 = seed)",0,64]];
  engines.relay={
    title:"Relay",subtitle:"Free the ring",model,catalog,solve,geometry,clearance,limits,
    fields,generationFields:fields,printFields:[["pitch","Rail spacing (mm)",18,30]],
    // Change the shortest route through the five gates, keeping the same
    // two rails, four sectors and ring. One crossing would be a direct exit.
    defaults:(level,size)=>({rails:2,sectors:4,crossings:level+2,rank:0,pitch:[18,22,27][size]}),
    build({rails,sectors,crossings,rank,pitch},level,seed) {
      const m=model(rails,sectors,pitch/22);
      const pool=catalog(rails,sectors).filter(a=>a.score[0]===crossings);
      if (!pool.length || rank>pool.length) throw Error("Choose an available route length and rank.");
      // Rank is local to the chosen length. The seeded cycle includes every
      // candidate, with the two original first-ranked designs at seed 42.
      const index=rank?rank-1:mod(seed-42,pool.length);
      const layout=solve(m,pool[index].cuts);
      layout.rank=index+1;
      const parts=relayParts(layout.model,layout.cuts,geometry(layout.model,layout.cuts));
      const guide=relayMotion(parts,layout);
      const footprint=parts[0].size.slice(0,2).map(x=>Math.ceil(10*x)/10).join(" × ");
      const fit=pitch>18?"If it won’t fit, reduce rail spacing and regenerate both parts together. ":
        "This is the smallest spacing. Use a larger bed or choose fewer rails if needed. ";
      const pattern=rails+" rails, "+sectors+" sectors, "+crossings+" crossings"+
        (rank?", rank "+rank:"")+".";
      return {parts,layout,...guide,
        difficulty:{value:layout.route.length,unit:"crossings",metric:"Shortest solution"},
        metric:[layout.route.length,"crossings"],secondary:[layout.minClearance.toFixed(2)+" mm","nominal clearance"],
        rules:"Free the split ring from the frame. Keep both parts rigid. Pass the ring opening through gaps in the rails and spokes. Count each gate crossed, even when one push crosses several. Finish with the ring fully outside.",
        print:pattern+" Print the frame and ring separately with their flat faces down, at 100% in millimeters. Allow "+footprint+" mm for the frame. "+fit+"At "+pitch+" mm spacing the nominal ring opening is "+m.gap.toFixed(2)+" mm. Check the rounded undersides and clean the gaps. Never force a crossing. The clearance estimate assumes ideal rigid parts."};
    }
  };
})();
