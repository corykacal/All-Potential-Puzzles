// Two channel decks, a port sheet and two slotted covers. One loose ball.
// See ../research/universal/realization.md §§1–6 for the guided-motion model.
// This engine marks one goal and charges one per completed row traversal.
// Reach and Every row use reversible edges. The weighted, directed extension
// in §7 needs its own layered graph, reader and budget check.
// PuzzleLab.engines.channel.construct({
//   vertices:["A","B"], start:"A", goal:"B",
//   edges:[{from:"A",to:"B",label:"east",reverse:"west"}, ["B","B","turn"]]
// }, {ball:6,objective:"Every row"})
// recover(parts, legend) reads the geometry. The optional legend supplies only
// the names of stations and the two action names for each numbered row.
(() => {
  "use strict";
  const {engines, colors, dark, random, choose} = PuzzleLab, G = PuzzleGeometry;
  const range = G.range, rim = 5.6, slit = 1.2, cap = 1.6, spacer = 2.4;
  const demand = (ok,msg) => { if (!ok) throw Error("Channel · "+msg); };
  const id = x => Number.isSafeInteger(x) || (typeof x === "string" && x.trim().length > 0);
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const round = x => Math.round(x*1000)/1000;

  function normalize(input) {
    const n = input?.vertices;
    const vertices = Number.isInteger(n) && n > 0 && n <= 16 ? range(n) : n;
    demand(Array.isArray(vertices) && vertices.length && vertices.length <= 16 &&
      Array.from(vertices).every(id) && new Set(vertices).size === vertices.length,
      "Supply 1–16 distinct station IDs or a station count.");
    const start = input.start ?? input.root ?? vertices[0], goal = input.goal ?? start;
    demand(vertices.includes(start) && vertices.includes(goal), "Unknown start or goal station.");
    demand(Array.isArray(input.edges) && input.edges.length <= 24, "Supply an array of at most 24 rows.");
    const edges = Array.from(input.edges,(e,i) => {
      const [from,to,label="R"+(i+1),reverse=label] = Array.isArray(e)
        ? e : [e?.from,e?.to,e?.label,e?.reverse];
      demand(vertices.includes(from) && vertices.includes(to) && id(label) && id(reverse),
        "Check the endpoints and labels of row "+(i+1)+".");
      return {from,to,label,reverse};
    });
    return {vertices:vertices.slice(),start,goal,edges};
  }

  // A loop needs two distinct ports at its station. All loops at the same
  // station share one extra column and one quiet bridge at the near end.
  function plan(g,ball) {
    demand([5,6,8].includes(ball), "Select a 5, 6 or 8 mm sphere.");
    const pitch = ball+4, a = (ball+1)/2;
    const columns = [], bridges = [];
    for (const v of g.vertices) {
      columns.push(v);
      if (g.edges.some(e => e.from === v && e.to === v)) {
        bridges.push(columns.length-1);
        columns.push(v);
      }
    }
    const at = i => rim+a+i*pitch;
    const W = at(columns.length-1)+a+rim, H = at(g.edges.length)+a+rim;
    const layers = range(5).map(() => [[0,0,2,3]]); // keyed lower-left corner
    const [back,rows,ports,lanes,face] = layers;
    const mark = (v,y) => {
      const x = at(columns.indexOf(v));
      face.push([x-slit,y,x+slit,y+2]);
    };
    mark(g.start,0);
    mark(g.goal,H-2);
    columns.forEach((v,i) => {
      const x = at(i);
      lanes.push([x-a,rim,x+a,H-rim]);
      face.push([x-slit,rim,x+slit,H-rim]);
    });
    for (const i of bridges) {
      const x = at(i), y = at(0);
      lanes.push([x-a,y-a,x+pitch+a,y+a]);
      face.push([x-a,y-slit,x+pitch+a,y+slit]);
    }
    g.edges.forEach(({from,to},i) => {
      const y = at(i+1), x = at(columns.indexOf(from)), u = at(columns.lastIndexOf(to));
      rows.push([rim,y-a,W-rim,y+a]);
      ports.push([x-a,y-a,x+a,y+a],[u-a,y-a,u+a,y+a]);
      back.push([rim,y-slit,W-rim,y+slit]);
      const left = x < u ? 0 : W-2;
      back.push([left,y-slit,left+2,y+slit]); // identifies the forward end
    });
    return {W,H,columns,layers,heights:[cap,2*a,spacer,2*a,cap]};
  }

  // Subdivide only at rectangle boundaries. Every sector is a flat extrusion.
  const axis = values => [...new Set(values.map(round))].sort((a,b) => a-b);
  function fabricate({W,H,layers,heights}) {
    const names = ["1 Row cover","2 Rows","3 Ports","4 Stations","5 Station cover"];
    let z = 0;
    return layers.map((cuts,k) => {
      const h = heights[k], sectors = [];
      const xs = axis([0,W,...cuts.flatMap(c => [c[0],c[2]])]);
      const ys = axis([0,H,...cuts.flatMap(c => [c[1],c[3]])]);
      for (let j=1;j<ys.length;j++) for (let i=1;i<xs.length;i++) {
        const x = xs[i-1], y = ys[j-1], u = xs[i], v = ys[j];
        if (!cuts.some(([l,b,r,t]) => 2*l < x+u && x+u < 2*r && 2*b < y+v && y+v < 2*t))
          sectors.push([[x,y],[u,y],[u,v],[x,v]]);
      }
      const p = G.part(names[k],G.extrude(sectors,h),[dark,colors[1],colors[0],colors[2],dark][k],
        [0,0,z+h/2]);
      z += h;
      return p;
    });
  }

  // Decode the actual flat sectors from the cap triangles, including after
  // Float32 plate placement. Dimensions below are rounded to 0.001 mm.
  function readPlate(part) {
    G.check(part);
    const {lo,size} = G.bounds(part.v), [W,H,h] = size.map(round);
    // assemble() uses the stored size and expects native vertices to start
    // at zero. For a packed plate only its declared bed offset may be removed.
    const origin = part.origin ?? [0,0,0];
    demand(lo.every((x,i) => Math.abs(x-origin[i])<0.001 &&
      Math.abs(size[i]-part.size?.[i])<0.001), "Mesh origin or size disagrees with the assembly.");
    const verts = part.v.map(v => v.map((u,i) => round(u-lo[i])));
    const xs = axis(verts.map(v => v[0])), ys = axis(verts.map(v => v[1]));
    const nx = xs.length-1, ny = ys.length-1, tiles = new Uint8Array(nx*ny);
    const ix = new Map(xs.map((x,i) => [x,i])), iy = new Map(ys.map((y,i) => [y,i]));
    for (const f of part.f) {
      const p = f.map(i => verts[i]);
      const {lo:[x,y,z],hi:[u,v,w]} = G.bounds(p);
      demand((z===0 || z===h) && (w===0 || w===h), "Unexpected layer height.");
      if (w!==z) {
        demand(x===u || y===v,"A wall is not vertical and axis aligned.");
        continue;
      }
      const i = ix.get(x), j = iy.get(y);
      demand(ix.get(u)===i+1 && iy.get(v)===j+1, "Unexpected cap tessellation.");
      tiles[i+nx*j] += z===0 ? 1 : 4;
    }
    demand(tiles.every(t => t===0 || t===10), "Unpaired cap triangles.");
    function open(x,y) {
      const i = xs.findIndex(u => u>x)-1, j = ys.findIndex(v => v>y)-1;
      return i>=0 && j>=0 && tiles[i+nx*j]===0;
    }
    function verify(cuts) {
      const expected = new Uint8Array(nx*ny);
      for (const [l,b,r,t] of cuts) {
        const i = ix.get(round(l)), j = iy.get(round(b)), a = ix.get(round(r)), d = iy.get(round(t));
        demand(i<a && j<d, "Missing cut boundary.");
        for (let k=j;k<d;k++) expected.fill(1,k*nx+i,k*nx+a);
      }
      demand(tiles.every((t,k) => (t===0) === !!expected[k]), "Unexpected opening or blocked passage.");
    }
    return {W,H,h,open,verify};
  }

  function recover(parts,legend) {
    demand(Array.isArray(parts) && parts.length===5,"Expected five plates in assembly order.");
    const plates = parts.map(readPlate), [back,,sheet,upper,face] = plates;
    const {W,H} = face, ball = upper.h-1, a = upper.h/2, pitch = ball+4;
    const n = Math.round((W-2*rim-2*a)/pitch)+1, m = Math.round((H-2*rim-2*a)/pitch);
    demand([5,6,8].includes(ball) && n>0 && n<=32 && m>=0 && m<=24, "Unknown channel dimensions.");
    const at = i => rim+a+i*pitch;
    const vertices = [], columns = [];
    for (let i=0;i<n;i++) {
      if (!i || !upper.open(at(i)-pitch/2,at(0))) vertices.push(legend?.vertices[vertices.length] ?? vertices.length);
      columns.push(vertices[vertices.length-1]);
    }
    const marker = y => {
      const ids = columns.filter((_,i) => face.open(at(i),y));
      demand(ids.length===1, "Expected a single station marker.");
      return ids[0];
    };
    const start = marker(1), goal = marker(H-1);
    const edges = range(m).map(i => {
      const y = at(i+1), ends = columns.filter((_,j) => sheet.open(at(j),y));
      demand(ends.length===2 && back.open(1,y)!==back.open(W-1,y), "Check row "+(i+1)+" ports and direction.");
      if (back.open(W-1,y)) ends.reverse();
      return [...ends,...(legend?.labels[i] ?? [])];
    });
    const g = normalize({vertices,start,goal,edges}), check = plan(g,ball);
    let z = 0;
    plates.forEach((p,i) => {
      demand(p.W===round(check.W) && p.H===round(check.H) && p.h===check.heights[i] &&
        same(parts[i].center.map(round),[0,0,round(z+p.h/2)]) && !parts[i].rotate && !parts[i].invert,
        "Misaligned layer "+(i+1)+".");
      p.verify(check.layers[i]); // also checks every off-grid void and wall
      z += p.h;
    });
    return g;
  }

  function routes(g) {
    const {vertices,edges} = g, adj = vertices.map(() => []), pos = v => vertices.indexOf(v);
    edges.forEach(({from,to},i) => {
      adj[pos(from)].push([pos(to),i+1]);
      adj[pos(to)].push([pos(from),-i-1]);
    });
    const paths = vertices.map((_,a) => {
      const queue = [a], p = [];
      p[a] = [];
      for (const u of queue) for (const [v,r] of adj[u]) {
        if (p[v]) continue;
        p[v] = [...p[u],r];
        queue.push(v);
      }
      return p;
    });
    return {adj,paths,pos};
  }

  // Open undirected postman problem. Extra traversals must pair the odd
  // vertices after toggling start and goal. Shortest paths for a minimum
  // pairing attain that bound. Hierholzer orders the resulting multiset.
  // Signed 1-based row numbers preserve direction, parallel edges and loops.
  function solve(g,all) {
    const {adj,paths,pos} = routes(g), s = pos(g.start), t = pos(g.goal);
    if (!all || !paths[s][t]) return paths[s][t] ?? null;
    if (adj.some((a,i) => a.length && !paths[s][i])) return null;
    let mask = (1<<s) ^ (1<<t);
    adj.forEach((a,i) => { if (a.length%2) mask ^= 1<<i; });
    const memo = new Map([[0,[]]]);
    function pair(m) {
      if (memo.has(m)) return memo.get(m);
      const i = 31-Math.clz32(m), rest = m ^ (1<<i);
      let best;
      for (let j=0;j<i;j++) if (rest & (1<<j)) {
        const path = paths[i][j].concat(pair(rest ^ (1<<j)));
        if (!best || path.length<best.length) best = path;
      }
      memo.set(m,best);
      return best;
    }
    const left = g.edges.map(() => 1), stack = [[s,0]], out = [];
    for (const r of pair(mask)) left[Math.abs(r)-1]++;
    while (stack.length) {
      const [u,via] = stack[stack.length-1], step = adj[u].find(([,r]) => left[Math.abs(r)-1]);
      if (step) {
        left[Math.abs(step[1])-1]--;
        stack.push(step);
      } else {
        stack.pop();
        if (via) out.push(via);
      }
    }
    return out.reverse();
  }

  function synthesize({stations,extra,links},level,seed) {
    const rng = random(seed), vertices = range(stations).map(i => "ABCDEFGHIJKL"[i]), edges = [];
    for (let i=1;i<stations;i++) edges.push([vertices[i],vertices[rng(i)]]);
    for (let i=0;i<extra;i++) {
      const a = rng(stations), b = (a+1+rng(stations-1))%stations;
      const style = links==="Mixed" ? ["Loops","Parallel","Cross"][rng(3)] : links;
      edges.push(style==="Loops" ? [vertices[a],vertices[a]] :
        style==="Parallel" ? edges[rng(edges.length)].slice() : [vertices[a],vertices[b]]);
    }
    for (let i=edges.length-1;i>0;i--) {
      const j = rng(i+1);
      [edges[i],edges[j]] = [edges[j],edges[i]];
    }
    const {paths} = routes(normalize({vertices,edges}));
    const pairs = vertices.flatMap((start,i) => vertices.flatMap((goal,j) =>
      i===j ? [] : [{start,goal,distance:paths[i][j].length}]));
    const {start,goal} = choose(pairs,level,seed,p => p.distance);
    return {vertices,start,goal,edges};
  }

  function construct(input,{ball=6,objective="Reach"}={}) {
    demand(objective==="Reach" || objective==="Every row","Select Reach or Every row.");
    const graph = normalize(input), board = plan(graph,ball), parts = fabricate(board);
    const legend = {vertices:graph.vertices.slice(),labels:graph.edges.map(e => [e.label,e.reverse])};
    const recovered = recover(parts,legend);
    demand(same(graph,recovered), "The decoded graph differs from the requested graph.");
    const all = objective==="Every row", path = solve(recovered,all), {start,goal,edges} = recovered;
    const {columns} = board, used = new Set(), steps = [];
    // Numeric and textual IDs can coincide in the same external table.
    const formatter = ids => new Set(ids.map(String)).size===new Set(ids).size ? String : x=>JSON.stringify(x);
    const station = formatter(graph.vertices), command = formatter(legend.labels.flat());
    let now = start;
    for (const r of path ?? []) {
      const i = Math.abs(r)-1, e = edges[i];
      const [a,b,action] = r>0 ? [e.from,e.to,e.label] : [e.to,e.from,e.reverse];
      demand(now===a,"Disconnected solution.");
      const right = r>0 ? columns.indexOf(a)<columns.lastIndexOf(b) : columns.lastIndexOf(a)<columns.indexOf(b);
      steps.push("Row "+(i+1)+" "+(right?"right":"left")+"   "+station(a)+" → "+station(b)+"   "+command(action));
      used.add(i);
      now = b;
    }
    if (path) demand(now===goal && (!all || used.size===edges.length),"Missing row or missed goal.");
    const diagram = v => [
      columns.map((_,i) => i===columns.indexOf(v) ? "●" : "│").join(" "),
      columns.map((x,i) => (i && x===columns[i-1] ? "─" : i ? " " : "")+station(x)).join("")
    ].join("\n");
    const count = edges.length;
    return {
      parts,path,legend,verified:true,graph:recovered,
      layout:{graph,legend,ball,objective,columns,rowCount:count},
      metric:[path ? path.length : "—","minimum crossings"],secondary:[count,"edge rows"],
      diagrams:[diagram(start),diagram(goal)],
      rules:"Guide the ball from "+station(start)+" to "+station(goal)+" in the fewest crossings. "+
        (all ? "Cross every row at least once. " : "")+
        "Vertical lanes are stations. Linked twins count as one station. "+
        "Drop through a port, travel along the lower row and rise at its other port to score one crossing. "+
        "Returning through the same port scores zero. Bring the ball fully onto the upper deck before stopping. "+
        "Number the lower rows from 1 at the near edge.",
      print:"Print all five sheets flat without supports. Supply one smooth "+ball+" mm ball. "+
        "Stack plates 1–4 with the cut corner at bottom left. Place the ball at the near end of column "+
        (1+columns.indexOf(start))+" from the left (station "+station(start)+")"+(count?", before the first row of ports. ":". ")+
        "Fit cover 5 with its near notch lined up with the ball. The far notch marks the goal. "+
        "Align and tape the outside edges securely. "+
        "Tilt gently and guide through the slots with a fine, blunt stylus. A 0.4 mm diameter leaves only 0.10 mm nominal clearance at the ends. "+
        "Check that you can see or feel the ball settle. Keep row numbers fixed when flipping. "+
        "For forward travel, enter the port closer to that row’s back notch. Both directions are legal. "+
        "Test free motion before play. Keep loose balls away from children.",
      solution:!path ? "This task is unreachable. Check disconnected stations and required rows." :
        steps.length ? "From the station side, keep the cut corner at bottom left.\n"+steps.join("\n") :
        "The starting position already meets the goal."
    };
  }

  engines.channel = {
    title:"Channel",subtitle:"Two-deck maze",
    fields:[
      ["stations","Stations",2,10],["extra","Extra rows",0,6],
      ["links","Added links",["Mixed","Loops","Parallel","Cross"]],
      ["objective","Challenge",["Reach","Every row"]],["ball","Ball size (mm)",[5,6,8].map(String)]
    ],
    defaults:(level,size) => ({
      stations:[4,5,7][level],extra:[0,2,3][level],links:"Mixed",
      objective:level ? "Every row" : "Reach",ball:["5","6","8"][size]
    }),
    build(params,level,seed) {
      return construct(synthesize(params,level,seed),{ball:Number(params.ball),objective:params.objective});
    },
    construct,recover
  };
})();
