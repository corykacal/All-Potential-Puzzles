// Trapdoor: four sliding plates, four visible mazes, one hole.
// generate(seed, level) -> layout JSON. analyze(layout) -> complete BFS facts.
// A state is [h0,h1,v0,v1], each 0..n-1. In maze h_i v_j the pin sits at
// column n-1-h_i, row v_j. A plate steps only where BOTH its mazes are open.
(() => {
  "use strict";
  const KEYS = ["h0v0","h0v1","h1v0","h1v1"];
  const NAMES = ["h0","h1","v0","v1"];
  // lo..hi: shortest solution in slides. size: reachable states. matter: share of
  // the solution allowed to survive opening any one maze. cover: cells the pins
  // really visit. wander: slides from the deepest wrong turn back to the route.
  const LEVELS = [
    {name:"Easy",   lo:5,  hi:7,  size:[14,50],   matter:.8,  cover:.5,  wander:5},
    {name:"Medium", lo:11, hi:14, size:[40,120],  matter:.73, cover:.65,  wander:8},
    {name:"Hard",   lo:20, hi:24, size:[80,300],  matter:.65, cover:.75, wander:11},
    {name:"Expert", lo:34, hi:40, size:[120,480], matter:.6,  cover:.75, wander:15}
  ];
  const SIZE = 4;              // one kit size for every level; 5 is a roomier option
  const ITERATIONS = 3000;

  function random(seed) {
    let s = seed >>> 0;
    return () => {
      s = s + 0x6D2B79F5 | 0;
      let t = Math.imul(s ^ s >>> 15, 1 | s);
      t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
      return ((t ^ t >>> 14) >>> 0) / 4294967296;
    };
  }

  // Board tables for one size. Edge i joins cells a<b; down=1 when vertical.
  const boards = {};
  function board(n) {
    if (boards[n]) return boards[n];
    const edges = [], touch = Array.from({length:n*n}, () => []);
    for (let r=0; r<n; r++) for (let c=0; c<n; c++) {
      const a = r*n+c;
      if (c<n-1) edges.push({a, b:a+1, down:0});
      if (r<n-1) edges.push({a, b:a+n, down:1});
    }
    edges.forEach((e,i) => { touch[e.a].push([i,e.b]); touch[e.b].push([i,e.a]); });
    return boards[n] = {n, edges, touch, step:[n*n*n,n*n,n,1], count:n**4};
  }
  const encode = (B,p) => p.reduce((s,x,i) => s+x*B.step[i], 0);
  const decode = (B,u) => B.step.map(x => (u/x|0)%B.n);

  // Lanes: bit k open means the plate may step between positions k and k+1.
  function lanes(B, mazes) {
    const n = B.n;
    return mazes.map(maze => {
      const h = new Uint8Array(n), v = new Uint8Array(n);
      for (let i=0; i<maze.length; i++) if (maze[i]) {
        const {a,down} = B.edges[i], r = a/n|0, c = a%n;
        if (down) v[n-1-c] |= 1<<r; else h[r] |= 1<<(n-2-c);
      }
      return {h,v};
    });
  }
  const lane = (L,p,k) => k<2 ? L[2*k].h[p[2]] & L[2*k+1].h[p[3]]
                              : L[k-2].v[p[0]] & L[k].v[p[1]];

  // Complete breadth-first search. clicks=true charges one per stop.
  function search(B, mazes, start, clicks=false) {
    const L = lanes(B,mazes), {n,step,count} = B;
    const dist = new Int16Array(count).fill(-1), from = new Int32Array(count).fill(-1);
    const order = new Int32Array(count), p = [0,0,0,0];
    let size = 1;
    order[0] = start; dist[start] = 0;
    for (let q=0; q<size; q++) {
      const u = order[q];
      for (let k=0; k<4; k++) p[k] = (u/step[k]|0)%n;
      for (let k=0; k<4; k++) {
        const m = lane(L,p,k);
        for (let x=p[k], w=u; x<n-1 && m>>x&1;) {
          x++; w += step[k];
          if (dist[w]<0) { dist[w]=dist[u]+1; from[w]=u; order[size++]=w; }
          if (clicks) break;
        }
        for (let x=p[k], w=u; x>0 && m>>(x-1)&1;) {
          x--; w -= step[k];
          if (dist[w]<0) { dist[w]=dist[u]+1; from[w]=u; order[size++]=w; }
          if (clicks) break;
        }
      }
    }
    return {dist, from, order, size, L};
  }
  function route(found, home) {
    const out = [];
    for (let u=home; u>=0; u=found.from[u]) out.push(u);
    return out.reverse();
  }

  // What a player meets on the way. Repeating the plate just moved is the same slide.
  function texture(B, L, path) {
    const ps = path.map(u => decode(B,u)), moved = [], sign = [];
    for (let i=1; i<ps.length; i++) {
      const k = ps[i].findIndex((x,a) => x!==ps[i-1][a]);
      moved.push(k); sign.push(Math.sign(ps[i][k]-ps[i-1][k]));
    }
    const options = ps.slice(0,-1).map((p,i) => {
      let c = 0;
      for (let k=0; k<4; k++) if (!i || k!==moved[i-1]) {
        const m = lane(L,p,k);
        for (let x=p[k]; x<B.n-1 && m>>x&1; x++) c++;
        for (let x=p[k]; x>0 && m>>(x-1)&1; x--) c++;
      }
      return c;
    });
    let corridor=0, run=0, duet=0, lo=0, reversals=0;
    for (const c of options) { run = c<2 ? run+1 : 0; corridor = Math.max(corridor,run); }
    for (let i=0; i<moved.length; i++) {
      while (new Set(moved.slice(lo,i+1)).size>2) lo++;
      duet = Math.max(duet,i-lo+1);
    }
    for (let k=0; k<4; k++) {
      let last=0;
      moved.forEach((m,i) => { if (m===k) { if (last && last!==sign[i]) reversals++; last=sign[i]; } });
    }
    const share = [0,1,2,3].map(k => moved.filter(m => m===k).length);
    return {moved, options, corridor, duet, reversals, share,
      choice: options.filter(c => c>1).length/options.length};
  }

  // Distance, in slides, from each reachable state to the nearest solution state.
  function offRoute(B, found, path) {
    const d = new Int16Array(B.count).fill(-1), q = path.slice();
    for (const u of q) d[u]=0;
    for (const u of q) {
      const p = decode(B,u);
      for (let k=0; k<4; k++) {
        const m = lane(found.L,p,k);
        for (let x=p[k],w=u; x<B.n-1 && m>>x&1;) { x++; w+=B.step[k]; if (d[w]<0) {d[w]=d[u]+1;q.push(w);} }
        for (let x=p[k],w=u; x>0 && m>>(x-1)&1;) { x--; w-=B.step[k]; if (d[w]<0) {d[w]=d[u]+1;q.push(w);} }
      }
    }
    return {states:q.length-path.length, depth:d[q.at(-1)]};
  }

  // Slots pins can really travel. Everything else is left solid.
  function live(B, mazes, found) {
    const out = mazes.map(m => new Uint8Array(m.length)), n = B.n;
    const at = new Map(B.edges.map((e,i) => [e.a*2+e.down,i]));
    for (let q=0; q<found.size; q++) {
      const p = decode(B,found.order[q]);
      for (let k=0; k<4; k++) if (p[k]<n-1 && lane(found.L,p,k)>>p[k]&1) for (let j=0; j<2; j++) {
        if (k<2) out[2*k+j][at.get((p[2+j]*n+n-2-p[k])*2)] = 1;
        else out[2*j+k-2][at.get((p[k]*n+n-1-p[j])*2+1)] = 1;
      }
    }
    return out;
  }
  function cells(B, maze) {
    const s = new Set();
    maze.forEach((x,i) => { if (x) { s.add(B.edges[i].a); s.add(B.edges[i].b); } });
    return s.size;
  }

  function tree(B, rand) {
    const order = B.edges.map((_,i) => i), root = [...Array(B.n*B.n).keys()];
    const find = x => root[x]===x ? x : (root[x]=find(root[x]));
    for (let i=order.length-1; i>0; i--) {
      const j = Math.floor(rand()*(i+1)); [order[i],order[j]] = [order[j],order[i]];
    }
    const out = new Uint8Array(order.length);
    for (const i of order) {
      const a = find(B.edges[i].a), b = find(B.edges[i].b);
      if (a!==b) { root[a]=b; out[i]=1; }
    }
    return out;
  }
  // Open one wall, then close one link of the loop it made. Still a tree:
  // a loop in a through-slot would cut a loose island out of the plate.
  function change(B, maze, rand) {
    const out = maze.slice();
    let e;
    do e = Math.floor(rand()*out.length); while (out[e]);
    const {a,b} = B.edges[e], via = new Map([[a,null]]), q = [a];
    for (const u of q) for (const [i,w] of B.touch[u]) if (out[i] && !via.has(w)) { via.set(w,[i,u]); q.push(w); }
    const loop = [];
    for (let u=b; u!==a; u=via.get(u)[1]) loop.push(via.get(u)[0]);
    out[loop[Math.floor(rand()*loop.length)]] = 0;
    out[e] = 1;
    return out;
  }

  const startOf = n => [0,n-1,n-1,0];       // pinwheel: every handle pulled fully out
  const over = (x,max) => Math.max(0,x-max);

  // Gives up early once the cost passes limit.
  // Lower is better; 0 means every target is met.
  function judge(B, spec, mazes, limit=Infinity) {
    const start = encode(B,startOf(B.n)), found = search(B,mazes,start);
    const mid = (spec.lo+spec.hi)/2;
    let far=0; const homes=[];
    for (let q=0; q<found.size; q++) {
      const u = found.order[q], d = found.dist[u];
      if (!decode(B,u).every(x => x>0 && x<B.n-1)) continue;
      far = Math.max(far,d);
      if (d>=spec.lo && d<=spec.hi) homes.push(u);
    }
    if (!homes.length) return {cost:100+Math.abs(far-mid)+(found.size<spec.size[0]?5:0)};
    let base = .05*over(spec.size[0],found.size) + .05*over(found.size,spec.size[1]);
    if (base>limit) return {cost:base};
    const kept = live(B,mazes,found);
    const cover = kept.map(m => cells(B,m)/(B.n*B.n));
    for (const c of cover) base += 20*over(spec.cover,c);
    if (base>limit) return {cost:base};
    const open = new Uint8Array(B.edges.length).fill(1);
    const without = kept.map((_,i) => search(B,kept.map((m,j) => i===j?open:m),start).dist);
    let best = null;
    // A few homes, the ones whose four mazes matter most.
    const ranked = homes.map(u => {
      const rest = without.map(d => d[u]/found.dist[u]);
      return {u, rest, cost:rest.reduce((s,r) => s+10*over(r,spec.matter),0)};
    }).sort((a,b) => a.cost-b.cost || a.u-b.u).slice(0,3);
    for (const h of ranked) {
      const path = route(found,h.u), t = texture(B,found.L,path), len = path.length-1;
      const clicks = path.reduce((c,u,i) => i ? c+decode(B,u).reduce((x,y,k) => x+Math.abs(y-decode(B,path[i-1])[k]),0) : 0, 0);
      const cost = base + h.cost + 1.5*over(t.corridor,2) + 1.5*over(t.duet,5)
        + 8*over(.6,t.choice) + 12*over(.14,Math.min(...t.share)/len)
        + .5*over(offRoute(B,found,path).depth,spec.wander)
        + 10*over(t.reversals/len,spec.turns||.5) + 10*over(1.25,clicks/len);
      if (!best || cost<best.cost) best = {cost, home:h.u, kept};
    }
    return best;
  }

  function generate(seed, level=1, options={}) {
    if (!LEVELS[level]) throw Error("Level is 0..3");
    const spec = {n:SIZE, ...LEVELS[level], ...options};
    if (![4,5,6].includes(spec.n)) throw Error("Size is 4, 5 or 6");
    const B = board(spec.n);
    const rand = random(Math.imul(seed|0,0x9E3779B1) ^ Math.imul(level+1,0x85EBCA6B));
    let best = null;
    for (let round=0; round<4; round++) {
      let mazes = KEYS.map(() => tree(B,rand)), now = judge(B,spec,mazes);
      for (let i=0; i<ITERATIONS && now.cost>0; i++) {
        const k = Math.floor(rand()*4), next = mazes.slice();
        next[k] = change(B,next[k],rand);
        if (rand()<.25) next[k] = change(B,next[k],rand);
        const heat = 1.2*(1-i/ITERATIONS)+.02;
        const limit = now.cost-heat*Math.log(rand()+1e-9), then = judge(B,spec,next,limit);
        if (then.cost<=limit) { mazes=next; now=then; }
        if (now.kept && (!best || now.cost<best.cost)) best = now;
      }
      if (now.kept && (!best || now.cost<best.cost)) best = now;
      if (best && best.cost===0) break;
    }
    if (!best) throw Error("No layout found for this recipe");
    return layoutOf(B,best,{seed,level,name:spec.name,misses:+best.cost.toFixed(3)});
  }
  function layoutOf(B, best, recipe) {
    const n = B.n, xy = a => [a%n,a/n|0], mazes = {};
    KEYS.forEach((key,i) => {
      mazes[key] = {edges:B.edges.filter((_,e) => best.kept[i][e]).map(e => [xy(e.a),xy(e.b)])};
    });
    const layout = {n, pitch_units:true, start:startOf(n), home:decode(B,best.home), mazes, recipe};
    const a = analyze(layout);
    layout.solution = a.solution;
    layout.stats = a.stats;
    return layout;
  }

  function parse(layout) {
    const B = board(layout.n), at = new Map(B.edges.map((e,i) => [e.a+","+e.b,i]));
    const mazes = KEYS.map(key => {
      const out = new Uint8Array(B.edges.length);
      for (const [[c,r],[c2,r2]] of layout.mazes[key].edges) {
        const a = r*B.n+c, b = r2*B.n+c2, i = at.get(Math.min(a,b)+","+Math.max(a,b));
        if (i===undefined) throw Error("Bad slot in "+key);
        out[i] = 1;
      }
      return out;
    });
    return {B, mazes, start:encode(B,layout.start), home:encode(B,layout.home)};
  }

  function analyze(layout) {
    const {B,mazes,start,home} = parse(layout);
    const found = search(B,mazes,start), click = search(B,mazes,start,true);
    if (found.dist[home]<0) throw Error("Home is unreachable");
    const path = route(found,home), t = texture(B,found.L,path), off = offRoute(B,found,path);
    const states = path.map(u => decode(B,u));
    const open = new Uint8Array(B.edges.length).fill(1);
    const without = mazes.map((_,i) => search(B,mazes.map((m,j) => i===j?open:m),start).dist[home]);
    return {
      solution: {
        slides: path.length-1, clicks: click.dist[home],
        moves: t.moved.map((k,i) => [NAMES[k],states[i+1][k]-states[i][k]]),
        states
      },
      stats: {
        reachable: found.size, farthest: found.dist[found.order[found.size-1]],
        slides_without_maze: Object.fromEntries(KEYS.map((k,i) => [k,without[i]])),
        choices: t.options, mean_choices: +(t.options.reduce((a,b)=>a+b,0)/t.options.length).toFixed(2),
        decision_share: +t.choice.toFixed(2), longest_forced_run: t.corridor,
        longest_two_plate_run: t.duet, reversals: t.reversals, slides_per_plate: t.share,
        off_route_states: off.states, dead_end_depth: off.depth,
        cells_used: mazes.map(m => cells(B,m))
      }
    };
  }

  const api = {LEVELS, KEYS, NAMES, generate, analyze, startOf};
  if (typeof module!=="undefined" && module.exports) module.exports = api;
  if (typeof window!=="undefined") window.Trapdoor = api;
  if (typeof require!=="undefined" && require.main===module) {
    const [seed=1,level=1] = process.argv.slice(2).map(Number);
    console.log(JSON.stringify(generate(seed,level)));
  }
})();
