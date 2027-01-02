// Trapdoor: four sliding plates, four visible mazes, one hole.
// generate(seed, level) -> layout JSON. analyze(layout) -> complete BFS facts.
// A state is [h0,h1,v0,v1], each 0..n-1. In maze h_i v_j the pin sits at
// column n-1-h_i, row v_j. A plate steps only where BOTH its mazes are open.
(() => {
  "use strict";
  const VERSION = 2;
  const KEYS = ["h0v0","h0v1","h1v0","h1v1"];
  const NAMES = ["h0","h1","v0","v1"];
  // lo..hi: shortest solution in slides. size: reachable states. matter: share of
  // the solution allowed to survive opening any one maze. cover: share of cells the
  // pins really visit. wander: slides from the deepest wrong turn back to the route.
  // undo: share of slides that only take back the same plate's previous slide.
  // stroke: stops per slide.
  // reach: longest lever, in cells, on any wall. away: cells from start to home.
  const LEVELS = [
    {name:"Easy",   lo:6,  hi:8,  size:[14,64], rounds:8, matter:.88, cover:.5,  wander:5,  undo:.2,  stroke:1.25,choice:2.3, share:.1,  away:3, reach:.5},
    {name:"Medium", lo:11, hi:14, size:[40,120], matter:.75, cover:.65, wander:8,  undo:.22, stroke:1.3, choice:2.4, share:.14, away:4, reach:.5},
    {name:"Hard",   lo:19, hi:22, size:[80,256], matter:.72, cover:.7,  wander:10, undo:.25, stroke:1.3, choice:2.5, share:.14, away:4, reach:.5},
    {name:"Expert", lo:28, hi:31, size:[120,256],matter:.65, cover:.75, wander:12, undo:.27, stroke:1.3, choice:2.5, share:.14, away:5, reach:1.5}
  ];
  const SIZE = 4;              // one kit size for every level; 5 is a roomier option
  const ITERATIONS = 3000, ROUNDS = 6;
  const TASTE = {long:3, lost:1, rest:1, undo:3, turn:1, fresh:2, one:1, choice:1, deep:.5};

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
    // Wall side: edge i, when closed, is a wall between corners p and q.
    const m = n+1, rim = new Uint8Array(m*m);
    for (let y=0; y<m; y++) for (let x=0; x<m; x++) rim[y*m+x] = +(x===0||y===0||x===n||y===n);
    edges.forEach(e => {
      const c = e.a%n, r = e.a/n|0;
      e.p = e.down ? (r+1)*m+c : r*m+c+1;
      e.q = e.down ? e.p+1 : e.p+m;
    });
    return boards[n] = {n, edges, touch, rim, step:[n*n*n,n*n,n,1], count:n**4};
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
  // With a goal it stops there, which is enough when only that distance matters.
  function search(B, mazes, start, clicks=false, goal=-1) {
    const L = lanes(B,mazes), {n,step,count} = B;
    const dist = new Int16Array(count).fill(-1), from = new Int32Array(count).fill(-1);
    const order = new Int32Array(count), p = [0,0,0,0];
    let size = 1;
    order[0] = start; dist[start] = 0;
    for (let q=0; q<size; q++) {
      const u = order[q];
      if (u===goal) break;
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
    const ps = path.map(u => decode(B,u)), moved = [], by = [];
    for (let i=1; i<ps.length; i++) {
      const k = ps[i].findIndex((x,a) => x!==ps[i-1][a]);
      moved.push(k); by.push(ps[i][k]-ps[i-1][k]);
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
    let corridor=0, run=0, duet=0, lo=0, reversals=0, undone=0;
    for (const c of options) { run = c<2 ? run+1 : 0; corridor = Math.max(corridor,run); }
    for (let i=0; i<moved.length; i++) {
      while (new Set(moved.slice(lo,i+1)).size>2) lo++;
      duet = Math.max(duet,i-lo+1);
    }
    for (let k=0; k<4; k++) {
      let last=0;
      moved.forEach((m,i) => { if (m===k) {
        if (last && Math.sign(last)!==Math.sign(by[i])) reversals++;
        if (last && last===-by[i]) undone++;
        last=by[i];
      } });
    }
    const share = [0,1,2,3].map(k => moved.filter(m => m===k).length);
    const trod = new Set(KEYS.map((_,k) => k+":"+pinCell(B.n,ps[0],k>>1,k&1)));
    let fresh = 0;
    for (let i=0; i<moved.length; i++) {
      const p = ps[i].slice(), before = trod.size;
      while (p[moved[i]]!==ps[i+1][moved[i]]) {
        p[moved[i]] += Math.sign(by[i]);
        for (let k=0; k<4; k++) trod.add(k+":"+pinCell(B.n,p,k>>1,k&1));
      }
      if (trod.size>before) fresh++;
    }
    return {moved, by, options, fresh, corridor, duet, reversals, undone, share,
      stops: by.reduce((s,x) => s+Math.abs(x),0),
      mean: options.reduce((a,b) => a+b,0)/options.length,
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
    if (!B.at) { B.at = new Int16Array(2*n*n).fill(-1); B.edges.forEach((e,i) => { B.at[e.a*2+e.down]=i; }); }
    for (let q=0; q<found.size; q++) {
      const p = decode(B,found.order[q]);
      for (let k=0; k<4; k++) if (p[k]<n-1 && lane(found.L,p,k)>>p[k]&1) for (let j=0; j<2; j++) {
        if (k<2) out[2*k+j][B.at[(p[2+j]*n+n-2-p[k])*2]] = 1;
        else out[2*j+k-2][B.at[(p[k]*n+n-1-p[j])*2+1]] = 1;
      }
    }
    return out;
  }
  function cells(B, maze) {
    const on = new Uint8Array(B.n*B.n);
    for (let i=0; i<maze.length; i++) if (maze[i]) on[B.edges[i].a] = on[B.edges[i].b] = 1;
    return on;
  }
  const sum = a => a.reduce((x,y) => x+y, 0);

  // How far, in cells, a pin's push can lever a wall about its weakest support.
  // A closed edge between two open cells is a thin wall. A solid cell is a block.
  // The rim holds. A wall with two supports is judged by the better one.
  // Returns one number for every wall a pin can touch.
  function levers(B, maze) {
    const {n,edges,rim} = B, m = n+1, on = cells(B,maze), thin = [], out = [];
    for (let i=0; i<edges.length; i++) if (!maze[i] && on[edges[i].a] && on[edges[i].b]) thin.push(i);
    const seen = new Uint8Array(m*m), stack = [];
    const block = [];
    for (let a=0; a<n*n; a++) if (!on[a]) { const v = a+(a/n|0); block.push([v,v+1,v+m,v+m+1]); }
    for (let i=0; i<edges.length; i++) {
      const e = edges[i];
      if (maze[i] || !(on[e.a] || on[e.b])) continue;
      // The push is square to the wall, so the arm is measured along the wall.
      const along = v => e.down ? v%m : v/m|0, mid = along(e.p)+.5;
      const solid = !(on[e.a] && on[e.b]);
      let arm = solid ? 0 : .5;
      for (; arm<n; arm = arm ? arm+1 : .5) {
        seen.fill(0); stack.length = 0;
        for (const v of [e.p,e.q]) { seen[v]=1; stack.push(v); }
        let held = false;
        while (stack.length && !held) {
          const v = stack.pop();
          if (rim[v]) { held = true; break; }
          for (const b of block) if (b.includes(v)) for (const w of b) if (!seen[w]) { seen[w]=1; stack.push(w); }
          if (arm) for (const t of thin) {
            const {p,q} = edges[t], w = p===v ? q : q===v ? p : -1;
            if (w<0 || seen[w] || Math.abs(along(v)-mid)>arm || Math.abs(along(w)-mid)>arm) continue;
            seen[w]=1; stack.push(w);
          }
        }
        if (held) break;
      }
      out.push(arm);
    }
    return out;
  }

  // Random corridors that reach every cell, with the home cell a dead end.
  // No loops: a loop in a through-slot would cut a loose island out of the plate.
  function tree(B, rand, home) {
    const order = B.edges.map((_,i) => i), root = [...Array(B.n*B.n).keys()];
    const find = x => root[x]===x ? x : (root[x]=find(root[x]));
    for (let i=order.length-1; i>0; i--) {
      const j = Math.floor(rand()*(i+1)); [order[i],order[j]] = [order[j],order[i]];
    }
    const out = new Uint8Array(order.length);
    for (const i of order) {
      const {a,b} = B.edges[i];
      if (a===home || b===home) continue;
      const x = find(a), y = find(b);
      if (x!==y) { root[x]=y; out[i]=1; }
    }
    const door = B.touch[home];
    out[door[Math.floor(rand()*door.length)][0]] = 1;
    return out;
  }
  // One small edit that keeps the corridors a single tree. Turn the home pocket,
  // fill in a dead end, or open a wall. Opening a wall beside solid plate adds a
  // cell; opening one between corridors makes a loop, so one of its links closes.
  function change(B, maze, rand, home, start, trim) {
    const out = maze.slice(), on = cells(B,maze), dice = rand();
    const any = list => list[Math.floor(rand()*list.length)];
    if (dice<.12) {
      const door = B.touch[home].filter(([,w]) => on[w]);
      for (const [i] of door) out[i] = 0;
      out[any(door)[0]] = 1;
      return out;
    }
    if (dice<.12+trim) {
      const tips = [];
      for (let a=0; a<on.length; a++) if (on[a] && a!==home && a!==start) {
        const doors = B.touch[a].filter(([i]) => out[i]);
        if (doors.length===1 && doors[0][1]!==home) tips.push(doors[0][0]);
      }
      if (tips.length) { out[any(tips)] = 0; return out; }
    }
    let e, a, b;
    do { e = Math.floor(rand()*out.length); ({a,b} = B.edges[e]); }
    while (out[e] || a===home || b===home || !(on[a]||on[b]));
    if (on[a] && on[b]) {
      const via = new Map([[a,null]]), q = [a];
      for (const u of q) for (const [i,w] of B.touch[u]) if (out[i] && !via.has(w)) { via.set(w,[i,u]); q.push(w); }
      const loop = [];
      for (let u=b; u!==a; u=via.get(u)[1]) loop.push(via.get(u)[0]);
      out[any(loop)] = 0;
    }
    out[e] = 1;
    return out;
  }

  const startOf = n => [0,n-1,n-1,0];       // pinwheel: every handle pulled fully out
  const over = (x,max) => Math.max(0,x-max);
  const pinCell = (n,s,i,j) => s[2+j]*n + n-1-s[i];

  // cost counts missed targets, 0 when all are met. taste then ranks the good ones.
  // Lower is better for both. Gives up early once the sum is past limit.
  function judge(B, spec, home, mazes, limit=Infinity) {
    const start = encode(B,startOf(B.n)), goal = encode(B,home);
    const found = search(B,mazes,start), len = found.dist[goal];
    if (len<0) return {cost:60-found.size/B.count, taste:0};
    let cost = (len<spec.lo ? spec.lo-len : over(len,spec.hi))*1.5
      + .05*over(spec.size[0],found.size) + .05*over(found.size,spec.size[1]), taste = 0;
    if (cost>limit) return {cost,taste};
    const kept = live(B,mazes,found);
    let long = 0, walls = 0;
    for (const m of kept) {
      cost += 20*over(spec.cover,sum(cells(B,m))/(B.n*B.n));
      for (const x of levers(B,m)) { cost += 3*over(x,spec.reach); walls++; if (x>1) long++; }
    }
    const lost = droppable(B,kept).length-found.size;
    taste += spec.w.long*long/walls;
    cost += lost && 1+spec.lost*Math.min(lost,20);
    for (let k=0; k<4; k++)
      cost += over(spec.away,far(B,kept[k],pinCell(B.n,startOf(B.n),k>>1,k&1),pinCell(B.n,home,k>>1,k&1)));
    if (cost+taste>limit) return {cost,taste};
    const path = route(found,goal), t = texture(B,found.L,path);
    cost += 1.5*over(t.corridor,2) + 1.5*over(t.duet,5) + 8*over(.6,t.choice)
      + 12*over(spec.share,Math.min(...t.share)/len) + 15*over(t.undone/len,spec.undo)
      + 15*over(spec.stroke,t.stops/len) + 5*over(spec.choice,t.mean);
    taste += spec.w.undo*t.undone/len + spec.w.turn*t.reversals/len + spec.w.fresh*(1-t.fresh/len)
      + spec.w.one*t.by.filter(x => x*x===1).length/len + spec.w.choice/t.mean;
    if (cost+taste>limit) return {cost,taste};
    const depth = offRoute(B,found,path).depth;
    cost += .5*over(depth,spec.wander);
    taste += spec.w.deep*depth/len;
    if (cost+taste>limit) return {cost,taste};
    const open = new Uint8Array(B.edges.length).fill(1);
    for (let i=0; i<4; i++) {
      const d = search(B,kept.map((m,j) => i===j?open:m),start,false,goal).dist[goal];
      cost += spec.must*over(d/len,spec.matter);
      taste += spec.w.rest*d/len/4;
      if (cost+taste>limit) return {cost,taste};
    }
    return {cost, taste, home:goal, kept};
  }

  // Both pin plates are the same part, so home v0+v1 = n-1. That also makes every
  // way the plates fit the same puzzle; see assemblies().
  function homes(n) {
    const a = (n-1)>>1, out = [];
    for (let x=1; x<n-1; x++) for (let y=1; y<n-1; y++) out.push([x,y,a,n-1-a]);
    return out;
  }

  function generate(seed, level=1, options={}) {
    if (!LEVELS[level]) throw Error("Level is 0..3");
    const spec = {n:SIZE, heat:.3, must:30, lost:.1, least:1, trim:.06, rounds:ROUNDS, iterations:ITERATIONS, ...LEVELS[level], ...options, w:{...TASTE,...options.w}};
    if (![4,5,6].includes(spec.n)) throw Error("Size is 4, 5 or 6");
    const B = board(spec.n), rand = random(Math.imul(seed|0,0x9E3779B1) ^ Math.imul(level+1,0x85EBCA6B));
    let best = null, tried = 0;
    const keep = x => { if (x.kept && (!best || x.cost<best.cost || x.cost===best.cost && x.taste<best.taste)) best = x; };
    for (let round=0; round<spec.rounds; round++) {
      const pick = homes(spec.n), home = pick[Math.floor(rand()*pick.length)];
      const pin = k => pinCell(spec.n,home,k>>1,k&1), gate = k => pinCell(spec.n,startOf(spec.n),k>>1,k&1);
      let mazes = KEYS.map((_,k) => tree(B,rand,pin(k))), now = judge(B,spec,home,mazes);
      keep(now);
      for (let i=0; i<spec.iterations; i++) {
        tried++;
        const k = Math.floor(rand()*4), next = mazes.slice();
        next[k] = change(B,next[k],rand,pin(k),gate(k),spec.trim);
        if (rand()<.25) next[k] = change(B,next[k],rand,pin(k),gate(k),spec.trim);
        const heat = spec.heat*(1-i/spec.iterations)+.005;
        const limit = now.cost+now.taste-heat*Math.log(rand()+1e-9), then = judge(B,spec,home,next,limit);
        if (then.cost+then.taste<=limit) { mazes=next; now=then; keep(now); }
      }
      if (best && best.cost===0 && round+1>=spec.least) break;
    }
    if (!best) throw Error("No layout found for this recipe");
    return layoutOf(B,best,{version:VERSION,seed,level,name:spec.name,misses:+best.cost.toFixed(3),tried});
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

  // States in which the plates can be dropped together: every pin in a slot.
  function droppable(B, mazes) {
    const on = mazes.map(m => cells(B,m)), out = [];
    for (let u=0; u<B.count; u++) {
      const p = decode(B,u);
      if (on.every((c,k) => c[pinCell(B.n,p,k>>1,k&1)])) out.push(u);
    }
    return out;
  }

  // Cells to cross inside one maze between two pin positions, other plates ignored.
  function far(B, maze, from, to) {
    const d = new Map([[from,0]]);
    for (const [u] of d) for (const [i,w] of B.touch[u]) if (maze[i] && !d.has(w)) d.set(w,d.get(u)+1);
    return d.get(to);
  }

  function analyze(layout) {
    const {B,mazes,start,home} = parse(layout), n = B.n;
    const found = search(B,mazes,start), click = search(B,mazes,start,true);
    if (found.dist[home]<0) throw Error("Home is unreachable");
    const path = route(found,home), t = texture(B,found.L,path), off = offRoute(B,found,path);
    const states = path.map(u => decode(B,u));
    const open = new Uint8Array(B.edges.length).fill(1);
    const without = mazes.map((_,i) => search(B,mazes.map((m,j) => i===j?open:m),start).dist[home]);
    const arms = mazes.map(m => levers(B,m));
    const exits = mazes.map((m,k) => B.touch[pinCell(n,layout.home,k>>1,k&1)].filter(([i]) => m[i]).length);
    return {
      solution: {
        slides: path.length-1, clicks: click.dist[home],
        moves: t.moved.map((k,i) => [NAMES[k],t.by[i]]),
        states
      },
      stats: {
        reachable: found.size, farthest: found.dist[found.order[found.size-1]],
        slides_without_maze: Object.fromEntries(KEYS.map((k,i) => [k,without[i]])),
        choices: t.options, mean_choices: +t.mean.toFixed(2),
        decision_share: +t.choice.toFixed(2), longest_forced_run: t.corridor,
        longest_two_plate_run: t.duet, reversals: t.reversals, undone: t.undone, fresh: t.fresh,
        slides_per_plate: t.share, off_route_states: off.states, dead_end_depth: off.depth,
        cells_used: mazes.map(m => sum(cells(B,m))),
        longest_wall_lever: arms.map(a => Math.max(0,...a)),
        home_exits: exits,
        corridor_to_home: mazes.map((m,k) => far(B,m,pinCell(n,layout.start,k>>1,k&1),pinCell(n,layout.home,k>>1,k&1))),
        stranded: droppable(B,mazes).filter(u => found.dist[u]<0).length
      }
    };
  }

  // Each plate fits its own bay, or turned half round in the facing bay. Seen in
  // the bays' own frame, these are all the ways four loose plates go together.
  function assemblies(layout) {
    const N = layout.n-1, spin = edges => edges.map(e => e.map(([c,r]) => [N-c,N-r]));
    const out = [];
    for (const swapH of [false,true]) for (const swapV of [false,true]) {
      const mazes = {}, home = layout.home.slice();
      for (const i of [0,1]) for (const j of [0,1]) mazes[`h${i}v${j}`] = {
        edges: swapH ? spin(layout.mazes[`h${1-i}v${1-j}`].edges) : layout.mazes[`h${i}v${j}`].edges};
      if (swapH) { home[0] = N-layout.home[1]; home[1] = N-layout.home[0]; }
      if (swapV) { home[2] = N-layout.home[3]; home[3] = N-layout.home[2]; }
      out.push({swapH, swapV, layout:{n:layout.n, pitch_units:true, start:layout.start, home, mazes}});
    }
    return out;
  }

  const api = {VERSION, LEVELS, KEYS, NAMES, generate, analyze, assemblies, startOf};
  if (typeof module!=="undefined" && module.exports) module.exports = api;
  if (typeof window!=="undefined") window.Trapdoor = api;
  if (typeof require!=="undefined" && require.main===module) {
    const [seed=1,level=1] = process.argv.slice(2).map(Number);
    console.log(JSON.stringify(generate(seed,level)));
  }
})();
