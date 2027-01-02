// Pockets. Roll an empty cube over six loose pegs until every pocket is full.
// Pure logic: rules, exact solver, measures and a seeded board generator.
// No meshes and no DOM. Loads as a plain browser script or with require().
//
// Board. `cells` holds side*side characters, the north row first: "." bare,
// "#" post, "0" to "5" a peg. x grows east and y grows north, so the peg at x,y
// is cells[(side-1-y)*side+x]. The star peg "0" marks the start.
//
// State (plain data, never changed in place):
//   {side, cells, x, y, pose, filled}
//   cells   the board as it is now: a peg that was taken has become "."
//   pose    0 to 23, which way the cube is turned. faces(state) explains it
//   filled  bit i is set once pocket i holds its peg, 63 means solved
//
// PocketsGame
//   levels, defaults(level) -> {side,posts,par}, fields
//   limits({side,posts}) -> {par:{values}}, the lengths generate() delivers
//   longest[posts] -> longest shortest solution of any 4 x 4 board (exact)
//   generate({side,posts,par},level,seed) -> layout
//     {side,cells,start:{x,y},par,ways,twist,path,pickups,pars}
//     par      fewest rolls over all four twists, pars lists all four
//     ways     number of different shortest solutions, over the twists that reach par
//     path     one of them, a string of E N W S, played from `twist`
//     pickups  [{step,shape}], step = rolls made so far, the star comes at step 0
//   nextSeed(params,current,fresh,level) -> a seed with another layout
//   start(layout,twist=layout.twist) -> state
//   step(state,dir) -> new state, or null. why(state,dir) gives the reason:
//     "edge", "post", "wrong shape", or null when the roll is legal
//   faces(state) -> {down,up,north,south,east,west}, each {shape,filled}
//   solved(state) -> true when the cube is whole
//   solve(layout,state?) -> shortest string of rolls to the win ("" when solved)
//   complete(side,cells) -> layout of any board, null if some twist cannot win
//   measure(layout) -> how the board plays, worst case over twists, ties and routes:
//     choices  rolls on a shortest route with two or more ways on
//     stretch  most rolls in a row with only one way on
//     leg      most rolls from one pickup to the next on a shortest route
//     orders   pickup orders that work, of 120
//     greedy   fewest rolls when always taking a nearest peg that fits, lucky ties
//     typical  the same with random ties and a random twist, on average
//     first    fewest rolls to a first pickup
//     touch    pairs of pegs on squares that share an edge
//     luck     chance that random rolling fills the cube within 3*par rolls
//     half     random rolls after which half of the players are done
(() => {
  "use strict";
  const shapes=["star","disc","square","plus","clover","spark"];
  const sides=["down","up","north","south","east","west"];
  const dirs="ENWS", dx=[1,0,-1,0], dy=[0,1,0,-1];

  // ---- the cube -------------------------------------------------------------
  // A pose lists the shape on each side, in the order of `sides`. Rolling east
  // takes up to east, east to down, down to west and west to up.
  const turn=[[4,5,2,3,1,0],[2,3,1,0,4,5],[5,4,2,3,0,1],[3,2,0,1,4,5]];
  const spin=[0,1,4,5,3,2]; // a quarter turn counterclockwise seen from above
  const poses=[[0,1,2,3,4,5]], number=new Map([["012345",0]]), tip=[], odd=[0];
  for (let i=0;i<poses.length;i++) tip.push(turn.map(t=>{
    const q=t.map(s=>poses[i][s]), key=q.join("");
    if (!number.has(key)) {number.set(key,poses.length); odd.push(1-odd[i]); poses.push(q);}
    return number.get(key);
  }));
  const twists=[0];
  while (twists.length<4) twists.push(number.get(spin.map(s=>poses[twists.at(-1)][s]).join("")));
  const TIP=Int8Array.from(tip.flat()), DOWN=Int8Array.from(poses.map(p=>p[0]));

  // ---- boards ---------------------------------------------------------------
  const BARE=-1, POST=6;
  const grids=new Map();
  function grid(side) { // neighbour of cell c in direction d, or -1
    if (!grids.has(side)) {
      const to=new Int8Array(side*side*4).fill(-1);
      for (let y=0;y<side;y++) for (let x=0;x<side;x++) for (let d=0;d<4;d++) {
        const u=x+dx[d], v=y+dy[d];
        if (u>=0 && v>=0 && u<side && v<side) to[(y*side+x)*4+d]=v*side+u;
      }
      grids.set(side,to);
    }
    return grids.get(side);
  }
  function parse({side,cells}) {
    if (![4,5].includes(side) || typeof cells!=="string" || cells.length!==side*side)
      throw Error("A board has 4 x 4 or 5 x 5 cells.");
    const at=new Int8Array(side*side);
    for (let i=0;i<at.length;i++) {
      const c=cells[i], k=".#012345".indexOf(c);
      if (k<0) throw Error("Unknown cell "+c+".");
      at[(side-1-Math.floor(i/side))*side+i%side]=k===0?BARE:k===1?POST:k-2;
    }
    return at;
  }
  const print=(side,at)=>Array.from(at,(_,i)=>{
    const k=at[(side-1-Math.floor(i/side))*side+i%side];
    return k===BARE?".":k===POST?"#":String(k);
  }).join("");
  function check(layout) {
    const at=parse(layout);
    for (let k=0;k<6;k++) if (at.filter(v=>v===k).length!==1) throw Error("A board needs each of the six pegs once.");
    return at;
  }

  // ---- exact search ---------------------------------------------------------
  // A search node is (mask*n+cell)*24+pose, where mask says which of the pegs
  // 1 to 5 are taken. At most 32*16*24 nodes, half of them by roll parity.
  const buffers=new Map();
  function buffer(side) {
    if (!buffers.has(side)) {
      const n=32*side*side*24;
      buffers.set(side,{dist:new Int16Array(n),from:new Int32Array(n),ways:new Float64Array(n),queue:new Int32Array(n)});
    }
    return buffers.get(side);
  }
  // Breadth first from the given nodes. Stops at the first full cube unless
  // `all` is set. Returns {par,end,ways,count}, par -1 when nothing wins.
  function search(side,at,sources,all=false) {
    const n=side*side, to=grid(side), b=buffer(side), {dist,from,ways,queue}=b;
    dist.fill(-1);
    let count=0, par=-1, end=-1, total=0;
    for (const s of sources) if (dist[s]<0) {dist[s]=0; from[s]=-1; ways[s]=1; queue[count++]=s;}
    for (let i=0;i<count;i++) {
      const s=queue[i], spot=Math.floor(s/24), pose=s-spot*24, mask=Math.floor(spot/n), c=spot-mask*n, far=dist[s];
      if (mask===31) {
        if (par<0) {par=far; end=s;}
        if (far===par) total+=ways[s];
        if (!all && far>par) break;
      }
      if (!all && par>=0) continue;
      for (let d=0;d<4;d++) {
        const k=to[c*4+d];
        if (k<0) continue;
        const id=at[k];
        if (id===POST) continue;
        const q=TIP[pose*4+d];
        let m=mask;
        if (id>0 && !(mask>>(id-1)&1)) {
          if (DOWN[q]!==id) continue;
          m|=1<<(id-1);
        }
        const t=(m*n+k)*24+q;
        if (dist[t]<0) {dist[t]=far+1; from[t]=s; ways[t]=0; queue[count++]=t;}
        if (dist[t]===far+1) ways[t]+=ways[s];
      }
    }
    return {par,end,ways:total,count};
  }
  function trace(side,end) { // the rolls that lead to a node
    const {from}=buffer(side), n=side*side, word=[];
    for (let s=end;from[s]>=0;s=from[s]) {
      const p=from[s], a=Math.floor(p/24)%n, b=Math.floor(s/24)%n;
      word.push(dirs[[1,side,-1,-side].indexOf(b-a)]);
    }
    return word.reverse().join("");
  }
  const home=at=>at.indexOf(0);

  // ---- play -----------------------------------------------------------------
  function start(layout,twist=layout.twist??0) {
    const at=check(layout), c=home(at);
    if (![0,1,2,3].includes(twist)) throw Error("Choose twist 0 to 3.");
    at[c]=BARE;
    return {side:layout.side,cells:print(layout.side,at),x:c%layout.side,y:Math.floor(c/layout.side),pose:twists[twist],filled:1};
  }
  function look({side,cells,x,y,pose,filled},dir) {
    const d=dirs.indexOf(dir);
    if (d<0 || dir.length!==1) throw Error("Choose E, N, W or S.");
    const u=x+dx[d], v=y+dy[d];
    if (u<0 || v<0 || u>=side || v>=side) return {reason:"edge"};
    const i=(side-1-v)*side+u, c=cells[i], q=TIP[pose*4+d];
    if (c==="#") return {reason:"post"};
    if (c===".") return {state:{side,cells,x:u,y:v,pose:q,filled}};
    if (Number(c)!==DOWN[q]) return {reason:"wrong shape"};
    return {state:{side,cells:cells.slice(0,i)+"."+cells.slice(i+1),x:u,y:v,pose:q,filled:filled|1<<DOWN[q]}};
  }
  const step=(state,dir)=>look(state,dir).state??null;
  const why=(state,dir)=>look(state,dir).reason??null;
  const solved=state=>state.filled===63;
  const faces=({pose,filled})=>Object.fromEntries(sides.map((s,i)=>
    [s,{shape:poses[pose][i],filled:!!(filled>>poses[pose][i]&1)}]));

  const node=(side,{x,y,pose,filled})=>((filled>>1)*side*side+y*side+x)*24+pose;
  function solve(layout,state) {
    const {side}=layout, at=check(layout), c=home(at);
    const sources=state?[node(side,state)]:twists.map(p=>c*24+p);
    const {par,end}=search(side,at,sources);
    if (par<0) throw Error("The pegs on this board cannot all be reached.");
    return trace(side,end);
  }

  // The published facts of a board, from the board alone.
  function complete(side,cells) {
    const at=check({side,cells}), c=home(at);
    const pars=twists.map(p=>search(side,at,[c*24+p]).par);
    if (pars.includes(-1)) return null;
    const par=Math.min(...pars), twist=pars.indexOf(par);
    const {ways}=search(side,at,twists.map(p=>c*24+p));
    const path=trace(side,search(side,at,[c*24+twists[twist]]).end);
    const layout={side,cells,start:{x:c%side,y:Math.floor(c/side)},par,ways,twist,path,pickups:[{step:0,shape:0}],pars};
    let s=start(layout,twist);
    [...path].forEach((d,i)=>{
      const t=step(s,d);
      if (t.filled!==s.filled) layout.pickups.push({step:i+1,shape:DOWN[t.pose]});
      s=t;
    });
    return layout;
  }

  // ---- what makes a board good to play ----------------------------------------
  // Every measure looks at all four twists and at every shortest route, and keeps
  // the worst case. So none of them depends on a tie or on how the board is held.
  const bits=new Map();
  function scratch(side) {
    if (!bits.has(side)) {
      const n=side*side*24;
      bits.set(side,{seen:new Int32Array(n),far:new Int16Array(n),queue:new Int32Array(n),stamp:0,
        mark:new Int8Array(32*n),choices:new Int16Array(32*n),run:new Int16Array(32*n),wait:new Int16Array(32*n),
        word:new Int32Array(n+24)});
    }
    return bits.get(side);
  }
  // Pegs (the star too) on squares that share an edge.
  function touching(side,at) {
    let pairs=0;
    for (let c=0;c<at.length;c++) if (at[c]>=0 && at[c]<POST) {
      const e=c%side<side-1?at[c+1]:BARE, n=c+side<at.length?at[c+side]:BARE;
      pairs+=(e>=0 && e<POST)+(n>=0 && n<POST);
    }
    return pairs;
  }
  // The nearest pegs that fit, from one node, without taking anything before.
  function nearest(side,at,s) {
    const n=side*side, to=grid(side), b=scratch(side), {seen,far,queue}=b;
    const mask=Math.floor(s/24/n), stamp=++b.stamp, hits=new Set();
    let count=1, rolls=Infinity;
    queue[0]=s-mask*n*24; seen[queue[0]]=stamp; far[queue[0]]=0;
    for (let i=0;i<count && far[queue[i]]<rolls;i++) {
      const v=queue[i], c=Math.floor(v/24), pose=v-c*24;
      for (let d=0;d<4;d++) {
        const k=to[c*4+d], id=k<0?POST:at[k];
        if (id===POST) continue;
        const q=TIP[pose*4+d];
        if (id>0 && !(mask>>(id-1)&1)) {
          if (DOWN[q]===id) {rolls=far[v]+1; hits.add(((mask|1<<(id-1))*n+k)*24+q);}
        } else if (seen[k*24+q]!==stamp) {
          seen[k*24+q]=stamp; far[k*24+q]=far[v]+1; queue[count++]=k*24+q;
        }
      }
    }
    return {rolls,hits:[...hits]};
  }
  // A player who always takes a nearest peg that fits: lucky with every tie,
  // and on average over the ties.
  function greedy(side,at,s,memo=new Map()) {
    if (Math.floor(s/24/(side*side))===31) return {best:0,mean:0};
    if (!memo.has(s)) {
      const {rolls,hits}=nearest(side,at,s);
      let best=Infinity, sum=0;
      for (const h of hits) {const g=greedy(side,at,h,memo); best=Math.min(best,g.best); sum+=g.mean;}
      memo.set(s,{best:rolls+best,mean:rolls+(hits.length?sum/hits.length:Infinity)});
    }
    return memo.get(s);
  }
  // In how many of the 120 orders can the five pegs be taken? Undoing rolls
  // leads back to the start with the pegs still in the cube, so after the same
  // pegs the cube can reach the same squares whatever the order was.
  function orders(side,at,pose) {
    const n=side*side, to=grid(side), b=scratch(side), {seen,queue}=b, open=new Uint8Array(32), count=new Uint8Array(32);
    const first=home(at)*24+pose, can=new Uint8Array(32);
    open[0]=1;
    for (let mask=0;mask<31;mask++) if (open[mask]) {
      const stamp=++b.stamp;
      let size=1;
      queue[0]=first; seen[first]=stamp;
      for (let i=0;i<size;i++) {
        const c=Math.floor(queue[i]/24), p=queue[i]-c*24;
        for (let d=0;d<4;d++) {
          const k=to[c*4+d], id=k<0?POST:at[k];
          if (id===POST) continue;
          const q=TIP[p*4+d];
          if (id>0 && !(mask>>(id-1)&1)) {if (DOWN[q]===id) can[mask]|=1<<(id-1);}
          else if (seen[k*24+q]!==stamp) {seen[k*24+q]=stamp; queue[size++]=k*24+q;}
        }
      }
      for (let k=0;k<5;k++) if (can[mask]>>k&1) open[mask|1<<k]=1;
    }
    count[31]=1;
    for (let mask=30;mask>=0;mask--) for (let k=0;k<5;k++) if (can[mask]>>k&1) count[mask]+=count[mask|1<<k];
    return count[0];
  }
  // The shortest routes, all of them. Call right after search() from all twists.
  //   choices  rolls with two or more ways on, on the poorest shortest route
  //   stretch  most rolls in a row with only one way on
  //   leg      most rolls from one pickup to the next
  function routes(side,at,par,count) {
    const n=side*side, to=grid(side), {dist,queue}=buffer(side), {mark,choices,run,wait}=scratch(side);
    const layers=Array.from({length:par+1},()=>[]);
    for (let i=0;i<count;i++) if (dist[queue[i]]===par && queue[i]>=31*n*24) layers[par].push(queue[i]);
    for (const s of layers[par]) mark[s]=1;
    for (let t=par;t>0;t--) for (const s of layers[t]) {
      const spot=Math.floor(s/24), pose=s-spot*24, mask=Math.floor(spot/n), c=spot-mask*n, id=at[c];
      for (let d=0;d<4;d++) {
        const k=to[c*4+d];
        if (k<0 || at[k]===POST) continue;
        for (const m of id>0 && DOWN[pose]===id?[mask,mask&~(1<<(id-1))]:[mask]) {
          const u=(m*n+k)*24+TIP[pose*4+d];
          if (dist[u]===t-1 && !mark[u]) {mark[u]=1; layers[t-1].push(u);}
        }
      }
    }
    for (const s of layers[0]) choices[s]=run[s]=wait[s]=0;
    for (let t=1;t<=par;t++) for (const s of layers[t]) {choices[s]=999; run[s]=wait[s]=0;}
    let stretch=0, leg=0;
    for (let t=0;t<par;t++) for (const s of layers[t]) {
      const spot=Math.floor(s/24), pose=s-spot*24, mask=Math.floor(spot/n), c=spot-mask*n, next=[];
      let ways=0;
      for (let d=0;d<4;d++) {
        const k=to[c*4+d], id=k<0?POST:at[k];
        if (id===POST) continue;
        const q=TIP[pose*4+d], fresh=id>0 && !(mask>>(id-1)&1);
        if (fresh && DOWN[q]!==id) continue;
        ways++;
        const v=((fresh?mask|1<<(id-1):mask)*n+k)*24+q;
        if (mark[v] && dist[v]===t+1) next.push([v,fresh]);
      }
      // The way back is always open, so it does not count as a way on.
      const choice=ways>(t?2:1), row=choice?0:run[s]+1;
      stretch=Math.max(stretch,row);
      for (const [v,fresh] of next) {
        choices[v]=Math.min(choices[v],choices[s]+choice);
        run[v]=Math.max(run[v],row);
        if (fresh) leg=Math.max(leg,wait[s]+1); else wait[v]=Math.max(wait[v],wait[s]+1);
      }
    }
    const fewest=Math.min(...layers[par].map(s=>choices[s]));
    for (const l of layers) for (const s of l) mark[s]=0;
    return {choices:fewest,stretch,leg};
  }
  // Exact chance that a cube rolled at random, from a random twist and never
  // straight back unless there is no other way, is full after t rolls.
  function luck(side,at,steps) {
    const n=side*side, to=grid(side), c=home(at);
    const {count}=search(side,at,twists.map(p=>c*24+p),true), {queue}=buffer(side);
    const nodes=Array.from(queue.subarray(0,count)), index=new Map(nodes.map((s,i)=>[s,i]));
    const next=new Int32Array(count*4).fill(-1);
    nodes.forEach((s,i)=>{
      const spot=Math.floor(s/24), pose=s-spot*24, mask=Math.floor(spot/n), a=spot-mask*n;
      if (mask===31) return;
      for (let d=0;d<4;d++) {
        const k=to[a*4+d], id=k<0?POST:at[k], q=TIP[pose*4+d];
        if (id===POST) continue;
        const fresh=id>0 && !(mask>>(id-1)&1);
        if (!fresh || DOWN[q]===id) next[i*4+d]=index.get(((fresh?mask|1<<(id-1):mask)*n+k)*24+q);
      }
    });
    let now=new Float64Array(count*5), won=0, half=0;
    const list=[0];
    for (const p of twists) now[index.get(c*24+p)*5+4]+=.25;
    for (let t=1;t<=steps || (!half && t<5000);t++) {
      const then=new Float64Array(count*5);
      for (let i=0;i<count;i++) for (let l=0;l<5;l++) {
        const w=now[i*5+l];
        if (!w) continue;
        const back=l<4?(l+2)%4:-1, on=[];
        for (let d=0;d<4;d++) if (d!==back && next[i*4+d]>=0) on.push(d);
        if (!on.length) on.push(back);
        for (const d of on) {
          const j=next[i*4+d];
          if (nodes[j]>=31*n*24) won+=w/on.length; else then[j*5+d]+=w/on.length;
        }
      }
      now=then;
      if (t<=steps) list.push(won);
      if (!half && won>=.5) half=t;
    }
    return {list,half,positions:count};
  }
  function measure(layout) {
    const {side}=layout, at=check(layout), c=home(at), sources=twists.map(p=>c*24+p);
    const pars=sources.map(s=>search(side,at,[s]).par);
    if (pars.includes(-1)) return null;
    const {par,ways,count}=search(side,at,sources), route=routes(side,at,par,count);
    const memo=new Map(), runs=sources.map(s=>greedy(side,at,s,memo));
    const chance=luck(side,at,3*par);
    return {par,pars,ways,...route,
      orders:Math.min(...twists.map(p=>orders(side,at,p))),
      greedy:Math.min(...runs.map(g=>g.best)),typical:runs.reduce((a,g)=>a+g.mean,0)/4,
      first:Math.max(...sources.map(s=>nearest(side,at,s).rolls)),touch:touching(side,at),
      luck:chance.list[3*par],half:chance.half,positions:chance.positions};
  }

  // ---- generator ------------------------------------------------------------
  // Is this board's par exactly `par`? Bit m of word[cell*24+pose] says that the
  // cube can stand there with the pegs of m in it, so one sweep rolls all 32
  // peg sets at once. Rolling back is always legal: whatever is reached after t
  // rolls is reached after t+2 as well, and the words only ever gain bits.
  const HAS=[0,0xaaaaaaaa|0,0xcccccccc|0,0xf0f0f0f0|0,0xff00ff00|0,0xffff0000|0];
  const BACK=[0,1,2,3].map(d=>Int32Array.from({length:24},(_,q)=>TIP[q*4+d]));
  const FACE=[0,1,2,3,4,5].map(k=>Int32Array.from([...DOWN.keys()].filter(q=>DOWN[q]===k)));
  function sweep(side,at,most) { // par, or most+1 when it is longer or there is none
    const n=side*side, to=grid(side), {word}=scratch(side), c=home(at), [A,B,C,D]=BACK, zero=n*24;
    word.fill(0);
    for (const p of twists) word[c*24+p]=1;
    let colour=(c%side+Math.floor(c/side))&1;
    for (let t=1;t<=most;t++) {
      colour^=1;
      let any=0;
      for (let k=0;k<n;k++) {
        const id=at[k];
        if (id===POST || ((k%side+Math.floor(k/side))&1)!==colour) continue;
        const e=to[k*4]<0?zero:to[k*4]*24, f=to[k*4+1]<0?zero:to[k*4+1]*24;
        const g=to[k*4+2]<0?zero:to[k*4+2]*24, h=to[k*4+3]<0?zero:to[k*4+3]*24, own=k*24;
        if (id<=0) for (let q=0;q<24;q++) any|=word[own+q]|=word[e+A[q]]|word[f+B[q]]|word[g+C[q]]|word[h+D[q]];
        else {
          const has=HAS[id], shift=1<<(id-1);
          for (let q=0;q<24;q++) any|=word[own+q]|=(word[e+A[q]]|word[f+B[q]]|word[g+C[q]]|word[h+D[q]])&has;
          for (const q of FACE[id]) any|=word[own+q]|=((word[e+A[q]]|word[f+B[q]]|word[g+C[q]]|word[h+D[q]])&~has)<<shift;
        }
      }
      if (any<0) return t;
    }
    return most+1;
  }

  // The same seeded stream as docs/core.js.
  function random(seed) {
    let state=seed;
    return n=>{
      state=(Math.imul(state,1664525)+1013904223)>>>0;
      let x=state;
      x=Math.imul(x^(x>>>16),0x7feb352d);
      x=Math.imul(x^(x>>>15),0x846ca68b);
      return Math.floor(((x^(x>>>16))>>>0)/4294967296*n);
    };
  }

  // Board size 4, one level per number of posts. `par` is the exact length of the
  // shortest solution. `need` is what every shortest route, every twist and every
  // tie has to satisfy, see measure(). All 69,554,736 boards with up to four posts
  // (turned and mirrored copies counted once) were searched to pick these values.
  const levels=[
    {name:"Easy",side:4,posts:1,par:12,need:{choices:9,stretch:1,leg:5,orders:20,greedy:12,typical:12,first:3,touch:1}},
    {name:"Medium",side:4,posts:2,par:18,need:{choices:12,stretch:2,leg:7,orders:12,greedy:20,typical:22.5,first:4,touch:2}},
    {name:"Hard",side:4,posts:3,par:23,need:{choices:14,stretch:3,leg:10,orders:8,greedy:27,typical:29.9,first:5,touch:3}},
    {name:"Expert",side:4,posts:4,par:28,need:{choices:14,stretch:3,leg:12,orders:6,greedy:31,typical:35,first:7,touch:3}}
  ];
  // Where such boards exist. Six base 36 digits per entry: four for a pattern of
  // star and posts, star + 16*(one bit per post), and two for the number of ways
  // to stand the pegs around it, unnamed pegs, mirror images once. A seed picks
  // one of these by number, so seeds differ unless they differ by a multiple of
  // the total. The pegs are still found live, by the exact search. survey()
  // recounts an entry.
  const tables=[
    "000h2a000i13000j1j000l0n000m1v000n1j000q0x000r1w000v0l000w0e000y18000z0900100q00111j00120l00131c00141o00150w00161h"+
      "00170t00180m001913001a0p001b0v00e90600ea0a00eb0e00ee0c00ef0a00ei0500ej0e00en05",
    "001e01001h01001j01001n02001o01001p01001q03001r0400290k002b08002c0y002d06002e0p002f03002g05002h11002i03002j0v002k0u"+
      "002l06002m19002n04002o04002s0g002t0e002w0g002x0t00300h00310q004801004c01004d02008503008701008f03008w01008x0d008z04"+
      "00910z00920l00930r00941r00950m00961u00970l009808009918009a0l009b1j00aq0c00at0800au0400av0s00aw0n00ax0100ay0l00az05"+
      "00b00400b10i00b20400b30j00ep0b00er0z00eu1k00ev0b00ey0300ez1q00f30700f60l00f70300f80300fa0g00fb1100fc0g00fd0d00fe14"+
      "00ff0o00fg0700fh1500fi0b00fj1200g30100g40900g60u00g70800g80a00g91000ga0j00gb0w00gc0n00gd0f00ge1800gf0d00ht0100hu07"+
      "00hw0400hy0e00hz0n00i00400i11400i20m00i30w00i40d00i50r00i61400i70l00zp0200zr0300zs0700zt0200zu0k00zv0100zw0300zx0i"+
      "00zy0900zz0b016s0101700201s00101s10i01s50v01s80s01s90y01sc0u01sd0w037k02037l0l037n0i037p03037q1a037r0m037u0j037v1c"+
      "037z0a039c04039d0g039e0f039g0b039h09039i0h039j0e039l0d039m09039n0e039o03039p09039q0c039r0503y80203yc0203yd0103yh09"+
      "03yi0603yl0503ym0603yn0204qo0704qp1004qq0d04qr0904qs1704qt0j04qu1d06f40e06f50c06f60e06f80206f90a06fa0506fc041eo101"+
      "1eo206",
    "00h70400h80200h90100hb0100ig0100ii0200il0100in0300ix0100iz0300j00400jr0600js0100ju0500jx0500jz0700p20100p50400p704"+
      "00p80500pa08010501010801010901010a02010b01010c03010d03010e02010f02010p02010r01010s03010t01010u05011l01011m01011n03"+
      "011o06011p02011q06011r01013502013d02013f04013g0b013i05017b04017c05017d05017e08017f01017g04017h0c017i04017j09017o01"+
      "017t0f017v06017w0i017x03017y0i017z0601dz0101e00101e10201e20201e50101e701026e01026g01026h06026j01026k07026m02026n01"+
      "038j03038m02038n01038p01038s01038u03038v0103ae0403af0103ah0203aj0103am0503nm0203nq0103nr0203nu0a03nv0503nx0103ny02"+
      "03nz0703ys0103yt0303yv0503yx0c03yy0q03yz0603z00703z10b03z20f03z30a03z90103zb0103zd0a03ze0503zf0403zh0303zi0l03zj03"+
      "040503040707040904040a0r040b07040c05040d0a040e0f040f0a041s01041t01041w03041x01041z0104210d04220904230f04240d042508"+
      "04260y042706045h03045j01045l08045m0d045n09045o02045p06045q0g045r0304ro0104rp0404rq0404rt0804ru0704rv0604rw0104ry05"+
      "04rz0504y60105520105590105j80105j90205jd0505je0a05jf0205jh0b05ji0505jj0706fm0106fp0106fr0106fu0506fz0106g20106g501"+
      "06g60406g70106ga0306gb0b06ge0706gf0506gx0106h10106h20206h30406h60706h70206h90106hb0506me0406mj0706mm0106tj0206tm01"+
      "06tr0109kw0109ky0109l30309l70109lb010fwg010fwl010fwm010fwp010sgi010sgw010sgz050sh0040sh1010sh2020sh50f0sh8060sh902"+
      "0sha040shb031f2e011f2f011f2j051f2n011fgh021fgk061fgo011fgp01",
    "018f01019p0101em0103zp0103zt0103zu0403zw0103zx0203zy0503zz07040j01040p02040r04040s05040u0d04110104150104160a041801"+
      "041905041a05041b04042c01042d01042f01042h01042i08042j01042l05042m03042n02042y03043301043r01043u01043w01043y01043z01"+
      "046101046601046702047e09047h08047i01047j04048x01049101049601049901049a01049b0105c20105ca0305cd0305cf0205jl0105jp01"+
      "05jt0405ju0305jv0605jx0205jy0705jz0105l60105mp0105my0405mz0105n10405n20105n30705q90105qh0705qj0305qm0606gn0106hi01"+
      "06hj0206hn0106hq0306hr0306hz0206i20106i30106i50106o70306oa0206ob0206of0206ty0206tz0106u30206u60406u701070n01070q01"+
      "070v0109ln0109lx0109lz0609m20809m70209my0209mz0409n20209za0409ze0109zf0509zi030b5s010b5t070b5u010b5w020b5x010b5y02"+
      "0six030sp1010sp5040sp6030sp9040spb020ys1020ys3060ys6030yse010yv5050yv8050yv9010yva050yvi011fnp011fnu011fnx011fnz02"+
      "1fux011gk6011gkb011gke021gkr011gkt011gku011gne021gnf011gnh021gni011gyj011imh011imi061iml051imm011imn041jc4011jcf01"+
      "243l01243r01243s01243t02243u05243x03243z03"
  ].map(text=>{
    let total=0;
    const list=text.match(/.{6}/g).map(t=>{
      const count=parseInt(t.slice(4),36), entry={code:parseInt(t.slice(0,4),36),first:total,count};
      total+=count;
      return entry;
    });
    return {list,total};
  });

  // Does the board keep every promise of `need`? The questions that turn down
  // most boards for the least work come first.
  function keeps(side,at,par,need) {
    if (sweep(side,at,par)!==par) return false;
    const c=home(at), sources=twists.map(p=>c*24+p), memo=new Map();
    if (sources.some(s=>nearest(side,at,s).rolls>need.first)) return false;
    let sum=0;
    for (const s of sources) {
      const g=greedy(side,at,s,memo);
      if (g.best<need.greedy) return false;
      sum+=g.mean;
    }
    if (sum/4<need.typical || !twists.every(p=>orders(side,at,p)>=need.orders)) return false;
    const r=routes(side,at,par,search(side,at,sources).count);
    return r.choices>=need.choices && r.stretch<=need.stretch && r.leg<=need.leg;
  }

  // The eight ways to turn and mirror a board.
  const view=(side,k,c)=>{
    let x=c%side, y=Math.floor(c/side);
    if (k&1) x=side-1-x;
    if (k&2) y=side-1-y;
    return k&4?x*side+y:y*side+x;
  };
  const mirrored=k=>!!((k^k>>1^k>>2)&1);
  // The same board seen in another way. A mirror image needs a mirrored cube,
  // and swapping the east and west shapes gives exactly that. Turning the four
  // side shapes around the cube changes nothing either: any twist is allowed.
  function see(side,at,k,turns=0) {
    const out=new Int8Array(at.length);
    for (let c=0;c<at.length;c++) {
      let v=at[c];
      if (v>1 && v<POST) {
        for (let i=0;i<turns;i++) v=[0,0,4,5,3,2][v];
        if (mirrored(k) && v>3) v=9-v;
      }
      out[view(side,k,c)]=v;
    }
    return out;
  }
  // Equal for two layouts exactly when turning or mirroring one puts its star,
  // posts and pegs where the other has them, whichever pegs they are.
  function canon({side,cells}) {
    const at=parse({side,cells}).map(v=>v>0 && v<POST?1:v);
    return [0,1,2,3,4,5,6,7].map(k=>print(side,see(side,at,k))).sort()[0];
  }

  // Walk through every way to stand five pegs around a star and posts, and call
  // found(boards) for each set of squares on which some choice of pegs keeps
  // `need`. Stops when found() returns true.
  function around(side,code,par,need,found) {
    const n=side*side, at=new Int8Array(n).fill(BARE), star=code&15;
    at[star]=0;
    for (let c=0;c<n;c++) if (code>>(c+4)&1) at[c]=POST;
    const free=Array.from(at.keys()).filter(c=>at[c]===BARE);
    const same=[1,2,3,4,5,6,7].filter(k=>{const b=see(side,at,k); return b.every((v,c)=>v===at[c]);});
    const pick=[0,1,2,3,4];
    while (true) {
      const cells=pick.map(i=>free[i]), set=cells.reduce((m,c)=>m|1<<c,0);
      for (const c of cells) at[c]=1;
      if (touching(side,at)<=need.touch && same.every(k=>cells.reduce((m,c)=>m|1<<view(side,k,c),0)>=set)) {
        // Fix the disc, then the square on the first of the other four cells:
        // the other choices only turn the cube.
        const boards=[];
        for (const disc of cells) {
          const [a,...rest]=cells.filter(c=>c!==disc);
          for (const [x,y,z] of [[3,4,5],[3,5,4],[4,3,5],[4,5,3],[5,3,4],[5,4,3]]) {
            at[disc]=1; at[a]=2; at[rest[0]]=x; at[rest[1]]=y; at[rest[2]]=z;
            if (keeps(side,at,par,need)) boards.push(at.slice());
          }
        }
        if (boards.length && found(boards)) return;
      }
      for (const c of cells) at[c]=BARE;
      let i=4;
      while (i>=0 && pick[i]===free.length-5+i) i--;
      if (i<0) return;
      pick[i]++;
      while (++i<5) pick[i]=pick[i-1]+1;
    }
  }
  // Recount one entry of a table, or any other pattern of star and posts.
  function survey(level,code) {
    const {side,par,need}=levels[level];
    let layouts=0, boards=0;
    around(side,code,par,need,b=>{layouts++; boards+=b.length;});
    return {layouts,boards};
  }
  function graded(level,seed,rand) {
    const {side,par,need}=levels[level], {list,total}=tables[level];
    const wanted=(seed*631+level*97)%total; // 631 is a prime that divides no total
    const entry=list.findLast(e=>e.first<=wanted);
    let skip=wanted-entry.first, result;
    around(side,entry.code,par,need,boards=>{
      if (skip--) return false;
      result=boards[rand(boards.length)];
      return true;
    });
    if (!result) throw Error("The table of boards does not match the rules.");
    return see(side,result,rand(8),rand(4));
  }

  // Any other number of posts, rolls or squares. Swap squares until the shortest
  // solution has the wanted length, then keep the board that comes closest to
  // what the levels promise.
  function custom({side,posts,par},rand) {
    const n=side*side, at=new Int8Array(n), most=par+8;
    const over=(v,top)=>Math.max(0,v-top);
    const faults=()=>{
      const c=home(at), sources=twists.map(p=>c*24+p), fewest=Math.min(...twists.map(p=>orders(side,at,p)));
      if (!fewest) return Infinity;
      const r=routes(side,at,par,search(side,at,sources).count), memo=new Map();
      const g=sources.map(s=>greedy(side,at,s,memo)), best=Math.min(...g.map(a=>a.best));
      const mean=g.reduce((a,b)=>a+b.mean,0)/4;
      return over(.5*par,r.choices)+2*over(r.stretch,3)+over(r.leg,.45*par)+over(6,fewest)+over(1.1*par,best)+
        over(1.25*par,mean)+over(Math.max(...sources.map(s=>nearest(side,at,s).rolls)),5)+over(touching(side,at),3);
    };
    let best=Infinity, keep, looks=0;
    for (let round=0;round<4000 && !(keep && (looks>=100 || round>=60));round++) {
      const deck=Array.from({length:n},(_,i)=>i<6?i:i<6+posts?POST:BARE);
      for (let i=n-1;i>=0;i--) {const j=rand(i+1); at[i]=deck[j]; deck[j]=deck[i];}
      let now=sweep(side,at,most), own=Infinity;
      for (let t=0;t<250;t++) {
        const i=rand(n), j=rand(n), a=at[i], b=at[j];
        if (a===b) continue;
        at[i]=b; at[j]=a;
        const next=sweep(side,at,most);
        let good=Math.abs(next-par)<=Math.abs(now-par), score=Infinity;
        if (next===par) {
          score=faults(); looks++;
          good=now!==par || score<=own;
          if (score<best) {best=score; keep=at.slice();}
          if (best<=2) return keep;
        }
        if (good) {now=next; own=score;} else {at[i]=a; at[j]=b;}
      }
    }
    if (!keep) throw Error("No board with that shortest solution was found. Choose fewer rolls or more posts.");
    return keep;
  }

  const defaults=level=>({side:levels[level].side,posts:levels[level].posts,par:levels[level].par});
  const fields=[["side","Squares per side",4,5],["posts","Posts",0,4],["par","Shortest solution (rolls)",8,42]];
  // Lengths the generator delivers for every seed tried. `longest` is the exact
  // maximum on a 4 x 4 board, from the search of all boards.
  const reach={4:[[8,18],[8,24],[8,31],[8,42],[8,42]],5:[[8,22],[8,26],[8,29],[8,36],[8,42]]};
  const longest=[23,30,45,54,53];
  function limits({side=4,posts=1}={}) {
    const [low,high]=reach[side][posts];
    return {par:{values:Array.from({length:high-low+1},(_,i)=>low+i)}};
  }
  function generate(params={},level=1,seed=42) {
    if (!levels[level]) throw Error("Choose level 0 to 3.");
    if (!Number.isInteger(seed) || seed<0 || seed>999999) throw Error("The seed is a whole number from 0 to 999999.");
    const given=Object.fromEntries(Object.entries(params).filter(([k,v])=>["side","posts","par"].includes(k) && v!==undefined));
    const p={...defaults(level),...given}, own=levels[level];
    if (!reach[p.side]?.[p.posts]) throw Error("Choose 4 or 5 squares per side and 0 to 4 posts.");
    if (!limits(p).par.values.includes(p.par)) throw Error("Choose "+reach[p.side][p.posts].join(" to ")+" rolls for this board.");
    const rand=random((seed*4+level)>>>0);
    const at=p.side===own.side && p.posts===own.posts && p.par===own.par?graded(level,seed,rand):custom(p,rand);
    return complete(p.side,print(p.side,at));
  }
  // A seed whose layout differs from the current one, also when turned or mirrored.
  function nextSeed(params,current,fresh,level=1) {
    const old=canon(generate(params,level,current));
    let seed=fresh;
    while (canon(generate(params,level,seed))===old) seed=(seed+1)%1000000;
    return seed;
  }

  const api={shapes,sides,dirs,levels,defaults,fields,limits,longest,generate,nextSeed,complete,measure,canon,survey,tables,
    solve,start,step,why,solved,faces,poses,twists,tip,odd,sweep,parse,random};
  globalThis.PocketsGame=api;
  if (typeof module!=="undefined" && module.exports) module.exports=api;
})();
