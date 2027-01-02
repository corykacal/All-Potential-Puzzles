// Three captive balls on three faces of one cube. Tipping or leaning the cube
// drives two of them at most and leaves the third alone.
// Generator and solver need only docs/geometry.js and docs/core.js.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.PuzzleLab)
    for (const f of ["geometry","core"]) require("../../docs/"+f+".js");
  const {engines,random}=PuzzleLab;
  const n=4, N=n*n, far=N-1;          // the three mazes share the corner at cell far
  const inner=[5,6,9,10];             // home cells: few walls hold a ball here
  // Sides of the cube: 2*axis, plus one for the side in the + direction.
  // Maze a lies on the + side of axis a. Its columns run along axis a+1 and
  // its rows along axis a+2, so the three mazes meet at the (+,+,+) corner.
  const axis=s=>s>>1, sides=[0,1,2,3,4,5], from=4; // start standing on -z
  const next=sides.map(d=>sides.filter(e=>axis(e)!==axis(d)));
  // A move goes toward a neighbouring side. A tip goes all the way. A deep lean
  // (30 to 45 degrees) and a light lean (12 to 16) go part of the way and come
  // back. The deep one rolls the same balls as the tip. The light one leaves the
  // ball on the level face in its dimple.
  const kinds=["tip","deep lean","light lean"];
  const moves=next.map(row=>row.flatMap(to=>kinds.map(kind=>({to,kind}))));

  // A maze is a list of N bit masks: 1 opens toward column+1, 2 toward row+1.
  // Every maze is a tree. A loop would leave a loose island in the slotted lid.
  const edges=[];
  for (let c=0;c<N;c++) {
    if (c%n<n-1) edges.push([c,c+1,1]);
    if (c<N-n) edges.push([c,c+n,2]);
  }
  const masks=set=>{
    const m=Array(N).fill(0);
    for (const e of set) m[edges[e][0]]|=edges[e][2];
    return m;
  };
  // The start cell must hold its ball while the cube stands on -z.
  const banned=[edges.findIndex(([a,b])=>a===far-n && b===far),
    edges.findIndex(([a,b])=>a===far-1 && b===far),-1];
  function tree(rand,a) {
    const order=edges.map((_,i)=>i).filter(i=>i!==banned[a]), root=Array.from({length:N},(_,i)=>i);
    const find=i=>root[i]===i?i:(root[i]=find(root[i])), set=new Set();
    while (order.length) {
      const [e]=order.splice(rand(order.length),1), [u,v]=edges[e];
      if (find(u)!==find(v)) { root[find(u)]=find(v); set.add(e); }
    }
    return set;
  }
  // Open one wall and close another passage on the loop that makes.
  function mutate(set,rand,a) {
    const shut=edges.map((_,i)=>i).filter(i=>!set.has(i) && i!==banned[a]);
    const e=shut[rand(shut.length)], [u,v]=edges[e], back=new Map([[u,-1]]), queue=[u];
    for (const c of queue) for (const f of set) {
      const [p,q]=edges[f], d=p===c?q:q===c?p:-1;
      if (d>=0 && !back.has(d)) { back.set(d,f); queue.push(d); }
    }
    const loop=[];
    for (let c=v;c!==u;) { const f=back.get(c); loop.push(f); c=edges[f][0]===c?edges[f][1]:edges[f][0]; }
    const out=new Set(set);
    out.delete(loop[rand(loop.length)]); out.add(e);
    return out;
  }

  function open(m,a,c,s) {
    const column=axis(s)===(a+1)%3, up=s&1;
    if (column) return up?!!(m[c]&1):c%n>0 && !!(m[c-1]&1);
    return up?!!(m[c]&2):c>=n && !!(m[c-n]&2);
  }
  const step=(a,c,s)=>c+(axis(s)===(a+1)%3?1:n)*(s&1?1:-1);
  // Where ball a stops when the cube goes from standing on d to standing on e.
  function roll(m,a,c,d,e) {
    if (axis(e)===a) return c;                    // its face ends level: no pull
    if (axis(d)===a) {                            // its face was level: one clean run
      while (open(m,a,c,e)) c=step(a,c,e);
      return c;
    }
    // Gravity swings within this maze. The ball rolls toward e while d still
    // pulls, so it drops into the first gap on side d.
    for (;;) {
      if (open(m,a,c,d)) c=step(a,c,d);
      else if (open(m,a,c,e)) c=step(a,c,e);
      else return c;
    }
  }
  // A quick move can carry the ball past gaps on side d. These are all the
  // places it can then stop, after a tip or after a lean that is set back. A
  // move with one entry here ends the same at any ordinary speed. A light lean
  // is too gentle to carry a ball past a gap.
  function fast(m,a,c,d,e,lean=false) {
    if (axis(d)===a || axis(e)===a) return [roll(m,a,c,d,e)];
    const queue=[c];
    for (const x of queue) for (const s of [d,e])
      if (open(m,a,x,s) && !queue.includes(step(a,x,s))) queue.push(step(a,x,s));
    const ends=queue.filter(x=>!open(m,a,x,e));
    return lean?[...new Set(ends.map(x=>roll(m,a,x,d,e)))]:ends;
  }
  const table=f=>(m,a)=>sides.map(d=>sides.map(e=>axis(d)===axis(e)?null:
    Uint8Array.from({length:N},(_,c)=>f(m,a,c,d,e))));
  const tables=table(roll), sure=[false,true].map(lean=>table((...q)=>+(fast(...q,lean).length===1)));

  const pack=(s,a,b,c)=>s+6*(a+N*(b+N*c)), total=6*N**3;
  const unpack=k=>{ const s=k%6, r=(k-s)/6; return {side:s,balls:[r%N,Math.floor(r/N)%N,Math.floor(r/N/N)]}; };
  const follow=(T,d,a,b,c,{to:e,kind})=>{
    const p=[T[0][d][e][a],T[1][d][e][b],T[2][d][e][c]];
    if (kind!==kinds[2]) return pack(kind===kinds[0]?e:d,...p);
    const q=[a,b,c], free=3-axis(d)-axis(e);
    q[free]=p[free];
    return pack(d,...q);
  };
  const index=new Int32Array(total).fill(-1);     // reused between candidates
  const goal=(homes,balls)=>balls.reduce((s,c,i)=>s|(c===homes[i])<<i,0);
  // Every position reachable from start. Row entry i is the result of move i.
  function explore(mazes,homes,start,leans=true) {
    const T=mazes.map(tables), keys=[pack(start.side,...start.balls)], out=[];
    index[keys[0]]=0;
    for (let i=0;i<keys.length;i++) {
      const {side,balls}=unpack(keys[i]);
      out.push(moves[side].filter(m=>leans || m.kind===kinds[0]).map(m=>{
        const k=follow(T,side,...balls,m);
        if (index[k]<0) { index[k]=keys.length; keys.push(k); }
        return index[k];
      }));
    }
    for (const k of keys) index[k]=-1;
    return graph(keys,out,keys.map(k=>goal(homes,unpack(k).balls)));
  }
  function graph(keys,out,home) {
    const back=keys.map(()=>[]);
    out.forEach((row,i)=>row.forEach(j=>back[j].push(i)));
    return {keys,out,back,home};
  }
  function distances(G,target) {
    const D=new Int32Array(G.keys.length).fill(-1), queue=[];
    D.forEach((_,i)=>{ if (target(i)) { D[i]=0; queue.push(i); } });
    for (const i of queue) for (const j of G.back[i]) if (D[j]<0) { D[j]=D[i]+1; queue.push(j); }
    return D;
  }
  // Home one ball by a shortest route, never let it leave, home a second, then
  // the third. Returns how many of the six orders get through.
  function serial(G) {
    let good=0;
    for (const order of [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]) {
      let front=[0], kept=0;
      for (const b of order) {
        const want=kept|1<<b, seen=new Uint8Array(G.keys.length);
        front.forEach(i=>seen[i]=1);
        let hit;
        for (let layer=front;;) {
          hit=layer.filter(i=>(G.home[i]&want)===want);
          if (hit.length || !layer.length) break;
          const more=[];
          for (const i of layer) for (const j of G.out[i])
            if ((G.home[j]&kept)===kept && !seen[j]) { seen[j]=1; more.push(j); }
          layer=more;
        }
        front=hit; kept=want;
      }
      if (front.length) good++;
    }
    return good;
  }
  // Length of the shortest win on which no ball that is home ever leaves. -1 if
  // every win has to send a ball out again.
  function keeping(G) {
    const D=new Int32Array(G.keys.length).fill(-1), queue=[0];
    D[0]=0;
    for (const i of queue) {
      if (G.home[i]===7) return D[i];
      for (const j of G.out[i]) if (D[j]<0 && (G.home[i]&G.home[j])===G.home[i]) { D[j]=D[i]+1; queue.push(j); }
    }
    return -1;
  }
  // Fewest moves from the start to a win, without building the whole graph.
  function reach(mazes,homes) {
    const T=mazes.map(tables), seen=new Uint8Array(total), first=start();
    let layer=[pack(first.side,...first.balls)];
    seen[layer[0]]=1;
    for (let depth=0;layer.length;depth++) {
      const more=[];
      for (const key of layer) {
        const {side,balls}=unpack(key);
        if (goal(homes,balls)===7) return depth;
        for (const m of moves[side]) {
          const k=follow(T,side,...balls,m);
          if (!seen[k]) { seen[k]=1; more.push(k); }
        }
      }
      layer=more;
    }
    return 99;
  }
  const start=()=>({side:from,balls:[far,far,far]});
  // Can the game still be won from every placement of the balls on every side?
  // Then no careless tip, shake or stop part-way can spoil it.
  function unspoilable(mazes,homes) {
    const T=mazes.map(tables), back=Array.from({length:total},()=>[]), seen=new Uint8Array(total), queue=[];
    for (let k=0;k<total;k++) {
      const {side,balls}=unpack(k);
      for (const m of moves[side]) back[follow(T,side,...balls,m)].push(k);
      if (goal(homes,balls)===7) { seen[k]=1; queue.push(k); }
    }
    for (const k of queue) for (const j of back[k]) if (!seen[j]) { seen[j]=1; queue.push(j); }
    return queue.length===total;
  }

  // Any slow hand motion. Directions of gravity fall into classes by which ways
  // each maze pulls its ball: level within hold degrees, one way within slack
  // degrees of a wall, otherwise two ways with the stronger first.
  let handClasses;
  function classes(hold=22,slack=10) {
    if (handClasses) return handClasses;
    const th=Math.tan(hold*Math.PI/180), ts=Math.tan(slack*Math.PI/180), M=90;
    const ids=new Map(), pulls=[], near=[];
    const id=g=>{
      const pull=[0,1,2].map(a=>{
        const b=(a+1)%3, c=(a+2)%3, u=Math.abs(g[b]), v=Math.abs(g[c]), U=2*b+(g[b]>0), V=2*c+(g[c]>0);
        return Math.hypot(u,v)<Math.abs(g[a])*th?[]:u<v*ts?[V]:v<u*ts?[U]:u>v?[U,V]:[V,U];
      }), key=pull.join("|");
      if (!ids.has(key)) { ids.set(key,ids.size); pulls.push(pull); near.push(new Set()); }
      return ids.get(key);
    };
    const at=(s,i,j)=>{
      const g=[0,0,0], a=axis(s), f=x=>Math.tan((2*Math.min(M,x)/M-1)*Math.PI/4);
      g[a]=s&1?1:-1; g[(a+1)%3]=f(i+.00123); g[(a+2)%3]=f(j+.00071);
      return id(g);
    };
    for (const s of sides) for (let i=0;i<=M;i++) for (let j=0;j<=M;j++)
      for (const [x,y] of [[1,0],[0,1]]) if (i+x<=M && j+y<=M) {
        const A=at(s,i,j), B=at(s,i+x,j+y);
        if (A!==B) { near[A].add(B); near[B].add(A); }
      }
    const g=[0,0,0]; g[axis(from)]=-1;
    return handClasses={pulls,near:near.map(x=>[...x]),rest:id(g)};
  }
  const handIndex=new Int32Array(256*N**3).fill(-1);
  function hand(mazes,homes) {
    const {pulls,near,rest}=classes(), cube=N**3;
    const T=pulls.map(pull=>pull.map((ways,a)=>Uint8Array.from({length:N},(_,c)=>{
      for (;;) {
        const s=ways.find(s=>open(mazes[a],a,c,s));
        if (s===undefined) return c;
        c=step(a,c,s);
      }
    })));
    const keys=[rest*cube+far*(1+N+N*N)], out=[];
    handIndex[keys[0]]=0;
    for (let i=0;i<keys.length;i++) {
      const k=Math.floor(keys[i]/cube), a=keys[i]%N, b=Math.floor(keys[i]/N)%N, c=Math.floor(keys[i]/N/N)%N;
      out.push(near[k].map(j=>{
        const q=j*cube+T[j][0][a]+N*(T[j][1][b]+N*T[j][2][c]);
        if (handIndex[q]<0) { handIndex[q]=keys.length; keys.push(q); }
        return handIndex[q];
      }));
    }
    for (const k of keys) handIndex[k]=-1;
    return graph(keys,out,keys.map(k=>goal(homes,[k%N,Math.floor(k/N)%N,Math.floor(k/N/N)%N])));
  }

  // A shortest solution from any settled position. With steady set it uses only
  // tips and deep leans that end the same at any ordinary speed, and finishes
  // standing on a plain side, so all three balls can be seen. Ties go to tips.
  function solve(mazes,homes,state=start(),steady=false,G=explore(mazes,homes,state)) {
    const S=sure.map(f=>mazes.map(f)), at=G.keys.map(unpack);
    const ok=(i,x)=>{
      const {side:d,balls}=at[i], m=moves[d][x];
      return !steady || m.kind!==kinds[2] && balls.every((c,a)=>S[+(m.kind!==kinds[0])][a][d][m.to][c]);
    };
    const back=G.keys.map(()=>[]);
    G.out.forEach((row,i)=>row.forEach((j,x)=>{ if (ok(i,x)) back[j].push(i); }));
    const D=distances({...G,back},i=>G.home[i]===7 && (!steady || at[i].side%2===0));
    if (D[0]<0) return null;
    const price=new Map(), choice=new Map(), cost=i=>{
      if (!D[i]) return 0;
      if (price.has(i)) return price.get(i);
      let best=Infinity;
      G.out[i].forEach((j,x)=>{
        if (D[j]!==D[i]-1 || !ok(i,x)) return;
        const c=cost(j)+[0,1,3][x%3];
        if (c<best) { best=c; choice.set(i,x); }
      });
      price.set(i,best);
      return best;
    };
    cost(0);
    const path=[];
    for (let i=0;D[i];) { const x=choice.get(i); path.push(moves[at[i].side][x]); i=G.out[i][x]; }
    return path;
  }
  function move(mazes,{side,balls},{to,kind}) {
    if (axis(side)===axis(to) || !kinds.includes(kind)) throw Error("Tip or lean toward a neighbouring side.");
    const free=3-axis(side)-axis(to);
    return {side:kind===kinds[0]?to:side,
      balls:balls.map((c,a)=>kind===kinds[2] && a!==free?c:roll(mazes[a],a,c,side,to))};
  }

  // Everything a cube must pass. Returns null for a cube that fails or whose
  // shortest solution does not fit.
  function judge(mazes,homes,fits=()=>true) {
    if (!fits(reach(mazes,homes))) return null;
    const G=explore(mazes,homes,start()), D=distances(G,i=>G.home[i]===7);
    // Winnable from everywhere, and only by sending a ball out of its target.
    if (D.some(d=>d<0) || D[0]<5 || keeping(G)>=0) return null;
    // A win without the delicate light lean, at any ordinary speed.
    const path=solve(mazes,homes,start(),true,G);
    if (!path || path.length>D[0]+4) return null;
    // No careless placement is lost, and no slow hand motion brings the balls
    // home one at a time.
    if (!unspoilable(mazes,homes) || serial(hand(mazes,homes))) return null;
    const reset=distances(G,i=>i===0);
    if (reset.some(d=>d<0)) return null;
    return {G,D,path,reset:Math.min(...reset.filter((_,i)=>G.home[i]===7))};
  }
  // Cubes found by a long hill climb (search.js). Random cubes almost never
  // pass, but about one wall change in three takes a good cube to another good
  // one. So each seed wanders away from one of these through good cubes only.
  const seeds=[
    ["3122233020101110","3122211023321000","3130011231221010",[10,5,5]],
    ["3112222222101110","3130303023320000","3130301222301010",[10,9,9]],
    ["3232210222301010","3130303221021100","2132112023121010",[9,6,9]],
    ["3112102233100110","2312312221021100","2310323021221010",[5,9,6]],
    ["3302212232300010","1312212030321100","3122302222300110",[6,5,9]],
    ["3302223003301010","3112123022321000","3112211031101110",[6,5,5]],
    ["1310332220101110","2312221230221100","3232210222301010",[6,10,9]],
    ["3012323023300010","1132302022321100","3130101233100110",[6,5,5]],
    ["2112230233100110","2312210222321100","3312201031101110",[5,6,6]],
    ["1122323220201110","3112233000321100","1132302012121110",[5,6,10]],
    ["1310311233000110","3112212212121100","3130030232300110",[10,9,5]],
    ["1312212233000110","1130323020321100","1212233010321100",[5,5,5]]
  ];
  const digits=s=>[...s].map(Number);
  const walls=m=>new Set(edges.map((_,i)=>i).filter(i=>m[edges[i][0]]&edges[i][2]));
  const wander=12;                 // accepted changes before the length counts
  function design(length,seed) {
    const rand=random((seed+length*1000003)>>>0);
    for (let round=0;round<20;round++) {
      const first=seeds[rand(seeds.length)];
      let sets=first.slice(0,3).map(s=>walls(digits(s))), homes=first[3], off=Infinity, kept=0;
      for (let k=0;k<300;k++) {
        const trial=sets.slice(), goals=homes.slice(), a=rand(3);
        if (rand(6)) trial[a]=mutate(sets[a],rand,a); else goals[a]=inner[rand(4)];
        const mazes=trial.map(masks), found=judge(mazes,goals,d=>kept<wander || Math.abs(d-length)<=off);
        if (!found) continue;
        const gap=Math.abs(found.D[0]-length);
        sets=trial; homes=goals; off=gap; kept++;
        if (kept>wander && !gap) return {mazes,homes,...found};
      }
    }
    throw Error("No cube matched this length. Try another seed.");
  }

  // Words for someone who keeps facing the same way. Maze 1 faces them at the
  // start, maze 2 is on their right and maze 3 is on top.
  function directions(path) {
    let down=from, front=1, right=3;
    return path.map(({to:e,kind})=>{
      const up=down^1, way=e===front?"toward you":e===(front^1)?"away from you":e===right?"to the right":"to the left";
      if (kind!==kinds[0]) return (kind===kinds[1]?"Lean it well over ":"Lean it a little ")+way+", then set it back.";
      if (e===front) front=up;
      else if (e===(front^1)) front=down;
      else if (e===right) right=up;
      else right=down;
      down=e;
      return "Tip it "+way+" onto the next side.";
    });
  }

  const fields=[["length","Shortest solution (moves)",7,12]];
  const rules="Tip the cube over a bottom edge onto its next side, or lean it and set it back. Spinning it on the table or lifting it straight up is free. Get all three balls into the round targets at the same time.";
  engines.tiltcube={
    title:"Tilt Cube",subtitle:"Send three balls home with the same tips",fields,generationFields:fields,
    printFields:[["gap","Sliding fit per side (mm)",.15,.35,.05]],
    defaults:level=>({length:[8,9,10,11][level],gap:.2}),
    n,far,inner,sides,kinds,moves,start,move,solve,judge,design,explore,distances,serial,keeping,unspoilable,
    hand,classes,unpack,roll,fast,open,step,directions,tree,mutate,masks,sure,
    build(params,level,seed) {
      const {mazes,homes,path,G,D,reset}=design(params.length,seed);
      const layout={mazes,homes,start:start()}, states=[layout.start];
      for (const m of path) states.push(move(mazes,states.at(-1),m));
      const words=directions(path), mesh=globalThis.TiltcubeMesh, parts=mesh?mesh.parts(layout,params):[];
      const walkthrough=states.map((state,i)=>{
        const home=state.balls.filter((c,a)=>c===homes[a]).length;
        return {state,duration:1100,parts:mesh?mesh.place(parts,state,params):[],
          caption:(i?words[i-1]:"Stand it with the three balls around the top corner.")+" "+
            (home===3?"All three are home. You win!":home+" of 3 balls home.")};
      });
      return {parts,layout,path,walkthrough,reusable:false,metric:[D[0],"moves"],
        secondary:[G.keys.length,"reachable positions"],
        difficulty:{metric:"Shortest solution",value:D[0],unit:"moves"},
        stats:{states:G.keys.length,farthest:Math.max(...D),reset},
        difficultyNote:"A tip and a lean each count as one move. In every solution some ball has to leave its target again.",
        startText:"Gather the three balls around the corner where the mazes meet.",
        winText:"All three balls rest in the round targets while the cube stands still.",rules,
        print:"Print every part flat as placed. Buy three 8 mm steel balls. Drop one into each tray before sliding its lid on.",
        solution:"Keep facing the same way. Start with the three-dot maze on top and the one-dot maze facing you.\n\n"+
          words.map((w,i)=>(i+1)+". "+w).join("\n")};
    }
  };
})();
