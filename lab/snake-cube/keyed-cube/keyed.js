// Keyed Cube: a shape sorter you roll. Pure logic: generator, exact solver, measures.
// Runs in a browser (window.KeyedCube) and in node (require). No meshes here.
//
// Coordinates. cells[0] is the FAR (north) row, as on a printed page. x counts
// from the west, y counts from the SOUTH row, so cells[rows-1-y][x] is the cell
// and N adds one to y, exactly as in docs/roll.js. An orientation is the triple
// [east, north, top] of die numbers, opposite faces add to 7, and tip() is the
// one in docs/roll.js. The cube starts as HOME = [3,5,1].
(() => {
  "use strict";
  const HOME=[3,5,1], DIR="NESW", DX=[0,1,0,-1], DY=[1,0,-1,0];
  function tip([x,y,z],d) {
    switch (d) {
      case "N": return [x,z,7-y];
      case "S": return [x,7-z,y];
      case "E": return [z,y,7-x];
      case "W": return [7-z,y,x];
    }
    throw Error("Choose N, E, S or W.");
  }

  // The 24 frames, numbered in the order a search from HOME finds them.
  // Claim used from research/puzzles/rolling_mission.md: every quarter roll is an odd
  // permutation of the cube's four body diagonals, so exactly 12 of the 24
  // frames are even. A roll also changes the checkerboard colour of the cell.
  // Hence frame parity = colour change since the start, and at most 12 frames
  // can ever occur on a given cell. SIGN holds that parity; prove() checks it.
  const FRAMES=[HOME], KEY=new Map([[HOME.join(),0]]), TIP=[];
  for (let i=0;i<FRAMES.length;i++) {
    TIP.push([...DIR].map(d=>{
      const f=tip(FRAMES[i],d), k=f.join();
      if (!KEY.has(k)) {KEY.set(k,FRAMES.length); FRAMES.push(f);}
      return KEY.get(k);
    }));
  }
  const AXES=[[1,1,1],[1,1,-1],[1,-1,1],[-1,1,1]];
  function diagonalSign(f) { // parity of the permutation of body diagonals
    const row=f.map(n=>{const i=HOME.indexOf(n); return i>=0?[i,1]:[HOME.indexOf(7-n),-1];});
    const p=AXES.map(a=>{
      const b=row.map(([i,s])=>s*a[i]);
      return AXES.findIndex(c=>Math.abs(c[0]*b[0]+c[1]*b[1]+c[2]*b[2])===3);
    });
    let n=0;
    for (let i=0;i<4;i++) for (let j=0;j<i;j++) if (p[j]>p[i]) n++;
    return n&1;
  }
  const SIGN=FRAMES.map(diagonalSign);
  const DOWN=FRAMES.map(f=>7-f[2]); // die number of the face on the board
  function prove() {
    const ok=(c,m)=>{if (!c) throw Error("Invariant broken: "+m);};
    ok(FRAMES.length===24,"24 frames");
    ok(SIGN.reduce((a,b)=>a+b)===12,"half the frames are odd");
    TIP.forEach((t,i)=>t.forEach((j,d)=>{
      ok(SIGN[i]!==SIGN[j],"a roll is odd");
      ok(TIP[j][(d+2)%4]===i,"rolling back undoes a roll");
    }));
    // Consequence for peg shapes: with one face down and the parity fixed just
    // two frames remain, a half turn apart. So half-turn symmetry already
    // accepts everything a quarter-turn symmetric peg can ever meet.
    for (let n=1;n<=6;n++) for (const s of [0,1]) {
      const two=FRAMES.filter((f,i)=>DOWN[i]===n && SIGN[i]===s);
      ok(two.length===2 && two[0][0]===7-two[1][0] && two[0][1]===7-two[1][1],"two frames a half turn apart");
    }
    return true;
  }

  // ---- shapes ---------------------------------------------------------------
  // Outlines in mm live in shapes.js under the same letters. Here a peg only
  // needs its symmetry: how many of the four quarter turns it accepts. The
  // half moon stands on the start cell alone and fits one way round, so the
  // start peg sets up the whole cube without a word of instruction.
  const SHAPES={
    S:{name:"star",turns:4}, M:{name:"half moon",turns:1}, O:{name:"circle",turns:4},
    Q:{name:"square",turns:4}, P:{name:"plus",turns:4}, F:{name:"four dots",turns:4}
  };
  // One cube for every board: moon down, star up at the start.
  const CUBE={bottom:"M",top:"S",north:"O",south:"Q",east:"P",west:"F"};
  function holes(cube) { // die number -> hole id
    return [null,cube.top,cube.south,cube.east,cube.west,cube.north,cube.bottom];
  }

  // ---- compiled board: which frames sit flat on each cell -------------------
  // masks[c] has bit f set when frame f seats there.
  function compile(board) {
    const {cols,rows,cells,start}=board, face=holes(board.cube||CUBE);
    if (cells.length!==rows || cells.some(r=>r.length!==cols)) throw Error("Board size does not match its rows.");
    const masks=new Int32Array(cols*rows), full=(1<<24)-1;
    let star=-1;
    const from=start.x+cols*start.y;
    for (let y=0;y<rows;y++) for (let x=0;x<cols;x++) {
      const id=cells[rows-1-y][x], at=x+cols*y;
      if (id===".") {masks[at]=full; continue;}
      if (id==="#") continue;
      if (!face.includes(id)) throw Error("No hole for peg "+id+".");
      if (id==="S") {if (star>=0) throw Error("Only one star."); star=at;}
      // yaws is for the experiment only: a peg that must point one way.
      const one=(board.yaws && board.yaws[at]);
      for (let f=0;f<24;f++) if (face[DOWN[f]]===id) {
        const alone=SHAPES[id].turns===1;
        if (alone ? (at===from?f===0:false) : one===undefined || one===f) masks[at]|=1<<f;
      }
    }
    if (star<0) throw Error("The board needs a star peg.");
    if (!(masks[from]&1)) throw Error("The cube does not sit flat on the start cell.");
    return {cols,rows,masks,from,star};
  }
  function neighbours(cols,rows) {
    const to=new Int16Array(cols*rows*4).fill(-1);
    for (let y=0;y<rows;y++) for (let x=0;x<cols;x++) for (let d=0;d<4;d++) {
      const u=x+DX[d], v=y+DY[d];
      if (u>=0 && v>=0 && u<cols && v<rows) to[(x+cols*y)*4+d]=u+cols*v;
    }
    return to;
  }

  // Exact breadth-first search over (cell, frame). The star ends play, so no
  // route passes through it. Every state is a cell number times 24 plus frame.
  function explore(b,to=neighbours(b.cols,b.rows),buf=buffers(b.cols*b.rows)) {
    const {masks,star}=b, {dist,ways,prev,queue}=buf;
    dist.fill(-1);
    let n=1, best=-1, routes=0, last=-1;
    const s=b.from*24;
    queue[0]=s; dist[s]=0; ways[s]=1; prev[s]=-1;
    for (let i=0;i<n;i++) {
      const u=queue[i], c=(u/24)|0, f=u-c*24;
      if (c===star) {
        if (best<0) {best=dist[u]; last=u;}
        if (dist[u]===best) routes+=ways[u];
        continue;
      }
      for (let d=0;d<4;d++) {
        const k=to[c*4+d]; if (k<0) continue;
        const g=TIP[f][d]; if (!(masks[k]>>g&1)) continue;
        const v=k*24+g;
        if (dist[v]<0) {dist[v]=dist[u]+1; ways[v]=0; prev[v]=u; queue[n++]=v;}
        if (dist[v]===dist[u]+1) ways[v]+=ways[u];
      }
    }
    return {n,best,routes,last};
  }
  function buffers(cells) {
    const k=cells*24;
    return {dist:new Int16Array(k),ways:new Float64Array(k),prev:new Int32Array(k),
      queue:new Int32Array(k),mark:new Int32Array(k),stack:new Int32Array(k),degree:new Int8Array(k)};
  }

  // What the annealer looks at. Cheap enough for several hundred thousand boards a minute.
  function sketch(b,to,buf) {
    const e=explore(b,to,buf), {masks,star}=b, {dist,prev,queue,mark,stack,degree}=buf;
    if (e.best<0) return {best:-1,n:e.n};
    let dead=0, edges=0, wrong=0, wrongSoon=0, first=99, states=0, cells=0, seen=0;
    for (let i=0;i<e.n;i++) {
      const u=queue[i], c=(u/24)|0, f=u-c*24;
      mark[u]=0;
      if (!(seen>>c&1) ) {seen|=1<<c; cells++;}
      if (c===star) continue;
      states++;
      let k=0;
      for (let d=0;d<4;d++) {
        const q=to[c*4+d]; if (q<0) continue;
        const fits=masks[q]>>TIP[f][d]&1;
        if (fits) k++;
        else if (q===star) {wrong++; if (dist[u]<e.best) wrongSoon++; if (dist[u]<first) first=dist[u];}
        if (fits && q!==star) edges++;
      }
      degree[u]=k;
      if (k===1) dead++;
    }
    // The route, then the size of every region hanging off it.
    const route=[];
    for (let u=e.last;u>=0;u=prev[u]) {route.push(u); mark[u]=-1;}
    route.reverse();
    const size=[0]; let choices=0, forced=0, run=0, away=0, lures=0;
    const sx=star%b.cols, sy=(star/b.cols)|0;
    const far=c=>Math.abs(c%b.cols-sx)+Math.abs(((c/b.cols)|0)-sy);
    let opening=0;
    for (let i=0;i<route.length-1;i++) {
      const u=route[i], c=(u/24)|0, f=u-c*24; let real=0;
      for (let d=0;d<4;d++) {
        const q=to[c*4+d]; if (q<0 || q===star) continue;
        const g=TIP[f][d]; if (!(masks[q]>>g&1)) continue;
        const v=q*24+g;
        if (mark[v]<0) continue;
        if (!mark[v]) { // flood the off-route region once
          const id=size.length; let top=1, m=0; stack[0]=v; mark[v]=id;
          while (top) {
            const w=stack[--top], wc=(w/24)|0, wf=w-wc*24; m++;
            for (let h=0;h<4;h++) {
              const t=to[wc*4+h]; if (t<0 || t===star) continue;
              const r=TIP[wf][h]; if (!(masks[t]>>r&1)) continue;
              const z=t*24+r; if (mark[z]) continue;
              mark[z]=id; stack[top++]=z;
            }
          }
          size.push(m);
        }
        if (size[mark[v]]>=3) {real++; if (far(q)<far(c)) lures++;}
      }
      if (i===0) opening=real+1;
      if (real) {choices++; run=0;} else if (++run>forced) forced=run;
      const next=(route[i+1]/24)|0;
      if (far(next)>far(c)) away++;
    }
    return {best:e.best,routes:e.routes,n:e.n,states,cells,dead,loops:edges/2-states+1,wrong,wrongSoon,
      first,choices,forced,away,lures,opening,route};
  }

  // ---- generator ------------------------------------------------------------
  function random(seed) {
    let a=(seed>>>0)^0x9e3779b9;
    const next=()=>{
      a=(a+0x6d2b79f5)|0;
      let t=Math.imul(a^a>>>15,1|a);
      t=t+Math.imul(t^t>>>7,61|t)^t;
      return (t^t>>>14)>>>0;
    };
    for (let i=0;i<4;i++) next();
    return n=>next()%n;
  }
  // One bag of 23 seats plus the moon and the star fills every board, so all
  // challenges are layouts of the same 25 tiles: 8 blanks and 15 shaped pegs.
  const BAG="........OOOOQQQQPPPPFFF";
  // Same board size, same cube, same number of blank seats at every level. Only
  // the exact length of the shortest solution sets the level, so the order
  // Easy < Medium < Hard < Expert holds for every seed.
  const LEVELS=[
    {name:"Easy",rolls:8,blanks:8,forced:2},
    {name:"Medium",rolls:14,blanks:8,forced:2},
    {name:"Hard",rolls:20,blanks:8,forced:3},
    {name:"Expert",rolls:28,blanks:8,forced:4}
  ];
  // Higher is better. A board missing its level's length or route count is
  // never accepted, however good the rest is.
  function grade(q,goal) {
    if (q.best<0) return -2000+q.n;
    const cap=(v,m)=>v<m?v:m;
    let s=-60*Math.abs(q.best-goal.rolls);
    s-=40*(cap(q.routes,6)-1);
    s+=20*cap(q.choices/q.best,.6)/.6*5;
    s-=12*Math.max(0,q.forced-2)+(goal.forced?25*Math.max(0,q.forced-goal.forced):0);
    s+=6*cap(q.wrong,8)+6*cap(q.wrongSoon,4);
    s+=3*cap(q.dead,8)+6*cap(q.loops,6);
    s+=4*cap(q.away,q.best*.4)+5*cap(q.lures,6);
    s+=14*q.cells+cap(q.states,90)*.5;
    s-=q.opening<2?60:0;
    s-=8*Math.max(0,q.first-goal.rolls/2);
    if (q.first>=q.best-1) s-=50;
    return s;
  }
  function anneal(rand,goal,opt={}) {
    const cols=opt.cols||5, rows=opt.rows||5, N=cols*rows, kinds=opt.kinds||"OQPF";
    const face=holes(CUBE), full=(1<<24)-1, to=neighbours(cols,rows), buf=buffers(N);
    const accept={".":full};
    for (const id of "SOQPF") {let m=0; for (let f=0;f<24;f++) if (face[DOWN[f]]===id) m|=1<<f; accept[id]=m;}
    const pegs=new Array(N), yaw=new Array(N).fill(0), frames={};
    for (const id of "OQPF") frames[id]=FRAMES.map((_,f)=>f).filter(f=>face[DOWN[f]]===id);
    const gap=opt.gap||4, span=(a,b)=>Math.abs(a%cols-b%cols)+Math.abs(((a/cols)|0)-((b/cols)|0));
    let from,star;
    do {from=rand(N); star=rand(N);} while (span(from,star)<gap);
    for (let i=0;i<N;i++) {pegs[i]=kinds[rand(kinds.length)]; yaw[i]=rand(4);}
    pegs[from]="M"; pegs[star]="S";
    if (opt.bag) { // deal one fixed bag of pegs over the free cells
      const deck=[...opt.bag];
      for (let i=0;i<N;i++) if (i!==from && i!==star) pegs[i]=deck.splice(rand(deck.length),1)[0];
    } else for (let k=opt.blanks??goal.blanks;k>0;) {const i=rand(N); if (i!==from && i!==star && pegs[i]!==".") {pegs[i]="."; k--;}}
    const masks=new Int32Array(N), b={cols,rows,masks,from,star};
    const turned=i=>opt.yaw && "OQPF".includes(pegs[i]) && (opt.yaw===true || opt.yaw.includes(pegs[i]));
    const set=i=>{
      masks[i]=pegs[i]==="M"?1:turned(i)?1<<frames[pegs[i]][yaw[i]]:accept[pegs[i]];
    };
    const reset=()=>{for (let i=0;i<N;i++) {set(i); if (pegs[i]==="M") b.from=i; if (pegs[i]==="S") b.star=i;}};
    reset();
    const judge=()=>grade(sketch(b,to,buf),goal);
    let now=judge(), best=now, keep=pegs.slice(), keepYaw=yaw.slice();
    const steps=opt.steps||30000, heat=opt.heat||40;
    for (let t=0;t<steps;t++) {
      const i=rand(N), j=rand(N), pi=pegs[i], pj=pegs[j], yi=yaw[i], yj=yaw[j];
      const fixed=opt.bag||pi==="M"||pi==="S"||pi===".";
      if (!fixed && rand(3)) {
        if (opt.yaw && rand(2)) yaw[i]=rand(4); else pegs[i]=kinds[rand(kinds.length)];
        if (pegs[i]===pi && yaw[i]===yi) continue;
      } else {
        if (pi===pj) continue;
        pegs[i]=pj; pegs[j]=pi; yaw[i]=yj; yaw[j]=yi;
        if (pi==="M"||pi==="S"||pj==="M"||pj==="S") {
          const a=pegs.indexOf("M"), z=pegs.indexOf("S");
          if (span(a,z)<gap) {pegs[i]=pi; pegs[j]=pj; yaw[i]=yi; yaw[j]=yj; continue;}
        }
      }
      reset();
      const s=judge();
      // Threshold accepting: integers and plain arithmetic only, so that every
      // browser follows the same path from the same seed.
      const slack=heat*(1-t/steps)*(rand(1000)/1000);
      if (s>=now-slack) {now=s; if (s>best) {best=s; keep=pegs.slice(); keepYaw=yaw.slice();}}
      else {pegs[i]=pi; pegs[j]=pj; yaw[i]=yi; yaw[j]=yj;}
    }
    for (let i=0;i<N;i++) {pegs[i]=keep[i]; yaw[i]=keepYaw[i];}
    reset();
    const board={cols,rows,cells:Array.from({length:rows},(_,r)=>pegs.slice((rows-1-r)*cols,(rows-r)*cols).join("")),
      cube:{...CUBE},start:{x:b.from%cols,y:(b.from/cols)|0}};
    if (opt.yaw) {board.yaws={}; for (let i=0;i<N;i++) if (turned(i)) board.yaws[i]=frames[pegs[i]][yaw[i]];}
    return {board,score:best,sketch:sketch(b,to,buf)};
  }

  // ---- exact solver and measures for one board ------------------------------
  function solve(board) {
    const b=compile(board), buf=buffers(b.cols*b.rows), e=explore(b,neighbours(b.cols,b.rows),buf);
    if (e.best<0) return null;
    const path=[], at=[];
    for (let u=e.last;u>=0;u=buf.prev[u]) at.push(u);
    at.reverse();
    for (let i=1;i<at.length;i++) {
      const f=at[i-1]%24, c=(at[i-1]/24)|0, k=(at[i]/24)|0;
      path.push([...DIR].find((_,d)=>TIP[f][d]===at[i]%24 && c%b.cols+DX[d]===k%b.cols && ((c/b.cols)|0)+DY[d]===((k/b.cols)|0)));
    }
    return {rolls:e.best,routes:e.routes,path,states:at};
  }
  // For a player: where the cube is, what is down, and which tips seat flat.
  function begin(board) {return {x:board.start.x,y:board.start.y,face:HOME.slice()};}
  function attempt(board,state,d) { // returns {next, fits, peg, hole}
    const i=DIR.indexOf(d), x=state.x+DX[i], y=state.y+DY[i];
    const peg=board.cells[board.rows-1-y]?.[x];
    if (peg===undefined || peg==="#") return null;
    const face=tip(state.face,d), b=compile(board);
    return {next:{x,y,face},peg,hole:holes(board.cube)[7-face[2]],
      fits:!!(b.masks[x+board.cols*y]>>KEY.get(face.join())&1)};
  }

  // Everything reported about a board, from the full state graph.
  function measure(board) {
    const b=compile(board), N=b.cols*b.rows, to=neighbours(b.cols,b.rows), buf=buffers(N);
    const q=sketch(b,to,buf);
    if (q.best<0) return null;
    const order=Array.from(buf.queue.subarray(0,q.n)), index=new Map(order.map((u,i)=>[u,i]));
    const cell=u=>(u/24)|0;
    const moves=order.map(u=>{
      const c=cell(u), f=u%24, m=[];
      if (c!==b.star) for (let d=0;d<4;d++) {
        const k=to[c*4+d]; if (k>=0 && b.masks[k]>>TIP[f][d]&1) m.push(index.get(k*24+TIP[f][d]));
      }
      return m;
    });
    // Invariant from rolling_mission.md: frame parity = cell colour change, so
    // at most half of the 24 frames occur on any cell.
    const colour=c=>(c%b.cols+((c/b.cols)|0))&1, count=new Array(N).fill(0);
    for (const u of order) {
      count[cell(u)]++;
      if ((SIGN[u%24]^SIGN[0])!==(colour(cell(u))^colour(b.from))) throw Error("Parity of rolls broken.");
    }
    if (Math.max(...count)>12) throw Error("More than half the frames on one cell.");
    // Can every position still win? Search backwards from the wins.
    const back=order.map(()=>[]), dist=order.map(()=>-1), queue=[];
    moves.forEach((m,i)=>m.forEach(j=>back[j].push(i)));
    order.forEach((u,i)=>{if (cell(u)===b.star) {dist[i]=0; queue.push(i);}});
    for (const i of queue) for (const j of back[i]) if (dist[j]<0) {dist[j]=dist[i]+1; queue.push(j);}
    const stuck=dist.filter(d=>d<0).length;
    // A curious player who heads for the star but prefers positions not yet
    // seen. Then a player who tips at random: exact expected rolls.
    const sx=b.star%b.cols, sy=(b.star/b.cols)|0;
    const far=i=>Math.abs(cell(order[i])%b.cols-sx)+Math.abs(((cell(order[i])/b.cols)|0)-sy);
    const visits=order.map(()=>0); let at=0, greedy=0;
    while (cell(order[at])!==b.star && greedy<99999) {
      visits[at]++;
      at=moves[at].slice().sort((i,j)=>visits[i]-visits[j]||far(i)-far(j)||i-j)[0];
      greedy++;
    }
    const n=order.length, A=order.map((u,i)=>{
      const r=new Float64Array(n+1); r[i]=1;
      if (cell(u)!==b.star) {r[n]=1; for (const j of moves[i]) r[j]-=1/moves[i].length;}
      return r;
    });
    for (let i=n-1;i>=0;i--) { // the matrix is weakly dominant: no pivoting needed
      for (let r=0;r<i;r++) if (A[r][i]) {const k=A[r][i]/A[i][i]; for (let c=0;c<=n;c++) A[r][c]-=k*A[i][c];}
    }
    const branch=q.route.slice(0,-1).map(u=>moves[index.get(u)].length);
    const star=order.filter(u=>cell(u)===b.star).length;
    return {rolls:q.best,routes:q.routes,states:q.states,winStates:star,stuck,cellsUsed:q.cells,
      branching:+(branch.reduce((a,c)=>a+c)/branch.length).toFixed(2),branch:branch.join(""),
      choices:q.choices,lures:q.lures,longestForced:q.forced,awayRolls:q.away,firstChoices:q.opening,
      deadEnds:q.dead,loops:q.loops,wrongAtStar:q.wrong,wrongAtStarBeforeWin:q.wrongSoon,firstRefusal:q.first,
      closerThanWin:dist.length?order.filter((u,i)=>buf.dist[u]<q.best).length:0,
      greedy,greedyRatio:+(greedy/q.best).toFixed(1),random:Math.round(A[0][n]/A[0][0]),
      randomRatio:+(A[0][n]/A[0][0]/q.best).toFixed(1)};
  }

  // A board is released only if it meets all of these.
  function flaws(board,level) {
    const g=LEVELS[level], q=sketch(compile(board),neighbours(board.cols,board.rows),buffers(board.cols*board.rows));
    const all=board.cells.join(""), bad=[];
    if (q.best!==g.rolls) bad.push("length "+q.best);
    if (q.routes!==1) bad.push(q.routes+" shortest routes");
    if (q.best<0) return bad;
    if (q.opening<2) bad.push("no choice on the first roll");
    if (!(q.first<q.best-1)) bad.push("star does not refuse early");
    if (q.forced>g.forced) bad.push("corridor of "+q.forced);
    if (q.cells<board.cols*board.rows) bad.push("a cell is never used");
    if ([...all].sort().join("")!==[...BAG+"MS"].sort().join("")) bad.push("not the standard bag of pegs");
    return bad;
  }
  // Deterministic: the same level and seed give the same board everywhere.
  function generate(level,seed,opt={}) {
    const goal=LEVELS[level];
    if (!goal) throw Error("Choose level 0 to 3.");
    if (!Number.isInteger(seed) || seed<0) throw Error("The seed is a whole number, zero or more.");
    const rand=random(Math.imul(seed,2654435761)+level*7919);
    let best=null, tries=0;
    const want=opt.boards||3;
    for (let good=0;good<want && tries<(opt.tries||40);tries++) {
      const r=anneal(rand,goal,{steps:opt.steps||100000,heat:200,bag:BAG});
      if (flaws(r.board,level).length) continue;
      good++;
      if (!best || r.score>best.score) best=r;
    }
    if (!best) throw Error("No board met the level. Try another seed.");
    const s=solve(best.board);
    return {id:goal.name.toLowerCase()+"-"+seed,level,name:goal.name,seed,...best.board,
      star:{x:star(best.board)[0],y:star(best.board)[1]},solution:s.path.join(""),measure:measure(best.board),tries};
  }
  function star(board) {
    for (let r=0;r<board.rows;r++) {const x=board.cells[r].indexOf("S"); if (x>=0) return [x,board.rows-1-r];}
  }

  const api={HOME,DIR,FRAMES,TIP,SIGN,DOWN,SHAPES,CUBE,BAG,LEVELS,tip,prove,holes,compile,neighbours,buffers,
    explore,sketch,solve,begin,attempt,measure,grade,flaws,anneal,generate,random};
  (typeof window!=="undefined"?window:globalThis).KeyedCube=api;
  if (typeof module!=="undefined" && module.exports) module.exports=api;
})();
