// Notched Quilt, research/puzzles/hand_probe.md. Each local orientation has a
// unique form Z^z R^r C^c, applied right to left. Z is a half turn.
// Store cell bits z first, then shared row bits r and column bits c.
(() => {
  "use strict";
  let cache;
  function board({rows,cols,sweeps}) {
    if (cache && cache.cols===cols && cache.rows===rows && cache.sweeps===sweeps) return cache;
    if (rows!==3 || ![3,4].includes(cols) || !["Neighbors","Single"].includes(sweeps))
      throw Error("Choose three or four columns and a sweep rule.");
    const cells=rows*cols, moves=[], shifts=[];
    const size=1<<(cells+rows+cols);
    for (const axis of ["R","C"]) {
      const n=axis==="R"?rows:cols;
      for (let i=0;i<n;i++) for (const span of [1,2]) {
        if (i+span>n || span===2 && sweeps==="Single") continue;
        const mask=((1<<span)-1)<<i;
        moves.push({axis,mask});
        // R just toggles the row. C passes the outstanding row
        // reflections, adding a half turn at each intersection.
        shifts.push(Array.from({length:8},(_,r)=>{
          if (axis==="R") return mask<<cells;
          let flip=mask<<(cells+rows);
          for (let j=0;j<rows;j++) if (r&(1<<j)) flip|=mask<<(j*cols);
          return flip;
        }));
      }
    }
    return cache={rows,cols,sweeps,cells,moves,shifts,size};
  }
  function notch({cols,rows},state,i) {
    const cells=rows*cols;
    let x=-1,y=2;
    if (state&(1<<(cells+rows+i%cols))) [x,y]=[y,x];
    if (state&(1<<(cells+Math.floor(i/cols)))) y=-y;
    return state&(1<<i)?[-x,-y]:[x,y];
  }
  function validate(b,s) {
    if (!Number.isInteger(s) || s<0 || s>=b.size) throw Error("Invalid notch position.");
  }
  function step(layout,state,move) {
    const b=board(layout);
    validate(b,state);
    const j=b.moves.findIndex(m=>m.axis===move?.axis && m.mask===move.mask);
    if (j<0) throw Error("Choose one allowed sweep.");
    return state^b.shifts[j][(state>>b.cells)&7];
  }
  // Every sweep is its own inverse. A target made of half turns
  // commutes with every move, so one search works for every picture.
  function search(layout) {
    const b=board(layout);
    if (b.depth) return b;
    const {size,shifts,cells}=b;
    const depth=new Int8Array(size).fill(-1), ways=new Float64Array(size);
    const queue=new Int32Array(size);
    ways[0]=1; depth[0]=0;
    let end=1;
    for (let i=0;i<end;i++) {
      const s=queue[i], d=depth[s]+1, r=(s>>cells)&7;
      for (const delta of shifts) {
        const t=s^delta[r];
        if (depth[t]<0) { depth[t]=d; queue[end++]=t; }
        if (depth[t]===d) ways[t]+=ways[s];
      }
    }
    if (end!==size) throw Error("The sweep menu left unreachable positions.");
    const goals=new Map();
    for (let goal=1;goal<1<<cells;goal++) {
      const d=depth[goal];
      if (!goals.has(d)) goals.set(d,[]);
      goals.get(d).push(goal);
    }
    return Object.assign(b,{depth,ways,goals});
  }
  function solve(layout,from=0) {
    const b=search(layout), {goal}=layout;
    validate(b,from);
    if (!Number.isInteger(goal) || goal<0 || goal>=1<<b.cells) throw Error("Invalid quilt target.");
    let s=from^goal;
    const path=[], ways=b.ways[s];
    while (s) {
      const r=(s>>b.cells)&7;
      const j=b.shifts.findIndex(delta=>b.depth[s^delta[r]]===b.depth[s]-1);
      path.push({...b.moves[j]});
      s^=b.shifts[j][r];
    }
    return {path,ways};
  }
  const moves=layout=>board(layout).moves.map(m=>({...m}));
  const distances=layout=>[...search(layout).goals.keys()].sort((a,b)=>a-b);
  const targets=(layout,n)=>search(layout).goals.get(n)?.slice()||[];
  globalThis.QuiltSearch={moves,distances,targets,solve,notch,step};
})();
