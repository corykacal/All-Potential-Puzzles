// Direct notch search for every 3 x 3 and 3 x 4 Quilt picture.
// See research/puzzles/hand_probe.md. This search does not use the sweep formula.
"use strict";
const assert=require("node:assert/strict");
require("./docs/quilt-search.js");
const {solve,step,notch}=QuiltSearch;

function physical({rows,cols,sweeps}) {
  // Each notch starts at (-1,2). Store x>0 and y<0 for every tile,
  // followed by |x|=2 for each column (only column flips swap axes).
  const n=rows*cols, moves=new Map();
  for (const axis of ["R","C"]) {
    const lines=axis==="R"?rows:cols;
    for (let i=0;i<lines;i++) for (const width of [1,2]) {
      if (i+width>lines || width===2 && sweeps==="Single") continue;
      const mask=((1<<width)-1)<<i;
      let cells=0;
      for (let j=0;j<n;j++) {
        const line=axis==="R"?Math.floor(j/cols):j%cols;
        if (line>=i && line<i+width) cells|=1<<j;
      }
      // Rows negate y. Columns exchange x and y. Since the two signs
      // use opposite conventions, swap and complement both sign bits.
      moves.set(axis+mask,axis==="R"?s=>s^(cells<<n):s=>{
        const change=~(s^(s>>n))&cells;
        return s^change^(change<<n)^(mask<<(2*n));
      });
    }
  }
  const capacity=2**(n+rows+cols);
  const depth=new Uint8Array(capacity), counts=new Float64Array(capacity);
  // Iterating a Map visits new insertions in queue order.
  const seen=new Map([[0,0]]), flips=[...moves.values()];
  counts[0]=1;
  for (const [state,i] of seen) for (const flip of flips) {
    const next=flip(state);
    let j=seen.get(next);
    if (j===undefined) {
      j=seen.size;
      seen.set(next,j);
      depth[j]=depth[i]+1;
    }
    if (depth[j]===depth[i]+1) counts[j]+=counts[i];
  }
  assert.equal(seen.size,capacity);
  return {
    moves,
    target:goal=>goal|(goal<<n),
    observe(layout,{board,state}) {
      for (let i=0;i<n;i++) {
        const side=board&(1<<(2*n+i%cols));
        const x=(board&(1<<i)?1:-1)*(side?2:1);
        const y=(board&(1<<(n+i))?-1:1)*(side?1:2);
        assert.deepEqual(notch(layout,state,i),[x,y]);
      }
    },
    check(board,{path,ways}) {
      const i=seen.get(board);
      assert.equal(path.length,depth[i]);
      assert.ok(Number.isSafeInteger(counts[i]));
      assert.equal(ways,counts[i]);
    }
  };
}

// The unrestricted binary rank bound also holds with restricted moves.
function lowerBound(goal,cols) {
  const span=new Set([0]);
  for (let bits=goal;bits;bits>>=cols) {
    const row=bits&((1<<cols)-1);
    for (const v of [...span]) span.add(v^row);
  }
  return 2+2*Math.log2(span.size);
}

function verify(layout) {
  const {cols,sweeps}=layout, {moves,target,check,observe}=physical(layout);
  assert.deepEqual(QuiltSearch.moves(layout).map(m=>m.axis+m.mask).sort(),[...moves.keys()].sort());
  const replay=(path,board=0,state=0)=>{
    for (const move of path) {
      const flip=moves.get(move.axis+move.mask);
      assert.ok(flip,"Sweep unavailable under this rule");
      board=flip(board);
      const next=step(layout,state,move);
      assert.equal(step(layout,next,move),state);
      state=next;
    }
    return {board,state};
  };
  const limit=1<<(layout.rows*cols), groups=new Map();
  for (let goal=1;goal<limit;goal++) {
    layout.goal=goal;
    const solution=solve(layout), {path}=solution;
    check(target(goal),solution);
    if (!groups.has(path.length)) groups.set(path.length,[]);
    groups.get(path.length).push(goal);
    const bound=lowerBound(goal,cols);
    assert.ok(path.length>=bound);
    if (path.length===bound) for (let j=1;j<path.length;j++)
      assert.notEqual(path[j].axis,path[j-1].axis,"Rank-bound scripts alternate axes");
    const end=replay(path);
    assert.equal(end.board,target(goal));
    assert.equal(end.state,goal);
    assert.deepEqual(replay(path.slice().reverse(),end.board,end.state),{board:0,state:0});

    // Resume midway. A half turn commutes with either reflection. Turning
    // the target tiles halfway in every frame takes the goal to the start,
    // so the same BFS gives exact suffix lengths and counts in reverse.
    const mid=replay(path.slice(0,Math.floor(path.length/2)));
    observe(layout,mid);
    const rest=solve(layout,mid.state);
    check(mid.board^target(goal),rest);
    assert.deepEqual(replay(rest.path,mid.board,mid.state),end);
  }

  assert.deepEqual(QuiltSearch.distances(layout),[...groups.keys()].sort((a,b)=>a-b));
  for (const [d,goals] of groups)
    assert.deepEqual(QuiltSearch.targets(layout,d).sort((a,b)=>a-b),goals);
  assert.deepEqual(QuiltSearch.targets(layout,1),[]);
  assert.throws(()=>solve({...layout,goal:limit}));
  assert.throws(()=>solve(layout,-1));
  for (const mask of [0,5,1<<cols,...(sweeps==="Single"?[3]:[])])
    assert.throws(()=>step(layout,0,{axis:"C",mask}));
  if (cols===3) {
    layout.goal=0b100010001;
    const diagonal=solve(layout);
    assert.deepEqual([diagonal.path.length,diagonal.ways],sweeps==="Single"?[12,8376]:[8,16]);
    if (sweeps==="Neighbors") {
      const word=[3,-6,4,-4,6,-3,1,-1].map(m=>({axis:m>0?"R":"C",mask:Math.abs(m)}));
      assert.equal(replay(word).state,layout.goal);
      assert.equal(solve(layout,replay(word.slice(0,2)).state).ways,1);
      [word[1],word[2]]=[word[2],word[1]];
      assert.notEqual(replay(word).board,target(layout.goal));
      layout.goal=0b100001010;
      const swapped=solve(layout);
      assert.deepEqual([swapped.path.length,swapped.ways],[9,288]);
    }
  }
  console.log("Quilt",cols,"columns,",sweeps,limit-1,"pictures, counts, rank bounds, hints and resets passed.");
}
for (const cols of [3,4]) for (const sweeps of ["Single","Neighbors"])
  verify({rows:3,cols,sweeps,start:0,goal:1});
