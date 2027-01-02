// A moving square and two kinds of domino moves. See guides/dot.md.
(() => {
  "use strict";
  const valid=(n,x,y)=>Number.isInteger(x) && Number.isInteger(y) && x>=1 && x<=n && y>=1 && y<=n;
  const index=(n,x,y)=>(y-1)*n+x-1;

  // All public coordinates are 1-based, from the upper left.
  function flip(board,n,x,y) {
    if (board.length!==n*n || !valid(n-1,x,y)) return null;
    const j=index(n,x,y), pair=board.slice(j,j+2)+board.slice(j+n,j+n+2);
    const next=pair==="HhHh"?"VVvv":pair==="VVvv"?"HhHh":null;
    if (!next) return null;
    return board.slice(0,j)+next.slice(0,2)+board.slice(j+2,j+n)+next.slice(2)+board.slice(j+n+2);
  }

  // A swap moves the square two cells. The domino slides lengthwise by
  // one cell in the opposite direction. Only these three cells change.
  function swap(board,n,x,y,toX,toY) {
    if (board.length!==n*n || !valid(n,x,y) || !valid(n,toX,toY) ||
        !((x===toX && Math.abs(toY-y)===2) || (y===toY && Math.abs(toX-x)===2))) return null;
    const a=index(n,x,y), b=index(n,toX,toY), m=(a+b)/2;
    const c=x===toX?"V":"H", tail=c.toLowerCase();
    if (board[a]!=="." || board[m]!==(a<b?c:tail) || board[b]!==(a<b?tail:c)) return null;
    const next=[...board];
    next[a]=a<b?c:tail;
    next[m]=a<b?tail:c;
    next[b]=".";
    return next.join("");
  }
  function apply(board,n,move) {
    if (move?.type==="flip") return flip(board,n,move.x,move.y);
    if (move?.type==="swap") return swap(board,n,move.x,move.y,move.toX,move.toY);
    return null;
  }
  function visit(board,n,accept) {
    for (let y=1;y<n;y++) for (let x=1;x<n;x++) {
      const next=flip(board,n,x,y);
      if (next) accept(next,{type:"flip",x,y});
    }
    const i=board.indexOf("."), x=1+i%n, y=1+Math.floor(i/n);
    for (const [dx,dy] of [[-2,0],[0,-2],[2,0],[0,2]]) {
      const toX=x+dx, toY=y+dy;
      const next=swap(board,n,x,y,toX,toY);
      if (next) accept(next,{type:"swap",x,y,toX,toY});
    }
  }
  function frame(board,n) {
    const legal=[];
    visit(board,n,(_,move)=>legal.push(move));
    return {board,legal};
  }
  function inverse(move) {
    const {type,x,y,toX,toY}=move;
    return type==="flip"?move:{type,x:toX,y:toY,toX:x,toY:y};
  }
  function corner(n) {
    const k=(n-1)/2;
    return Array.from({length:n},(_,y)=>"Hh".repeat(k)+(y===n-1?".":y%2?"v":"V")).join("");
  }

  let graph;
  function exact() {
    if (!graph) {
      const goal=corner(5);
      const queue=[{id:goal,d:0}], seen=new Set([goal]), layers=[];
      for (const node of queue) {
        visit(node.id,5,(id,move)=>{
          if (seen.has(id)) return;
          seen.add(id);
          const prev={id,d:node.d+1,parent:node,move:inverse(move),flip:node.flip || move.type==="flip"};
          queue.push(prev);
          if (id.indexOf(".")!==24) (layers[prev.d]??=[]).push(prev);
        });
      }
      graph={layers,goal,reachable:queue.length};
    }
    return graph;
  }

  function distances(n) {
    if (![5,7,9,11,13].includes(n)) throw Error("Choose an odd board from 5 to 13.");
    const k=(n-1)/2;
    const cap=n===5?exact().layers.length-1:k*k+2*k;
    return Array.from({length:cap},(_,i)=>i+1);
  }

  // A swap moves the dot by two and preserves horizontal counts per row
  // and vertical counts per column. A flip changes two adjacent counts
  // by the same sign. Recover net signed flips across each boundary.
  function lowerBound(start,goal,n) {
    const a=start.indexOf("."), b=goal.indexOf(".");
    const swaps=(Math.abs(a%n-b%n)+Math.abs(Math.floor(a/n)-Math.floor(b/n)))/2;
    function flips(c) {
      let net=0, total=0;
      for (let i=0;i<n;i++) {
        let delta=0;
        for (let j=0;j<n;j++) {
          const t=c==="H"?i*n+j:j*n+i;
          delta+=Number(goal[t]===c)-Number(start[t]===c);
        }
        net=delta-net;
        total+=Math.abs(net);
      }
      if (net) throw Error("Inconsistent domino counts.");
      return total;
    }
    return swaps+Math.max(flips("H"),flips("V"));
  }

  // Reserve the right column and top row for a route around the corner.
  // Each other two-row band starts with its own orientation. The reserve
  // guarantees a witness even if a more varied sampled route gets stuck.
  function stripedGoal(n,rand) {
    const k=(n-1)/2, rows=["Hh".repeat(k)+"V"];
    for (let i=0;i<k;i++) {
      const h=rand(2);
      rows.push((h?"Hh".repeat(k):"V".repeat(2*k))+"v",
        (h?"Hh".repeat(k):"v".repeat(2*k))+(i===k-1?".":"V"));
    }
    return rows.join("");
  }
  function sample(goal,n,d,rand) {
    const signs=[], path=[];
    let id=goal;
    while (path.length<d) {
      const flips=[], swaps=[], near=[];
      const i=id.indexOf("."), dx=i%n+1, dy=Math.floor(i/n)+1;
      visit(id,n,(next,move)=>{
        const {type,x,y,toX,toY}=move;
        if (type==="swap") {
          if (toX<x || toY<y) swaps.push({next,move});
        } else {
          const sign=id[index(n,x,y)];
          if (signs[y] && signs[y]!==sign) return;
          const candidate={next,move,sign};
          flips.push(candidate);
          if (x>=dx-2 && x<=dx+1 && y>=dy-2 && y<=dy+1) near.push(candidate);
        }
      });
      // First move the dot. Include a flip for all lengths above one.
      // Favor nearby turns that can affect the next swap.
      const useSwap=swaps.length && (!path.length || (path.length>1 && (!flips.length || rand(2))));
      const pool=useSwap?swaps:near.length && rand(3)?near:flips;
      if (!pool.length) return null;
      const {next,move,sign}=pool[rand(pool.length)];
      if (sign) signs[move.y]=sign;
      id=next;
      path.push(inverse(move));
    }
    return {start:id,goal,path:path.reverse()};
  }

  function reserve(goal,n,d,rand) {
    const squares=[], route=[];
    for (let y=n;y>1;y-=2) route.push({type:"swap",x:n,y,toX:n,toY:y-2});
    for (let x=n;x>1;x-=2) route.push({type:"swap",x,y:1,toX:x-2,toY:1});
    for (let y=2;y<n;y+=2) for (let x=1;x<n;x+=2) squares.push({type:"flip",x,y});
    let start=goal;
    const path=[];
    while (path.length<d) {
      const useSwap=route.length && (!path.length || (path.length>1 && (!squares.length || rand(2))));
      const move=useSwap?route.shift():squares.splice(rand(squares.length),1)[0];
      start=apply(start,n,move);
      path.push(inverse(move));
    }
    return {start,goal,path:path.reverse()};
  }

  // Rotate a certified route as one unit. Squares use the upper left
  // corner of a 2 × 2 block, swaps use individual cell coordinates.
  function rotate({start,goal,path},n,turns) {
    const cw={H:"V",h:"v",V:"h",v:"H",".":"."};
    const board=id=>Array.from(id,(_,i)=>cw[id[(n-1-i%n)*n+Math.floor(i/n)]]).join("");
    for (let i=0;i<turns;i++) {
      start=board(start);
      goal=board(goal);
      path=path.map(({type,x,y,toX,toY})=>type==="flip"?{type,x:n-y,y:x}:
        {type,x:n+1-y,y:x,toX:n+1-toY,toY:toX});
    }
    return {start,goal,path};
  }

  function challenge(n,level,seed,minimum=2,maximum=80) {
    const cap=distances(n).at(-1);
    if (![0,1,2,3].includes(level)) throw Error("Choose one of the four levels.");
    if (!Number.isInteger(minimum) || !Number.isInteger(maximum) ||
        minimum<1 || minimum>maximum || minimum>cap)
      throw Error("Choose a valid move range from 1 to "+cap+".");
    const rand=PuzzleLab.random(seed), count=Math.min(maximum,cap)-minimum+1;
    const levelCounts=[0,1,2,3].map(i=>{
      if (count<4) return minimum+Math.round(i*(count-1)/3);
      const lo=Math.floor(i*count/4), hi=Math.floor((i+1)*count/4);
      return minimum+lo+rand(hi-lo);
    });
    const score=levelCounts[level], turns=rand(4);
    let route, reachable;
    if (n===5) {
      const graph=exact(), path=[];
      const pool=graph.layers[score].filter(node=>score===1 || node.flip);
      const first=pool[rand(pool.length)];
      for (let node=first;node.parent;node=node.parent) path.push({...node.move});
      route={start:first.id,goal:graph.goal,path};
      reachable=graph.reachable;
    } else {
      const goal=stripedGoal(n,rand);
      route=sample(goal,n,score,rand) || reserve(goal,n,score,rand);
      reachable=route.path.length+1;
    }
    const {start,goal,path}=rotate(route,n,turns);
    const solved=path.reduce((id,move)=>id && apply(id,n,move),start);
    if (solved!==goal || path.length!==score || start.indexOf(".")===goal.indexOf(".") ||
        (n>5 && lowerBound(start,goal,n)!==score))
      throw Error("Could not verify the shortest moving-dot solution.");
    return {start,goal,path,score,levelCounts,reachable};
  }
  globalThis.PuzzleDot={challenge,distances,flip,swap,apply,frame};
})();
