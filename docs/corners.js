// Ferry with a single vacancy: tile the tray once and move the gap by sliding.
(() => {
  "use strict";
  const G=PuzzleGeometry, {colors,dark,random}=PuzzleLab;
  const labels="ABCDEFGHIJKLMNOPQRSTUVWXYZ";
  const directions=["left","right","up","down"];
  const bounds=n=>({min:[6,9,14,18][n-4],max:Math.min(26,n*n-5)});

  // One reusable set: 9 single squares, 8 doubles, 2 triples and a four.
  // Place longer bars first. The remaining nine cells take the singles.
  function standard(rand,edge) {
    const used=new Uint8Array(36), rows=[];
    used[0]=1;
    function place(i,step,len) {
      for(let j=i;j<i+step*len;j+=step) if(used[j]) return false;
      const row=[];
      for(let j=i;j<i+step*len;j+=step) { used[j]=1; row.push(j); }
      rows.push(row);
      return true;
    }
    // A guaranteed four-slide opening along the two outside edges.
    if(edge) {
      place(1,1,2); place(3,1,3); place(11,6,2); place(23,6,3);
    }
    const lengths=edge?[4,2,2,2,2,2,2]:[4,3,3,2,2,2,2,2,2,2,2];
    for(const len of lengths) {
      let placed=false;
      for(let k=0;k<40 && !placed;k++) {
        const vertical=rand(2), a=rand(7-len), b=rand(6);
        placed=vertical?place(a*6+b,6,len):place(b*6+a,1,len);
      }
      if(!placed) return;
    }
    for(let i=1;i<36;i++) if(!used[i]) rows.push([i]);
    return rows;
  }

  // A guaranteed route follows the top edge and then the right edge.
  // Split these strips and the remaining square to the requested inventory.
  function perimeter(n,count,rand) {
    const rows=[G.range(n-1).map(i=>i+1),G.range(n-1).map(i=>(i+2)*n-1)];
    const horizontal=rand(2);
    for(let j=0;j<n-1;j++) rows.push(G.range(n-1).map(i=>
      horizontal?(j+1)*n+i:(i+1)*n+j));
    for(const row of rows) if(row.length>4) {
      const cut=row.length-4+rand(9-row.length);
      rows.push(row.splice(cut));
    }
    while(rows.length<count) {
      // Always retain at least one horizontal and one vertical bar.
      const candidates=rows.filter((row,i)=>row.length>(i<2?2:1));
      const row=candidates[rand(candidates.length)];
      rows.push(row.splice(1+rand(row.length-1)));
    }
    return rows;
  }

  // Merge adjacent cells only along one axis. Each successful merge removes
  // exactly one tile, preserving a partition into bars of length at most four.
  function partition(n,count,rand) {
    const rows=G.range(n*n).map(i=>[i]), edges=[];
    for(let i=1;i<n*n;i++) {
      if(i%n<n-1) edges.push([i,1]);
      if(i<n*n-n) edges.push([i,n]);
    }
    let left=n*n-1;
    while(left>count && edges.length) {
      const k=rand(edges.length), [i,d]=edges[k];
      edges[k]=edges.at(-1); edges.pop();
      const a=rows[i],b=rows[i+d];
      if(a.at(-1)!==i || b[0]!==i+d || a.length+b.length>4 ||
         (a.length>1 && a[1]-a[0]!==d) || (b.length>1 && b[1]-b[0]!==d)) continue;
      a.push(...b);
      for(const j of b) rows[j]=a;
      left--;
    }
    if(left===count) return rows.filter((row,i)=>i && row[0]===i);
  }

  function encode(rows,n) {
    const board=Array(n*n).fill("0");
    for(const row of rows) {
      const type=String(row.length+(row[1]-row[0]===n?5:0));
      for(const i of row) board[i]=type;
    }
    return board.join("");
  }

  // Read a bar from its end next to the hole. Moving it one square changes
  // only the two end cells. Equal bars are interchangeable, so the type grid
  // suffices for shortest-path search. Retain identities when replaying.
  function solve(board,n,limit=1800) {
    const offsets=[1,-1,n,-n], goal=n*n-1;
    const queue=[{board,gap:0}], seen=new Set([board]);
    for(const node of queue) {
      const {gap,board:s}=node;
      if(gap===goal) {
        const route=[];
        for(let at=node;at.parent;at=at.parent) route.push([at.gap,at.d]);
        return route.reverse();
      }
      if(queue.length>=limit) continue;
      for(let d=0;d<4;d++) {
        const offset=offsets[d], near=gap+offset;
        if(near<0 || near>goal || d<2 && Math.floor(gap/n)!==Math.floor(near/n)) continue;
        const type=s[near], code=Number(type);
        if(code!==1 && (code>4)!==(d>=2)) continue;
        const end=gap+offset*(code>4?code-5:code);
        if(end===node.parent?.gap) continue;
        const next=s.slice(0,gap)+type+s.slice(gap+1);
        const key=next.slice(0,end)+"0"+next.slice(end+1);
        if(seen.has(key)) continue;
        seen.add(key);
        queue.push({board:key,gap:end,d,parent:node});
      }
    }
  }

  let recent;
  function sample({side:n,count},seed) {
    const id=[n,count,seed].join();
    if(recent?.id===id) return recent.options;
    if(!Number.isInteger(n) || n<4 || n>7 || !Number.isInteger(count) ||
       count<bounds(n).min || count>bounds(n).max) throw Error("Adjust the tile count to this board size.");
    const rand=random(seed), options=[], seen=new Set();
    // Dense seven-cell boards can take a detour through the same cells in
    // several arrangements. Try more samples when the first batch lacks one.
    const budget=n===7 && count===26?960:320;
    for(let i=0;i<budget;i++) {
      if(i && i%320===0 && options.some(a=>a.route.length>=32)) break;
      const rows=n===6 && count===20?standard(rand,i<8):
        i<8?perimeter(n,count,rand):partition(n,count,rand);
      if(!rows) continue;
      if(!rows.some(row=>row[1]-row[0]===n) || !rows.some(row=>row[1]-row[0]===1)) continue;
      if(rand(2)) for(const row of rows)
        row.forEach((v,j)=>row[j]=(v%n)*n+Math.floor(v/n));
      rows.sort((a,b)=>a[0]-b[0]);
      const key=encode(rows,n);
      if(seen.has(key)) continue;
      seen.add(key);
      const route=solve(key,n);
      if(route && route.length<=100) options.push({rows,route});
    }
    // Keep the default board and tile count even if a seed produces too
    // few distinct shortest paths. The seed-zero batch is checked in tests.
    if(n===6 && count===20 && seed!==0 && scores(options).length<4)
      options.push(...sample({side:n,count},0));
    recent={id,options};
    return options;
  }
  const scores=pool=>[...new Set(pool.map(a=>a.route.length))].sort((a,b)=>a-b);
  function limits({side}) { return {count:bounds(side)}; }
  function distances(params,level,seed) {
    return scores(sample(params,seed));
  }

  function tray(n,p,floor,rim) {
    // The left start notch and three right finish notches retain a closed
    // wall at the minimum rim height. The orientation is visible by touch.
    const half=n*p/2, y=half-p/2, marks=[-y-p*.27,-y,-y+p*.27];
    function ring(offset) {
      const x=half+offset, points=G.rectangle(2*x,2*x,.25+offset);
      points.splice(points.length/2,0,...[y+2.2,y,y-2.2].map(h=>[-x,h]));
      for(const h of marks) points.push([x,h-1.1],[x,h],[x,h+1.1]);
      return points;
    }
    const outer=ring(2.6),inner=ring(0),top=floor+rim;
    const m=G.loft([outer,0],[outer,top],[inner,top],[inner,floor]);
    for(const v of m.v) if(v[2]>floor && (v[0]<=-half && Math.abs(v[1]-y)<1e-6 ||
        v[0]>=half && marks.some(h=>Math.abs(v[1]-h)<1e-6))) v[2]-=1.2;
    return m;
  }
  function tile(w,h,height) {
    const base=G.rectangle(w,h,1.4);
    return G.bevel(G.loft([base,0],[base,height-.6],[G.rectangle(w-1.2,h-1.2,.8),height],
      // A dish leads the finger to the middle of the tile.
      [G.rectangle(w-4,h-4,2),height],[G.rectangle(w-5,h-5,2),height-1.2]));
  }
  const grid=(s,n)=>G.range(n).map(i=>s.slice(i*n,i*n+n).join("")).join("\n");
  function build(params,level,seed) {
    const {side:n,count,minimum,maximum,pitch:p,gap,depth:h,floor}=params;
    const pool=sample(params,seed).filter(a=>a.route.length>=minimum && a.route.length<=maximum);
    if(!pool.length) throw Error("No solution meets these filters. Broaden the range.");
    // Rank distinct BFS minima, so common short routes cannot dominate.
    // Fewer than four distances under custom bounds necessarily tie.
    const lengths=scores(pool), target=lengths[Math.round(level*(lengths.length-1)/3)];
    const ties=pool.filter(a=>a.route.length===target);
    const {rows,route}=ties[random(seed)(ties.length)];
    const pieces=labels.slice(0,count), cells=Array(n*n).fill(".");
    const parts=[G.part("Tray",tray(n,p,floor,h-2),dark,[0,0,(floor+h-2)/2])];
    const packing=rows.map((row,i)=>{
      const first=row[0], last=row.at(-1), length=row.length;
      const x=first%n,y=Math.floor(first/n),w=last%n-x+1,d=Math.floor(last/n)-y+1;
      parts.push(G.part(pieces[i],tile(w*p-gap,d*p-gap,h),colors[length-1],
        [(x+w/2-n/2)*p,(n/2-y-d/2)*p,floor+h/2]));
      for(const j of row) cells[j]=pieces[i];
      return row.reduce((mask,j)=>mask+2**j,0);
    });
    const startText="Put the single notch at the top left. Arrange the tiles as shown, leaving just that corner empty.";
    const winText="Move the empty square to the bottom right at the three notches. Any arrangement of the other tiles wins.";
    const start=grid(cells,n), path=[], walkthrough=[{caption:startText,parts}];
    let hole=0;
    for(const [end,d] of route) {
      const name=cells[end], i=pieces.indexOf(name)+1;
      const next=walkthrough.at(-1).parts.slice(), moving=next[i], center=moving.center.slice();
      center[0]+=p*[-1,1,0,0][d]; center[1]+=p*[0,0,1,-1][d];
      next[i]={...moving,center};
      cells[hole]=name; cells[end]="."; hole=end;
      path.push([name,directions[d]]);
      const caption="Slide "+name+" "+directions[d]+" one square. "+
        (hole===n*n-1?"Solved! The gap is at the three notches.":
          "The gap is now in row "+(Math.floor(hole/n)+1)+", column "+(hole%n+1)+".");
      walkthrough.push({caption,parts:next});
    }
    return {parts,layout:{form:"corners",side:n,packing,pieces,start:1,goal:2**(n*n-1)},
      path,walkthrough,startText,winText,metric:[path.length,"slides"],secondary:[count,"tiles"],
      difficulty:{value:path.length,unit:"slides",metric:"Shortest solution"},
      rules:startText+" Slide one tile one square into the gap. Bars move along their length. A square can slide in any direction along the grid. No turning, lifting or diagonal moves. "+winText,
      diagrams:[start,grid(cells,n)],
      print:"Print flat with the tray open side up. The single notch marks the start and three notches mark the finish. Each grid square is "+p+" mm wide. Tiles of the same length are interchangeable."+
        (n===6 && count===20?" Reuse 9 singles, 8 doubles, 2 triples and one four-cell bar across all seeds and levels.":""),
      solution:"Start with the top-left square empty. Each move is one square.\n\n"+path.map(step=>step.join(" ")).join(", ")+".\n\n"+winText};
  }
  globalThis.PuzzleCorners={
    title:"Ferry",subtitle:"Move the gap",limits,distances,build,
    generationFields:[["side","Board side (cells)",4,7],["count","Movable tiles",6,26],
      ["minimum","Minimum slides",2,100],["maximum","Maximum slides",2,100]],
    printFields:[["pitch","Cell width (mm)",12,30,.5],["gap","Piece gap (mm)",.2,1,.05],
      ["depth","Piece height (mm)",5,14,.5],["floor","Tray floor (mm)",1.6,4,.2]],
    defaults:(level,size)=>({side:6,count:20,minimum:2,maximum:100,
      pitch:[14,18,23][size],gap:.5,depth:8,floor:2.4})
  };
})();
