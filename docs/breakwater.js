// research/breakwater.md and barrier_census.md — directed domino flips.
(() => {
  "use strict";
  const {engines,choose,random,colors,dark}=PuzzleLab, G=PuzzleGeometry;
  const reference="AABBCDDEECFF.GGHHIIJKKLLJ";
  const sides=[5,7,9,11,13];
  const label=i=>"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789αβγδεζηθικλμνξοπρστυφχ"[i];

  // State characters Hh and Vv are the two ends of a domino in reading order.
  function encode(labels,n) {
    return Array.from(labels,(c,i)=>c==="."?".":labels[i-n]===c?"v":labels[i+n]===c?"V":
      labels[i+1]===c?"H":"h").join("");
  }
  function diagram(state,n) {
    const labels=[];
    let next=0;
    for (const [i,c] of [...state].entries()) {
      labels[i]=c==="."?".":c==="h"?labels[i-1]:c==="v"?labels[i-n]:label(next++);
    }
    return G.range(n).map(i=>labels.slice(i*n,i*n+n).join("")).join("\n");
  }

  // A flip changes only the pair. The frame lists which flips also obey
  // the escape rule. All public coordinates start at (1, 1) in the top left.
  function flip(board,n,x,y) {
    if (!Number.isInteger(x) || !Number.isInteger(y) ||
        x<1 || y<1 || x>=n || y>=n || board.length!==n*n) return null;
    const j=(y-1)*n+x-1;
    const pair=board.slice(j,j+2)+board.slice(j+n,j+n+2);
    const rotated=pair==="HhHh"?"VVvv":pair==="VVvv"?"HhHh":null;
    if (!rotated) return null;
    return board.slice(0,j)+rotated.slice(0,2)+board.slice(j+2,j+n)+
      rotated.slice(2)+board.slice(j+n+2);
  }

  // In half-pitch units the small exclusion radius is 1.8. Each exit
  // requires one of two strips of four cells across, extending to the rim.
  function stripsFor(n) {
    const k=(n-1)/2, strips=[];
    for (let side=0;side<4;side++) for (const offset of [-2,-1]) {
      const strip=[];
      for (let y=0;y<k;y++) for (const x of [k+offset,k+offset+2]) {
        const row=side<2?y:n-1-y;
        strip.push(side%2?[x*n+row,"V"]:[row*n+x,"H"]);
      }
      strips.push(strip);
    }
    return strips;
  }
  const stripsBySide=new Map(sides.map(n=>[n,stripsFor(n)]));
  function exitsOf(id,n) {
    const strips=stripsBySide.get(n);
    let mask=0;
    for (let i=0;i<strips.length;i++) {
      if (strips[i].every(([j,c])=>id[j]===c)) mask|=1<<(i>>1);
    }
    return mask;
  }
  function touches(x,y,n) {
    return (y===1?1:0)|(x===1?2:0)|(y===n-1?4:0)|(x===n-1?8:0);
  }
  function graph(n) {
    const k=(n-1)/2, strips=stripsBySide.get(n);
    const exits=new Map();
    // Force one strip before covering the remaining cells. Merge duplicates
    // by side, in north, west, south, east order.
    strips.forEach((strip,i)=>{
      const board=Array(n*n).fill("");
      board[k*n+k]=".";
      for (const [j,c] of strip) {
        board[j]=c;
        board[j+(c==="V"?n:1)]=c.toLowerCase();
      }
      function fill(start) {
        const j=board.indexOf("",start);
        if (j<0) {
          const id=board.join("");
          exits.set(id,(exits.get(id)||0)|(1<<(i>>1)));
          return;
        }
        for (const step of [1,n]) {
          if (step===1 && j%n===n-1 || board[j+step]!=="") continue;
          board[j]=step===1?"H":"V";
          board[j+step]=board[j].toLowerCase();
          fill(j+1);
          board[j]=board[j+step]="";
        }
      }
      fill(0);
    });
    const links=new Map();
    for (const [id,open] of exits) {
      const list=[];
      for (let y=0;y<n-1;y++) for (let x=0;x<n-1;x++) {
        const to=flip(id,n,x+1,y+1);
        if (!exits.has(to)) continue;
        list.push({to,move:[x+1,y+1],blocked:!!(touches(x+1,y+1,n)&open)});
      }
      links.set(id,list);
    }
    const starts=[...exits.keys()].filter(id=>exits.get(id)&(exits.get(id)-1));
    return {links,starts,exits};
  }
  const cache=new Map();
  function boardGraph(n) {
    if (n!==5 && n!==7) throw Error("Choose a 5 × 5 or 7 × 7 board.");
    if (!cache.has(n)) cache.set(n,graph(n));
    return cache.get(n);
  }
  // Compute legal moves directly, without expanding the full graph or
  // restricting the player's moves to the generator's sampled states.
  function frame(board,n,protectedSides=true) {
    if (!sides.includes(n)) throw Error("Choose an odd board size from 5 to 13.");
    const mask=exitsOf(board,n);
    const open=["north","west","south","east"].filter((_,i)=>mask&(1<<i));
    const legal=[];
    if (mask) for (let y=1;y<n;y++) for (let x=1;x<n;x++) {
      if (protectedSides && (touches(x,y,n)&mask)) continue;
      const to=flip(board,n,x,y);
      if (to && exitsOf(to,n)) legal.push([x,y]);
    }
    return {board,open,legal};
  }
  function lesson({n,start},path,protectedSides=true) {
    const frames=[frame(start,n,protectedSides)];
    for (const [x,y] of path) {
      const prev=frames[frames.length-1];
      if (!prev.legal.some(([a,b])=>a===x && b===y)) throw Error("That flip is unavailable.");
      frames.push(frame(flip(prev.board,n,x,y),n,protectedSides));
    }
    return frames;
  }
  // Each pose shows the board after the pair is reseated and the small
  // puck returned to center. Keep both domino identities through each turn.
  function walkthrough(layout,path,guard,pitch,parts) {
    const {n}=layout;
    const frames=lesson(layout,path,guard);
    return frames.map(({board,open},i)=>{
      const exits="The small puck can escape "+open.join(" or ")+".";
      if (!i) return {parts,caption:"Start here. Count columns and rows from the top left. "+exits};
      const [x,y]=path[i-1];
      const cx=(x-n/2)*pitch, cy=(n/2-y)*pitch;
      const horizontal=board[(y-1)*n+x-1]==="H";
      const direction=horizontal?"vertical to horizontal":"horizontal to vertical";
      // Rotate the two centers clockwise about the middle of this 2 × 2 square.
      parts=parts.map(part=>{
        if (!part.name.startsWith("Domino ")) return part;
        const [a,b,z]=part.center;
        const dx=a-cx, dy=b-cy;
        if (Math.abs(dx)>pitch/2 || Math.abs(dy)>pitch/2) return part;
        return {...part,center:[cx+dy,cy-dx,z],rotate:horizontal?0:Math.PI/2,
          color:colors[horizontal?1:2]};
      });
      return {parts,caption:"At column "+x+", row "+y+", turn the pair from "+direction+". "+exits};
    });
  }
  // Larger boards have millions to billions of valid positions. Make a
  // double-exit tiling directly. Each half has horizontal rows and one
  // column of verticals. For odd k the verticals end on opposite sides of
  // the center row. Mirror or transpose this start using the seed.
  function seedBoard(n,pose) {
    const board=Array(n*n).fill(""), k=(n-1)/2;
    board[k*n+k]=".";
    function point(x,y) {
      if (pose&1) x=n-1-x;
      return pose&2 ? x*n+y : y*n+x;
    }
    function put(x,y,vertical=false) {
      const i=point(x,y), j=vertical?point(x,y+1):point(x+1,y);
      const c=Math.abs(i-j)===1?"H":"V";
      board[Math.min(i,j)]=c;
      board[Math.max(i,j)]=c.toLowerCase();
    }
    for (let y=0;y<k;y++) {
      for (let x=0;x<n-1;x+=2) {
        put(x+k%2,y);
        put(x,n-1-y);
      }
      if (y%2===0) {
        put(k%2?0:n-1,y,true);
        put(n-1,n-2-y,true);
      }
    }
    for (let x=k%2;x<k;x+=2) {
      put(x,k);
      put(n-2-x,k);
    }
    return board.join("");
  }
  // In each column boundary, let h[y] indicate a horizontal domino across
  // it in row y. A flip changes h in two adjacent rows by +1 or -1.
  // Thus delta h[y] = net[y-1] + net[y] fixes the signed number of flips
  // of every square, starting with zero above the board. Any legal route
  // needs at least the sum of absolute net counts, even with free edges.
  function flipBound(start,goal,n) {
    let bound=0;
    for (let x=0;x<n-1;x++) {
      let net=0;
      for (let i=x;i<n*n;i+=n) {
        net=Number(goal[i]==="H")-Number(start[i]==="H")-net;
        bound+=Math.abs(net);
      }
      if (net) throw Error("Inconsistent bottom boundary.");
    }
    return bound;
  }
  // Give each square one fixed flip direction in a checkerboard pattern.
  // This prevents cancellation in flipBound. Reverse the pattern first to
  // prepare a start with room for longer solutions, keeping both exits.
  function forward(id,n,x,y,phase) {
    return (id[(y-1)*n+x-1]==="H")===(((x+y)&1)===phase);
  }
  function prepare(n,pose,phase) {
    let id=seedBoard(n,pose), changed;
    const mask=exitsOf(id,n);
    do {
      changed=false;
      for (let y=1;y<n;y++) for (let x=1;x<n;x++) {
        if (forward(id,n,x,y,phase)) continue;
        const to=flip(id,n,x,y);
        if (to && exitsOf(to,n)===mask) {
          id=to;
          changed=true;
        }
      }
    } while (changed);
    return {id,mask,d:0};
  }
  function matchesExits(mask,wanted) {
    return wanted==="Any" || wanted===(mask&(mask-1)?"Two":"One");
  }
  function sample(n,guard,minimum,maximum,targetExits,level,seed) {
    const rand=random(seed), offset=rand(8);
    for (let attempt=0;attempt<8;attempt++) {
      const mode=(offset+attempt)%8, phase=mode>>2;
      const start=prepare(n,mode&3,phase);
      let frontier=[start], sampled=1;
      const options=[];
      // Bounded breadth-first sampling. Keep a reservoir of three boards
      // per exit count at each distance, for at most 1 + 6 * 80 states.
      for (let d=1;d<=maximum && frontier.length;d++) {
        const seen=new Set(), buckets=[[],[]], counts=[0,0];
        for (const node of frontier) for (let y=1;y<n;y++) for (let x=1;x<n;x++) {
          if (guard && (touches(x,y,n)&node.mask)) continue;
          if (!forward(node.id,n,x,y,phase)) continue;
          const id=flip(node.id,n,x,y);
          if (!id || seen.has(id)) continue;
          seen.add(id);
          const mask=exitsOf(id,n);
          if (!mask) continue;
          const bucket=mask&(mask-1)?1:0;
          const count=++counts[bucket], slot=count<=3?count-1:rand(count);
          if (slot<3) buckets[bucket][slot]={id,mask,d,parent:node,move:[x,y]};
        }
        frontier=buckets.flat();
        sampled+=frontier.length;
        if (d>=minimum) for (const node of frontier)
          if (matchesExits(node.mask,targetExits)) options.push(node);
      }
      if (!options.length) continue;
      const goal=choose(options,level,seed,s=>s.d);
      const path=[];
      for (let a=goal;a.parent;a=a.parent) path.push(a.move);
      if (flipBound(start.id,goal.id,n)!==path.length)
        throw Error("Could not verify the shortest flip count.");
      return {start:start.id,goal:goal.id,path:path.reverse(),reachable:sampled};
    }
    throw Error("No sampled target met these settings. Widen the flip range, try another seed or choose Any for target exits.");
  }
  function challenge(n,fixed,guard,minimum,maximum,targetExits,level,seed) {
    if (n>7) return sample(n,guard,minimum,maximum,targetExits,level,seed);
    const {links,starts,exits}=boardGraph(n);
    const offset=random(seed)(starts.length);
    const rotated=fixed?G.range(n*n).map(i=>reference[(i%n)*n+n-1-Math.floor(i/n)]).join(""):null;
    const target=fixed?encode(rotated,n):null;
    for (let i=0;i<(fixed?1:starts.length);i++) {
      const start=fixed?encode(reference,n):starts[(i+offset)%starts.length];
      const queue=[{id:start,d:0}], seen=new Set([start]);
      for (const node of queue) {
        for (const {to,move,blocked} of links.get(node.id)) {
          if (guard && blocked || seen.has(to)) continue;
          seen.add(to);
          queue.push({id:to,d:node.d+1,parent:node,move});
        }
      }
      // Restrict the destination only. Intermediate boards may have either
      // one or two exits. The reference specifies its own exact destination.
      const options=queue.filter(({id,d})=>{
        if (fixed) return id===target;
        if (d<minimum || d>maximum) return false;
        return matchesExits(exits.get(id),targetExits);
      });
      if (!options.length) continue;
      const goal=choose(options,level,seed,s=>s.d), path=[];
      for (let a=goal;a.parent;a=a.parent) path.push(a.move);
      return {start,goal:goal.id,path:path.reverse(),reachable:queue.length};
    }
    throw Error("No reachable target matches the flip range and exit count. Widen the range or choose Any for target exits.");
  }
  // Positive shortest distances from the supported double-exit starts.
  // For 5 and 7 these are the union of the BFS layers in challenge() over
  // every start, split by the number of exits at the destination.
  const through=n=>G.range(n).map(i=>i+1);
  const distances={
    5:{Protected:[through(13),[4,6,8,12,14]],Free:[through(9),[4,6,8]]},
    7:{Protected:[through(19),[...through(11),14]],Free:[through(17),through(12)]},
    // Larger boards use upper bounds, not an assertion that every seed
    // reaches every distance. These constants assume prepare() and forward().
    // For each of the eight starts, write t for the nonnegative number of
    // turns at each square (zero outside and at the center hole). The final
    // occupancy of each domino edge equals its initial 0/1 plus t[a]-t[b]
    // for the adjacent squares, ordered by their allowed flip signs. Require
    // that value in [0,1], or exactly 1 on a selected final exit strip.
    // A strip present at both ends cannot change: work inward from the rim
    // using flipBound's recurrence. In Protected mode also set t=0 for
    // squares touching its edge. Relax these difference constraints from
    // the fixed zeros, sum the upper bounds and maximize over starts and
    // single strips / strip pairs. Cap at the 80-flip sampling limit.
    9:{Protected:[through(42),through(28)],Free:[through(42),through(33)]},
    11:{Protected:[through(71),through(38)],Free:[through(78),through(52)]},
    13:{Protected:[through(80),through(80)],Free:[through(80),through(80)]}
  };
  function limits({board,rule,targetExits,minimum,maximum}) {
    // The reference has a fixed goal. Its three range controls are inactive.
    if (board==="Turn the Tide") return {};
    const bounds=distances[parseInt(board,10)]?.[rule];
    if (!bounds) return {};
    const [one,two]=bounds;
    const values=targetExits==="One"?one:targetExits==="Two"?two:
      [...new Set([...one,...two])].sort((a,b)=>a-b);
    // Board, edge rule and exit count take priority over old numeric fields.
    // Round inward over missing counts. For crossed limits keep the minimum.
    const lo=values.find(d=>d>=(minimum||1))??values.at(-1);
    const hi=Math.max(lo,values.filter(d=>d<=(maximum||80)).at(-1)??lo);
    return {
      minimum:{min:values[0],max:hi,values:values.filter(d=>d<=hi)},
      maximum:{min:lo,max:values.at(-1),values:values.filter(d=>d>=lo)}
    };
  }
  engines.breakwater={
    title:"Breakwater",subtitle:"Flip & escape",frame,flip,lesson,label,limits,
    fields:[["board","Board",[...sides.map(n=>n+" × "+n),"Turn the Tide"]],["rule","Open sides",["Protected","Free"]],
      ["minimum","Minimum flips",1,80],["maximum","Maximum flips",1,80],["targetExits","Target exits",["Any","One","Two"]]],
    printFields:[["pitch","Cell width (mm)",14,28,0.5],["gap","Tile gap (mm)",0.25,0.6,0.05],
      ["post","Post width (% of cell)",45,70],["rise","Post height (mm)",7,16,0.5]],
    inactive:({board})=>board==="Turn the Tide"?["minimum","maximum","targetExits"]:[],
    defaults(level,size) {
      const expert=level===3;
      return {board:expert?"11 × 11":level===2?"7 × 7":"5 × 5",rule:"Protected",
        minimum:2,maximum:expert?71:80,targetExits:expert?"One":"Any",
        pitch:(expert?[14,17,26]:[15,20,24])[size],gap:0.35,post:60,rise:10};
    },
    build({board,rule,minimum,maximum,targetExits="Any",pitch:p,gap,post,rise},level,seed) {
      const n=board==="Turn the Tide"?5:parseInt(board,10), k=(n-1)/2, guard=rule==="Protected";
      const {start,goal,path,reachable}=challenge(n,board==="Turn the Tide",guard,minimum,maximum,targetExits,level,seed);
      const floor=2.4,base=3.6,rim=base-0.6,r=p*post/200;
      const parts=[G.part("Tray",G.tray(n*p,n*p,floor,rim,2.6),dark,[0,0,(floor+rim)/2])];
      const tile=G.domino(p,gap,base,r,rise);
      for (const [i,c] of [...start].entries()) {
        if (c!=="H" && c!=="V") continue;
        const x=i%n-k+(c==="H"?0.5:0), y=k-Math.floor(i/n)-(c==="V"?0.5:0);
        const name=parts.length<=26?label(parts.length-1):parts.length;
        parts.push(G.part("Domino "+name,tile,colors[c==="H"?1:2],
          [x*p,y*p,floor+(base+rise)/2],c==="H"?0:Math.PI/2));
      }
      const center=G.rectangle(p-gap,p-gap);
      parts.push(G.part("Center",G.loft([center,0],[center,base]),colors[1],[0,0,floor+base/2]));
      // Preserve both effective radii under changes in post diameter or scale.
      const small=G.circle(1.8*p/2-r), large=G.circle(2.06*p/2-r), h=4.8;
      parts.push(G.part("Small puck",G.loft([small,0],[small,h]),colors[3],[0,0,floor+base+h/2]));
      parts.push(G.part("Large puck",G.loft([large,0],[large,h]),colors[0],[n*p/2+p+6,0,h/2]));
      const layout={n,start,goal};
      return {parts,layout,metric:[path.length,"flips"],secondary:[reachable,n>7?"sampled layouts":"reachable layouts"],
        walkthrough:walkthrough(layout,path,guard,p,parts),
        startText:"Set the dominoes around the fixed center tile as shown. Set the small puck aside while turning a pair.",
        winText:"Match the target domino pattern. Keep at least one exit open for the small puck after every turn.",
        diagrams:[diagram(start,n),diagram(goal,n)],path,
        rules:"Rearrange the dominoes to match the target. Each matching pair of symbols marks one domino. Any domino can fill that spot. Keep the center tile fixed. "+
          "Set the puck aside. Find two parallel dominoes that form a 2 × 2 square. Lift both and turn them together a quarter turn in that same square. "+
          "After every flip the small puck must still have a way out from the center. An edge it can reach first is open. "+
          (guard?"Your square cannot touch any edge that is open before your flip. ":"")+
          "For example, the top edge is open if two horizontal dominoes sit end to end in each of the "+k+
          " rows above the center, lining up in the same four columns. Turn this pattern to check the other edges."+
          (n>7?" Large boards sample targets up to 80 flips away. The shortest count is exact for your chosen pair.":""),
        print:"Print flat with posts upright. Put the square tile in the center and space the dominoes evenly. Slide the small puck flat between the posts to test an exit. If a seam catches or tiles shift, use the pattern rule. The large puck is an optional test. Try it alone from the center and it should stay trapped.",
        solution:"Flip each square in order. Coordinates give its upper left cell (column, row), starting at (1, 1) in the top left.\n\n"+
          path.map(([x,y])=>"("+x+", "+y+")").join(" → ")};
    }
  };
})();
