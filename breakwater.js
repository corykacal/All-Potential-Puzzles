// research/puzzles/breakwater.md and barrier_census.md — directed domino flips.
(() => {
  "use strict";
  const {engines,random,colors,dark}=PuzzleLab, G=PuzzleGeometry;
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
      const exits="Open edges · "+open.join(" and ")+".";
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
  // the center row. Mirror the layout for the 9 × 9 goal.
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
  // prepare a goal with room for longer solutions, keeping both exits.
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
    return id;
  }
  // Search in one orientation per goal. The reference puzzle has its own
  // fixed start and a goal rotated one quarter turn from that start.
  function target(n,fixed,one) {
    if (fixed) {
      const rotated=G.range(n*n).map(i=>reference[(i%n)*n+n-1-Math.floor(i/n)]).join("");
      return encode(rotated,n);
    }
    const two=n===5 ? encode("AABBC"+"DDEEC"+"FF.GG"+"HIIJJ"+"HKKLL",n) :
      n===7 ? encode("ABBCCDD"+"AEEFFGH"+"IJJKKGH"+"ILL.MMN"+"OOPPQQN"+"RSTTUUV"+"RSWWXXV",n) :
      prepare(n,n===9?1:0,1);
    if (!one) return two;
    const [x,y]=n===5?[1,1]:n===7?[2,2]:n===13?[5,2]:[4,1];
    return flip(two,n,x,y);
  }

  // Rotate both printed diagrams and every flip together. This relabels
  // the edges without changing legal moves or shortest solution lengths.
  function orient(start,goal,path,n,turns) {
    const clockwise={H:"V",h:"v",V:"h",v:"H",".":"."};
    const rotate=id=>G.range(n*n).map(i=>clockwise[id[(n-1-i%n)*n+Math.floor(i/n)]]).join("");
    for (let t=0;t<turns;t++) {
      start=rotate(start);
      goal=rotate(goal);
      path=path.map(([x,y])=>[n-y,x]);
    }
    return {start,goal,path};
  }

  // Search backward from the goal. A flip is its own inverse, but the
  // protected-edge rule is directed. Check edges open BEFORE a player's
  // turn, i.e. on the predecessor board, not the board nearer the goal.
  function predecessors(node,n,guard,monotone,visit) {
    for (let y=1;y<n;y++) for (let x=1;x<n;x++) {
      if (monotone && !forward(node.id,n,x,y,1)) continue;
      const id=flip(node.id,n,x,y);
      if (!id) continue;
      const mask=exitsOf(id,n);
      if (!mask || (guard && (touches(x,y,n)&mask))) continue;
      visit(id,mask,x,y);
    }
  }
  const cache=new Map();
  function exact(goal,n,guard) {
    const key=goal+guard;
    if (!cache.has(key)) {
      const queue=[{id:goal,d:0}], seen=new Set([goal]);
      for (const node of queue) {
        predecessors(node,n,guard,false,(id,mask,x,y)=>{
          if (seen.has(id)) return;
          seen.add(id);
          queue.push({id,d:node.d+1,parent:node,move:[x,y]});
        });
      }
      cache.set(key,queue);
    }
    return cache.get(key);
  }

  // On larger boards, keep a bounded pool in each layer. The checkerboard
  // fixes one direction per square, so every retained route attains the
  // independent flipBound, even when other legal routes leave this pool.
  function sample(goal,n,guard,depth,seed) {
    const rand=random(seed), queue=[{id:goal,d:0}];
    let frontier=queue;
    for (let d=1;d<=depth && frontier.length;d++) {
      const seen=new Set(), buckets=[[],[]], counts=[0,0];
      for (const node of frontier) predecessors(node,n,guard,true,(id,mask,x,y)=>{
        if (seen.has(id)) return;
        seen.add(id);
        const bucket=mask&(mask-1)?1:0;
        const count=++counts[bucket], slot=count<=3?count-1:rand(count);
        if (slot<3) buckets[bucket][slot]={id,d,parent:node,move:[x,y]};
      });
      frontier=buckets.flat();
      queue.push(...frontier);
    }
    return queue;
  }

  // The 5 and 7 caps are exact eccentricities in the reverse graph. The
  // 9–13 caps are supported generator ranges, not theoretical maxima. For
  // each, a repeatable fallback sample supplies a witness for every layer.
  // Entries give [one-exit goal, two-exit goal].
  const caps={
    5:{Protected:[15,14],Free:[9,9]},
    7:{Protected:[20,19],Free:[18,17]},
    9:{Protected:[41,42],Free:[41,42]},
    11:{Protected:[70,71],Free:[77,78]},
    13:{Protected:[80,80],Free:[80,80]}
  };
  function challenge(n,fixed,guard,minimum,maximum,targetExits,level,seed) {
    if (!fixed && minimum>maximum) throw Error("Minimum flips cannot exceed maximum flips.");
    const one=targetExits==="One", goal=target(n,fixed,one);
    const limit=caps[n][guard?"Protected":"Free"][one?0:1];
    const upper=Math.min(maximum,limit);
    if (!fixed && minimum>upper) throw Error("This board and goal support up to "+limit+" flips. Lower the minimum.");
    // Partition attainable lengths into disjoint bands, each measured in
    // shortest flips. If the user narrows the interval below four lengths,
    // retain the exact filter and explicitly identify the ties.
    const count=upper-minimum+1, rand=random(seed);
    const levelCounts=G.range(4).map(i=>{
      if (count<4) return minimum+Math.round(i*(count-1)/3);
      const lo=Math.floor(i*count/4), hi=Math.floor((i+1)*count/4);
      return minimum+lo+rand(hi-lo);
    });
    const d=levelCounts[level];
    let queue=n<=7?exact(goal,n,guard):sample(goal,n,guard,d,seed);
    if (n>7 && queue.at(-1).d<d) {
      // An unlucky sample can run out early. Use a known full-depth route
      // to this same goal instead of lowering the promised difficulty.
      const fallback=n===9 && guard?(one?5:1):0;
      queue=sample(goal,n,guard,d,fallback);
    }
    const start=fixed?encode(reference,n):null;
    const choices=queue.filter(node=>fixed?node.id===start:node.d===d);
    if (!choices.length) throw Error("Could not verify a route to this goal at the requested length.");
    const first=choices[rand(choices.length)], path=[];
    for (let node=first;node.parent;node=node.parent) path.push(node.move);
    if (n>7 && flipBound(first.id,goal,n)!==path.length)
      throw Error("Could not verify the shortest flip count.");
    if (fixed) levelCounts.fill(path.length);
    const pose=orient(first.id,goal,path,n,fixed?0:random(seed)(4));
    return {...pose,reachable:queue.length,levelCounts};
  }
  function limits({board,rule,targetExits,minimum,maximum}) {
    if (board==="Turn the Tide") return {};
    const limit=caps[parseInt(board,10)]?.[rule]?.[targetExits==="One"?0:1];
    if (!limit) return {};
    const lo=Math.min(limit,minimum||1);
    const hi=Math.max(lo,Math.min(limit,maximum||80));
    return {minimum:{min:1,max:hi},maximum:{min:lo,max:limit}};
  }
  engines.breakwater={
    title:"Breakwater",subtitle:"Match the pattern",frame,flip,lesson,label,limits,
    fields:[["board","Board",[...sides.map(n=>n+" × "+n),"Turn the Tide"]],["rule","Open sides",["Protected","Free"]],
      ["minimum","Minimum flips",1,80],["maximum","Maximum flips",1,80],["targetExits","Goal exits",["Two","One"]]],
    printFields:[["pitch","Cell width (mm)",14,28,0.5],["gap","Tile gap (mm)",0.25,0.6,0.05],
      ["post","Post width (% of cell)",45,70],["rise","Post height (mm)",7,16,0.5]],
    inactive:({board})=>board==="Turn the Tide"?["minimum","maximum","targetExits"]:[],
    defaults(_level,size) {
      return {board:"7 × 7",rule:"Protected",minimum:2,maximum:80,targetExits:"Two",
        pitch:[15,20,24][size],gap:0.35,post:60,rise:10};
    },
    build(params,level,seed) {
      const {board,rule,minimum,maximum,targetExits="Two",pitch:p,gap,post,rise,mode}=params;
      if (mode==="Moving dot" && board==="Turn the Tide") throw Error("Turn the Tide uses a fixed dot.");
      const n=board==="Turn the Tide"?5:parseInt(board,10), k=(n-1)/2, guard=rule==="Protected";
      const moving=mode==="Moving dot";
      const task=moving?PuzzleDot.challenge(n,level,seed,minimum,maximum):
        challenge(n,board==="Turn the Tide",guard,minimum,maximum,targetExits,level,seed);
      const {start,goal,path,reachable,levelCounts}=task;
      const distinct=new Set(levelCounts).size;
      const difficultyNote=board==="Turn the Tide"?"This reference fixes both layouts.":
        distinct===1?"The selected range allows only one shortest length.":
        distinct<4?"The selected range allows "+distinct+" shortest lengths. Some levels tie.":"";
      const floor=2.4,base=3.6,rim=base-0.6,r=p*post/200;
      const parts=[G.part("Tray",G.tray(n*p,n*p,floor,rim,2.6),dark,[0,0,(floor+rim)/2])];
      const tile=G.bevel(G.domino(p,gap,base,r,rise));
      for (const [i,c] of [...start].entries()) {
        if (c!=="H" && c!=="V") continue;
        const x=i%n-k+(c==="H"?0.5:0), y=k-Math.floor(i/n)-(c==="V"?0.5:0);
        const name=parts.length<=26?label(parts.length-1):parts.length;
        parts.push(G.part("Domino "+name,tile,colors[c==="H"?1:2],
          [x*p,y*p,floor+(base+rise)/2],c==="H"?0:Math.PI/2));
      }
      if (mode) {
        // The printed dot and its square are one solid. Their position in
        // the challenge has no effect on the kit's print geometry.
        const i=start.indexOf("."), edge=G.circle(1,48).map(([x,y])=>{
          const s=(p-gap)/2/Math.max(Math.abs(x),Math.abs(y));
          return [x*s,y*s];
        });
        const dot=G.circle(.31*p,48), cap=G.circle(.31*p-.4,48);
        const mesh=G.bevel(G.loft([edge,0],[edge,base],[dot,base],[dot,base+2.8],[cap,base+3.2]));
        parts.push(G.part("Center",mesh,colors[0],[(i%n-k)*p,(k-Math.floor(i/n))*p,floor+(base+3.2)/2]));
        const layout={n,start,goal}, unit=moving?"moves":"flips";
        const turn="Turn two parallel dominoes together a quarter turn in their 2 × 2 square. ";
        const result={parts,layout,path,levelCounts,difficultyNote,metric:[path.length,unit],
          secondary:[reachable,moving && n>5?"route layouts":n>7?"sampled layouts":"possible layouts"],
          difficulty:{value:path.length,unit,metric:"Shortest solution"},
          startText:"Point the tray notch away from you. Set up the dominoes and the square dot tile as shown. "+
            (moving?"The dot moves by swapping with a domino.":"The dot stays in the center. The starting pattern already has an open path."),
          winText:"Match every domino and the dot to the goal diagram."+(moving?"":" An open path alone does not win."),
          diagrams:[diagram(start,n),diagram(goal,n)],
          rules:turn+(moving?
            "Or lift the dot, slide one domino lengthwise by one square into its space, then put the dot in the newly empty square. This swap counts as one move. Only these two moves are allowed.":
            "Keep at least one path open after every turn. To check the top, look straight up from either top corner of the dot tile. Two horizontal dominoes must meet end to end on that same line in every row to the top. Check other edges the same way. "+
            (guard?"Do not turn a square touching an edge that was open before the turn.":"You may turn a pair at an open edge.")),
          print:"Print the tiles flat with posts up. The square tile and its dot print together. All dominoes are interchangeable."};
        if (moving) PuzzleDotMotion.build(result,{family:"breakwater",form:"posts",params,layout},task);
        else {
          result.walkthrough=walkthrough(layout,path,guard,p,parts);
          result.walkthrough[0].caption=result.startText;
          result.walkthrough.at(-1).caption+=" The pattern matches. Solved.";
          result.solution="Turn the pairs in order. Count (column, row) from the top left.\n\n"+
            path.map(([x,y])=>"("+x+", "+y+")").join(" → ");
        }
        return result;
      }
      const center=G.rectangle(p-gap,p-gap);
      parts.push(G.part("Center",G.bevel(G.loft([center,0],[center,base])),colors[1],[0,0,floor+base/2]));
      // Preserve both effective radii under changes in post diameter or scale.
      const small=G.circle(1.8*p/2-r), large=G.circle(2.06*p/2-r), h=4.8;
      parts.push(G.part("Small puck",G.loft([small,0],[small,h]),colors[3],[0,0,floor+base+h/2]));
      parts.push(G.part("Large puck",G.loft([large,0],[large,h]),colors[0],[n*p/2+p+6,0,h/2]));
      const layout={n,start,goal};
      return {parts,layout,metric:[path.length,"flips"],secondary:[reachable,n>7?"sampled layouts":"possible layouts"],
        difficulty:{value:path.length,unit:"flips",metric:"Shortest solution"},levelCounts,difficultyNote,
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
          (n>7?" Large boards sample starts up to 80 flips away. The shortest count is exact for your chosen pair.":""),
        print:"Print flat with posts upright. Put the square tile in the center and space the dominoes evenly. Slide the small puck flat between the posts to test an exit. If a seam catches or tiles shift, use the pattern rule. The large puck is an optional test. Try it alone from the center and it should stay trapped.",
        solution:(difficultyNote?difficultyNote+"\n\n":"")+"Flip each square in order. Coordinates give its upper left cell (column, row), starting at (1, 1) in the top left.\n\n"+
          path.map(([x,y])=>"("+x+", "+y+")").join(" → ")};
    }
  };
  const original=engines.breakwater;
  original.posts={
    ...original,fields:[["mode","Dot",["Fixed dot","Moving dot"]],...original.fields],
    defaults:(level,size)=>({...original.defaults(level,size),mode:"Fixed dot"}),
    inactive:p=>p.mode==="Moving dot"?["rule","targetExits"]:original.inactive(p),
    limits(p) {
      if (p.mode!=="Moving dot") return original.limits(p);
      const boards=sides.map(n=>n+" × "+n);
      const values=PuzzleDot.distances(parseInt(p.board,10)||7);
      const lo=values.find(v=>v>=p.minimum)??values.at(-1);
      const hi=Math.max(lo,values.filter(v=>v<=p.maximum).at(-1)??lo);
      return {board:{values:boards},minimum:{values:values.filter(v=>v<=hi)},maximum:{values:values.filter(v=>v>=lo)}};
    }
  };
})();
