// research/breakwater.md and barrier_census.md — directed domino flips.
(() => {
  "use strict";
  const {engines,choose,random,colors,dark}=PuzzleLab, G=PuzzleGeometry;
  const reference="AABBCDDEECFF.GGHHIIJKKLLJ";

  // State characters Hh and Vv are the two ends of a domino in reading order.
  function encode(labels,n) {
    return Array.from(labels,(c,i)=>c==="."?".":labels[i-n]===c?"v":labels[i+n]===c?"V":
      labels[i+1]===c?"H":"h").join("");
  }
  function diagram(state,n) {
    const labels=[];
    let next=65;
    for (const [i,c] of [...state].entries()) {
      labels[i]=c==="."?".":c==="h"?labels[i-1]:c==="v"?labels[i-n]:String.fromCharCode(next++);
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
  function graph(n) {
    const k=(n-1)/2, strips=[];
    for (let side=0;side<4;side++) for (const offset of [-2,-1]) {
      const strip=[];
      for (let y=0;y<k;y++) for (const x of [k+offset,k+offset+2]) {
        const row=side<2?y:n-1-y;
        strip.push(side%2?[x*n+row,"V"]:[row*n+x,"H"]);
      }
      strips.push(strip);
    }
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
        const sides=(y===0?1:0)|(x===0?2:0)|(y===n-2?4:0)|(x===n-2?8:0);
        list.push({to,move:[x+1,y+1],blocked:!!(sides&open)});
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
  function frame(board,n,protectedSides=true) {
    const {links,exits}=boardGraph(n);
    const open=["north","west","south","east"].filter((_,i)=>exits.get(board)&(1<<i));
    const legal=(links.get(board)||[]).filter(edge=>!protectedSides || !edge.blocked)
      .map(edge=>edge.move.slice());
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
  function challenge(n,fixed,guard,minimum,maximum,targetExits,level,seed) {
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
        const mask=exits.get(id);
        return targetExits==="Any" || targetExits===(mask&(mask-1)?"Two":"One");
      });
      if (!options.length) continue;
      const goal=choose(options,level,seed,s=>s.d), path=[];
      for (let a=goal;a.parent;a=a.parent) path.push(a.move);
      return {start,goal:goal.id,path:path.reverse(),reachable:queue.length};
    }
    throw Error("No reachable target matches the flip range and exit count. Widen the range or choose Any for target exits.");
  }
  engines.breakwater={
    title:"Breakwater",subtitle:"Flip & escape",frame,flip,lesson,
    fields:[["board","Board",["5 × 5","7 × 7","Turn the Tide"]],["rule","Open sides",["Protected","Free"]],
      ["minimum","Minimum flips",1,80],["maximum","Maximum flips",1,80],["targetExits","Target exits",["Any","One","Two"]]],
    printFields:[["pitch","Cell width (mm)",14,28,0.5],["gap","Tile gap (mm)",0.25,0.6,0.05],
      ["post","Post width (% of cell)",45,70],["rise","Post height (mm)",7,16,0.5]],
    inactive:({board})=>board==="Turn the Tide"?["minimum","maximum","targetExits"]:[],
    defaults:(level,size)=>({board:level===2?"7 × 7":"5 × 5",rule:"Protected",minimum:2,maximum:80,targetExits:"Any",
      pitch:[15,20,24][size],gap:0.35,post:60,rise:10}),
    build({board,rule,minimum,maximum,targetExits="Any",pitch:p,gap,post,rise},level,seed) {
      const n=board==="7 × 7"?7:5, k=(n-1)/2, guard=rule==="Protected";
      const {start,goal,path,reachable}=challenge(n,board==="Turn the Tide",guard,minimum,maximum,targetExits,level,seed);
      const floor=2.4,base=3.6,rim=base-0.6,r=p*post/200;
      const parts=[G.part("Tray",G.tray(n*p,n*p,floor,rim,2.6),dark,[0,0,(floor+rim)/2])];
      const tile=G.domino(p,gap,base,r,rise);
      for (const [i,c] of [...start].entries()) {
        if (c!=="H" && c!=="V") continue;
        const x=i%n-k+(c==="H"?0.5:0), y=k-Math.floor(i/n)-(c==="V"?0.5:0);
        parts.push(G.part("Domino "+String.fromCharCode(64+parts.length),tile,colors[c==="H"?1:2],
          [x*p,y*p,floor+(base+rise)/2],c==="H"?0:Math.PI/2));
      }
      const center=G.rectangle(p-gap,p-gap);
      parts.push(G.part("Center",G.loft([center,0],[center,base]),colors[1],[0,0,floor+base/2]));
      // Preserve both effective radii under changes in post diameter or scale.
      const small=G.circle(1.8*p/2-r), large=G.circle(2.06*p/2-r), h=4.8;
      parts.push(G.part("Small puck",G.loft([small,0],[small,h]),colors[3],[0,0,floor+base+h/2]));
      parts.push(G.part("Large puck",G.loft([large,0],[large,h]),colors[0],[n*p/2+p+6,0,h/2]));
      const layout={n,start,goal};
      return {parts,layout,metric:[path.length,"flips"],secondary:[reachable,"reachable layouts"],
        walkthrough:walkthrough(layout,path,guard,p,parts),
        startText:"Set the dominoes around the fixed center tile as shown. Set the small puck aside while turning a pair.",
        winText:"Match the target domino pattern. Keep at least one exit open for the small puck after every turn.",
        diagrams:[diagram(start,n),diagram(goal,n)],path,
        rules:"Rearrange the dominoes to match the target. Each matching pair of letters marks one domino. Any domino can fill that spot. Keep the center tile fixed. "+
          "Set the puck aside. Find two parallel dominoes that form a 2 × 2 square. Lift both and turn them together a quarter turn in that same square. "+
          "After every flip the small puck must still have a way out from the center. An edge it can reach first is open. "+
          (guard?"Your square cannot touch any edge that is open before your flip. ":"")+
          "For example, the top edge is open if two horizontal dominoes sit end to end in each of the "+k+
          " rows above the center, lining up in the same four columns. Turn this pattern to check the other edges.",
        print:"Print flat with posts upright. Put the square tile in the center and space the dominoes evenly. Slide the small puck flat between the posts to test an exit. If a seam catches or tiles shift, use the pattern rule. The large puck is an optional test. Try it alone from the center and it should stay trapped.",
        solution:"Flip each square in order. Coordinates give its upper left cell (column, row), starting at (1, 1) in the top left.\n\n"+
          path.map(([x,y])=>"("+x+", "+y+")").join(" → ")};
    }
  };
})();
