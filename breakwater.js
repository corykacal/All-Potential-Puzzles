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
        const j=y*n+x;
        let pair;
        if (id[j]==="H" && id[j+n]==="H") pair=["VV","vv"];
        else if (id[j]==="V" && id[j+1]==="V") pair=["Hh","Hh"];
        else continue;
        const to=id.slice(0,j)+pair[0]+id.slice(j+2,j+n)+pair[1]+id.slice(j+n+2);
        if (!exits.has(to)) continue;
        const sides=(y===0?1:0)|(x===0?2:0)|(y===n-2?4:0)|(x===n-2?8:0);
        list.push({to,move:[x+1,y+1],blocked:!!(sides&open)});
      }
      links.set(id,list);
    }
    const starts=[...exits.keys()].filter(id=>exits.get(id)&(exits.get(id)-1));
    return {links,starts};
  }
  const cache=new Map();
  function challenge(n,fixed,guard,minimum,maximum,level,seed) {
    if (!cache.has(n)) cache.set(n,graph(n));
    const {links,starts}=cache.get(n);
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
      const options=queue.filter(s=>s.d>=minimum && s.d<=maximum && (!fixed || s.id===target));
      if (!options.length) continue;
      const goal=choose(options,level,seed,s=>s.d), path=[];
      for (let a=goal;a.parent;a=a.parent) path.push(a.move);
      return {start,goal:goal.id,path:path.reverse(),reachable:queue.length};
    }
    throw Error("No reachable target in that flip range. Widen the range or change board.");
  }
  engines.breakwater={
    title:"Breakwater",subtitle:"Flip & escape",
    fields:[["board","Board",["5 × 5","7 × 7","Turn the Tide"]],["rule","Open sides",["Protected","Free"]],
      ["minimum","Minimum flips",1,80],["maximum","Maximum flips",1,80],
      ["pitch","Cell width (mm)",14,28,0.5],["gap","Tile gap (mm)",0.25,0.6,0.05],
      ["post","Post width (% of cell)",45,70],["rise","Post height (mm)",7,16,0.5]],
    defaults:(level,size)=>({board:level===2?"7 × 7":"5 × 5",rule:"Protected",minimum:2,maximum:80,
      pitch:[15,20,24][size],gap:0.35,post:60,rise:10}),
    build({board,rule,minimum,maximum,pitch:p,gap,post,rise},level,seed) {
      const n=board==="7 × 7"?7:5, k=(n-1)/2, guard=rule==="Protected";
      const {start,goal,path,reachable}=challenge(n,board==="Turn the Tide",guard,minimum,maximum,level,seed);
      const floor=2.4,base=3.6,rim=base-0.6,r=p*post/200;
      const parts=[G.part("Tray",G.tray(n*p,n*p,floor,rim,2.6),dark,[0,0,(floor+rim)/2])];
      const tile=G.domino(p,gap,base,r,rise);
      for (const [i,c] of [...start].entries()) {
        if (c!=="H" && c!=="V") continue;
        const x=i%n-k+(c==="H"?0.5:0), y=k-Math.floor(i/n)-(c==="V"?0.5:0);
        parts.push(G.part("Domino "+String.fromCharCode(64+parts.length),tile,colors[1+(parts.length%2)],
          [x*p,y*p,floor+(base+rise)/2],c==="H"?0:Math.PI/2));
      }
      const center=G.rectangle(p-gap,p-gap);
      parts.push(G.part("Center",G.loft([center,0],[center,base]),colors[1],[0,0,floor+base/2]));
      // Preserve both effective radii under changes in post diameter or scale.
      const small=G.circle(1.8*p/2-r), large=G.circle(2.06*p/2-r), h=4.8;
      parts.push(G.part("Small puck",G.loft([small,0],[small,h]),colors[3],[0,0,floor+base+h/2]));
      parts.push(G.part("Large puck",G.loft([large,0],[large,h]),colors[0],[n*p/2+p+6,0,h/2]));
      return {parts,layout:{n,start,goal},metric:[path.length,"flips"],secondary:[reachable,"reachable layouts"],
        diagrams:[diagram(start,n),diagram(goal,n)],path,
        rules:"Make the right pattern from the left. Letters pair cells within each diagram. Keep the center tile fixed. A side is open when a strip four cells wide runs from beside the center to that side, with two dominoes parallel to it in every row. The small puck can escape there. Lift the puck and turn two parallel dominoes in a 2 × 2 square by 90°. "+
          (guard?"The square cannot touch a side open before the move. ":"")+
          "Keep at least one side open after each flip. Try the large puck separately. It should stay trapped.",
        print:"Print flat, posts up. Seat the square at the center and distribute the gaps evenly. The rim sits 0.6 mm below the play surface. Keep tiles still and slide each puck flat. Use the strip rule for scoring if seams, tile drift or print tolerances change the fit.",
        solution:"Flip each square in order. Coordinates give its upper left cell (column, row), starting at (1, 1) in the top left.\n\n"+
          path.map(([x,y])=>"("+x+", "+y+")").join(" → ")};
    }
  };
})();
