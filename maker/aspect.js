// research/puzzles/ferry_family.md. Fixed orientations, one piece per slide.
(() => {
  "use strict";
  const {engines, colors, dark, random, choose} = PuzzleLab, G = PuzzleGeometry;
  const names = "DABO", directions = ["right", "left", "down", "up"];
  const shapes = [["DD"], ["AAA"], ["BB", "B."], ["OO", "OO"]];
  // Top-left anchors, in row-major order from zero. Public IDs 1 and 2
  // always refer to the research start and finish respectively.
  const reference = [[10, 6, 0, 12], [15, 10, 8, 1]];
  const count = 670;
  const masks = shapes.map(rows => G.range(20).map(a => {
    if (a % 5 + rows[0].length > 5 || Math.floor(a / 5) + rows.length > 4) return 0;
    let mask = 0;
    rows.forEach((row,y) => [...row].forEach((cell,x) => {
      if (cell !== ".") mask |= 1 << (a + x + 5*y);
    }));
    return mask;
  }));

  let graph;
  function catalog() {
    if (graph) return graph;
    const nodes = [], ids = new Map();
    function intern(anchors) {
      const key = anchors.join();
      if (!ids.has(key)) {
        ids.set(key, nodes.length);
        nodes.push({anchors, edges:[]});
      }
      return ids.get(key);
    }
    reference.forEach(intern);
    for (const {anchors, edges} of nodes) {
      const used = anchors.reduce((bits,a,i) => bits | masks[i][a], 0);
      anchors.forEach((a,i) => {
        const others = used ^ masks[i][a];
        [1,-1,5,-5].forEach((delta,d) => {
          const b = a + delta, mask = masks[i][b];
          if (!mask || (mask & others) || (d < 2 && Math.floor(a/5) !== Math.floor(b/5))) return;
          const next = anchors.slice();
          next[i] = b;
          edges.push({to:intern(next), i, d});
        });
      });
    }
    if (nodes.length !== count) throw Error("Unexpected aspect puzzle component.");
    graph = nodes;
    return graph;
  }

  // Keep every nondominated pair of horizontal and vertical counts. Processing
  // in total-slide order means a later label cannot dominate an earlier one.
  let last;
  function routes(start) {
    if (last?.start === start) return last.labels;
    const nodes = catalog(), labels = nodes.map(() => []);
    const queue = [{to:start, x:0, y:0}];
    labels[start].push(queue[0]);
    for (const parent of queue) {
      for (const {to,i,d} of nodes[parent.to].edges) {
        const x = parent.x + Number(d < 2), y = parent.y + Number(d >= 2);
        if (labels[to].some(a => a.x <= x && a.y <= y)) continue;
        const node = {to, i, d, x, y, parent};
        labels[to].push(node);
        queue.push(node);
      }
    }
    last = {start, labels};
    return labels;
  }

  function select(start, goal, level, seed) {
    if (!start && !goal) start = 1 + random(seed)(count);
    if (!start || !goal) {
      // Select by unweighted distance so pitch changes never change the task.
      const fixed = start || goal, labels = routes(fixed-1);
      const ids = G.range(count).map(i => i+1).filter(id => id !== fixed);
      const other = choose(ids,level,seed,id => {
        const a = labels[id-1][0];
        return a.x + a.y;
      });
      if (!start) start = other;
      else goal = other;
    }
    if (start === goal) throw Error("Choose two different layouts, or set one ID to 0 for a seeded layout.");
    return [start,goal];
  }

  function grid(anchors) {
    return G.range(4).map(y => G.range(5).map(x => {
      const i = anchors.findIndex((a,j) => masks[j][a] & (1 << (5*y+x)));
      return i < 0 ? "." : names[i];
    }).join("")).join("\n");
  }

  function pieces(anchors,p,q,gap,h,floor) {
    const rim = h-2, parts = [
      G.part("Tray",G.tray(5*p,4*q,floor,rim,2.6),dark,[0,0,(floor+rim)/2])
    ];
    shapes.forEach((rows,i) => {
      const w = rows[0].length, d = rows.length;
      const x = anchors[i]%5, y = Math.floor(anchors[i]/5);
      // The preview's positive Y points up. B lacks its bottom-right cell.
      // Inset each exposed edge by gap/2, including both inside edges.
      const W = w*p-gap, H = d*q-gap;
      const outline = names[i] === "B"
        ? [[0,0],[p-gap,0],[p-gap,q],[W,q],[W,H],[0,H]]
        : [[0,0],[W,0],[W,H],[0,H]];
      parts.push(G.part(names[i],G.extrude([outline],h),colors[i+1],
        [(x+w/2-2.5)*p,(2-y-d/2)*q,floor+h/2]));
    });
    return parts;
  }

  engines.aspect = {
    title:"Aspect", subtitle:"Minimum travel",
    fields:[
      ["width","Cell width (mm)",10,28,0.5],["height","Cell height (mm)",10,28,0.5],
      ["start","Start ID (0 for seeded)",0,count],["goal","Goal ID (0 for seeded)",0,count],
      ["gap","Piece gap (mm)",0.3,1,0.05],["depth","Piece height (mm)",5,14,0.5],
      ["floor","Tray floor (mm)",1.6,4,0.2]
    ],
    defaults:(level,size) => ({width:[14,18,24][size],height:[14,18,24][size],
      start:1,goal:2,gap:0.5,depth:8,floor:2.4}),
    build(params,level,seed) {
      const {width:p,height:q,gap,depth:h,floor} = params;
      const [start,goal] = select(params.start,params.goal,level,seed);
      const nodes = catalog(), from = nodes[start-1].anchors, to = nodes[goal-1].anchors;
      const cost = a => p*a.x + q*a.y;
      const options = routes(start-1)[goal-1].slice().sort((a,b) => cost(a)-cost(b) || a.x+a.y-b.x-b.y);
      const best = options[0], path = [];
      for (let a=best; a.parent; a=a.parent) path.push([names[a.i],a.d]);
      path.reverse();
      const scores = options.map(a =>
        a.x+" horizontal + "+a.y+" vertical = "+cost(a)+" mm"+(cost(a)===cost(best)?" (optimal)":""));
      return {
        parts:pieces(from,p,q,gap,h,floor),
        layout:{pieces:names,start,goal,from:from.slice(),to:to.slice(),horizontal:best.x,vertical:best.y},
        metric:[cost(best),"mm minimum travel"],secondary:[path.length,"slides on this route"],
        rules:"Match every piece to the target. Slide one piece by one cell at a time without turning or lifting. "+
          "Horizontal slides cost "+p+" mm each and vertical slides cost "+q+" mm. Minimize total travel. "+
          "Use IDs 1 and 2 for the research puzzle, or set either ID to 0 to vary that layout by seed and difficulty.",
        diagrams:[grid(from),grid(to)],
        print:"Print all parts flat. Keep B’s missing corner at bottom right. The tray has no detents. "+
          "Follow the "+p+" × "+q+" mm grid by hand. Neighboring pieces have a "+gap+" mm gap, half that at each wall.",
        solution:"Layout "+start+" to "+goal+"\n"+scores.join("\n")+"\n\n"+
          path.map(([piece,d]) => piece+" "+directions[d]).join(", ")+".",
        path
      };
    }
  };
})();
