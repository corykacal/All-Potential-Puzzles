// Reusable Notched Quilt. Only the target and sweep rule change on paper.
(() => {
  "use strict";
  const Q=QuiltSearch, M=QuiltMotion;
  const automatic="By difficulty";
  const menu=({cols,sweeps})=>({rows:3,cols,sweeps});
  const lengths=p=>[automatic,...Q.distances(menu(p)).map(n=>n+" sweeps")];
  const fields=[["cols","Columns",3,4],["sweeps","Lines per sweep",["Neighbors","Single"]],
    ["target","Shortest solution",[automatic,...[4,6,7,8,9,10,11,12,14].map(n=>n+" sweeps")]]];
  const startText="Put the tray notch at the top. Set every tile notch on the top edge, toward the left.";
  const winText="Match every notch. The changed tiles have their notch on the bottom edge, toward the right.";
  function name({axis,mask}) {
    const list=PuzzleGeometry.range(4).filter(i=>mask&(1<<i)).map(i=>i+1);
    return (axis==="R"?"Row":"Column")+(list.length>1?"s ":" ")+list.join(" + ");
  }
  function action(move) {
    return name(move)+(move.axis==="R"?". Flip each tile top to bottom.":
      ". Hold each tile at bottom left and top right. Flip it over that diagonal.");
  }
  function design(p,level,seed) {
    const layout=menu(p), counts=Q.distances(layout);
    if (!lengths(p).includes(p.target)) throw Error("Choose a reachable sweep count.");
    // Use four strictly increasing distances at the selected size and rule.
    const d=p.target===automatic?counts[Math.round((counts.length-1)*level/3)]:parseInt(p.target,10);
    const targets=Q.targets(layout,d);
    const goal=targets[PuzzleLab.random(seed)(targets.length)];
    return {...layout,start:0,goal};
  }
  PuzzleLab.engines.quilt={
    title:"Quilt",subtitle:"Match the notches",fields,generationFields:fields,
    printFields:[["pitch","Tile spacing (mm)",28,34],["gap","Clearance per side (mm)",.30,.60,.05]],
    defaults:(level,size)=>({cols:3,sweeps:"Neighbors",target:automatic,pitch:[28,31,34][size],gap:.45}),
    limits:p=>({target:{values:lengths(p)}}),
    nextSeed(p,current,fresh,level=1) {
      const goal=design(p,level,current).goal;
      let seed=fresh;
      // Every available sweep count has at least six different targets.
      while (design(p,level,seed).goal===goal) seed=(seed+1)%1000000;
      return seed;
    },
    design,name,action,solve:Q.solve,pose:M.pose,
    build(p,level,seed) {
      const layout=design(p,level,seed);
      const {path,ways}=Q.solve(layout);
      const parts=QuiltMesh.parts(layout,p.pitch,p.gap);
      let state=layout.start;
      const walkthrough=[M.frame(parts,layout,state,startText)];
      for (const move of path) {
        state=Q.step(layout,state,move);
        walkthrough.push(M.frame(parts,layout,state,action(move)+(state===layout.goal?" Every notch matches!":""),move));
      }
      const line=p.sweeps==="Single"?"Flip one whole row or column per sweep.":
        "Flip one whole row or column, or two neighboring rows or columns together.";
      const n=path.length;
      return {layout,parts,path,walkthrough,reusable:true,startText,setupText:startText,winText,
        metric:[n,"sweeps"],secondary:[ways,"shortest orders"],
        difficulty:{metric:"Shortest solution",value:n,unit:"sweeps"},
        difficultyNote:line+" This goal takes at least "+n+" sweeps.",
        rules:line+" Turn each tile over in its own square. For rows, swap the top and bottom edges. "+
          "For columns, pinch the bottom-left and top-right corners and swap the other two corners. "+
          "Finish the whole sweep before starting another. No flat spins. Match the Win picture. "+
          "Gold in the preview marks bottom-right notches. You can play in one color.",
        print:"Print the tray and "+layout.cols*3+" identical tiles flat. Keep the V cuts clear. Reuse this kit for either rule at the same width.",
        solution:"Count rows from the top and columns from the left.\n\n"+
          path.map((m,i)=>(i+1)+". "+action(m)).join("\n")};
    }
  };
})();
