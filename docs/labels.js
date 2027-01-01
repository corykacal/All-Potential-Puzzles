// One recessed identifier per kit. Keep the playing faces unchanged.
(() => {
  "use strict";
  const G=PuzzleGeometry, {raster}=PuzzleLettering;
  function bitmap(lines) {
    const pixels=lines.map(raster), width=Math.max(...pixels.map(row=>row[0].length));
    const blank=".".repeat(width), rows=[];
    for (const line of pixels) {
      if (rows.length) rows.push(blank,blank,blank);
      const start=Math.floor((width-line[0].length)/2);
      for (const row of line) rows.push((".".repeat(start)+row).padEnd(width,"."));
    }
    return rows;
  }

  function identify(result,recipe) {
    const {family,params,level,size,seed,mark}=recipe;
    if (mark==="none") return;
    const title=params.assembly==="False Twin"?"FALSE TWIN":params.board==="Turn the Tide"?"TURN THE TIDE":
      PuzzleLab.engines[family].title.toUpperCase();
    const parts=result.parts;
    let index=0;
    if (family==="dials") {
      // Extend the foot DOWN. The extra material stays below the pin's sweep.
      index=parts.findIndex(p=>p.name==="Spindle");
      const p=parts[index], base=1.8, height=p.size[2], top=height+base;
      const wide=G.circle(36), foot=G.circle(14), shaft=G.circle(5);
      const mesh=G.loft([wide,0],[wide,base],[foot,base],[foot,base+3],
        [shaft,base+3],[shaft,top]);
      parts[index]=G.part(p.name,mesh,p.color,[0,0,(height-base)/2]);
    }
    if (family==="blocks") {
      // A fitted, separate stand keeps the four copies identical and avoids
      // marking their orientations. Assemble in free space before seating.
      const [nx,ny,nz]=result.layout.box||[4,4,2];
      const insideX=nx*params.pitch+.8, insideY=ny*params.pitch+.8;
      const wall=Math.max(2.6,(66-Math.min(insideX,insideY))/2);
      const stand=G.tray(insideX,insideY,2.6,1.6,wall);
      index=parts.length;
      parts.push(G.part("Display stand",stand,PuzzleLab.dark,[0,0,-nz*params.pitch/2+params.gap/2-.5]));
      result.print+=" Assemble the block away from the display stand, then set it in the recess.";
    }
    const target=parts[index], [w,h]=target.size;
    const usable=family==="dials"?56:w-7;
    const repo="CORYKACAL/ALL-POTENTIAL-PUZZLES";
    const lines=[title];
    if (usable>=raster(repo)[0].length*.5) lines.push(repo);
    else if (usable>=raster("ALL-POTENTIAL-PUZZLES")[0].length*.45)
      lines.push("CORYKACAL/","ALL-POTENTIAL-PUZZLES");
    else lines.push("CORYKACAL/","ALL-POTENTIAL-","PUZZLES");
    if (mark==="specs") {
      lines.push("SEED "+seed,["EASY","MEDIUM","HARD"][level]+" / "+["S","M","L"][size],
        "P"+params.pitch+" G"+params.gap);
    }
    const rows=bitmap(lines);
    const pitch=Math.min(.65,Math.floor(100*Math.min(usable/rows[0].length,
      (family==="dials"?36:h-7)/rows.length))/100);
    if (pitch<.44) throw Error("The base is too small for legible text. Increase puzzle size.");
    const labeled=engraveBottom(target,rows,pitch,.6);
    parts[index]=labeled;
    // Every frame uses the same physical base. The optional display stand
    // is separate from all of the block assembly steps.
    if (family!=="blocks") for (const frame of result.walkthrough) frame.parts[index]=labeled;
    recipe.engraving={part:labeled.name,lines,pixel:pitch,depth:.6};
    result.labelIndex=index;
    result.print+=" The underside of the "+labeled.name.toLowerCase()+" carries the puzzle name and repo. Check the first layers for the "+pitch+" mm strokes."+
      (mark==="specs"?" P gives pitch and G gives gap in millimeters.":"");
  }
  globalThis.identifyPuzzle=identify;
})();
