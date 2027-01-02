// Identity and quick rules stay with the kit, including on single-color prints.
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
    if (family==="blackout") return BlackoutMesh.identify(result,recipe);
    if (family==="snake") return PuzzleLab.engines.snake.identify(result,recipe);
    const shared=recipe.form==="posts" || family==="toggles" || result.reusable ||
      (family==="ferry" && (recipe.form==="corners"?params.side===6 && params.count===20:recipe.form && params.kit!=="Generated"));
    const title=params.assembly==="False Twin"?"FALSE TWIN":params.board==="Turn the Tide" && !shared?"TURN THE TIDE":
      PuzzleLab.engines[family].title.toUpperCase();
    const parts=result.parts;
    let index=0;
    if (family==="dials") {
      index=parts.findIndex(p=>p.name==="Spindle");
    }
    if (family==="dials" && !recipe.fastener) {
      // The unthreaded version also needs a wide foot for the lettering.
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
    const brand="ALL POTENTIAL PUZZLES", lines=[title];
    if (recipe.form) lines.push(PuzzleForms.forms[family][recipe.form][0].toUpperCase());
    if (usable>=raster(brand)[0].length*.45) lines.push(brand);
    else lines.push("ALL POTENTIAL","PUZZLES");
    if (family==="blocks") {
      const box=result.layout.box||[4,4,2];
      lines.push(result.layout.pieces.length+" PARTS / "+box.join("×"),"SLIDE TO JOIN");
    } else if (family==="sliders") {
      lines.push("SLIDE LENGTHWISE","GRIP TO 3 CUTS","NO LIFT OR TURN");
    } else if (family==="dials") {
      lines.push("1 NOTCH ON TOP",...result.layout.branched?["SLOT RUNS CW","MATCH ROUND HOLES"]:
        ["FIRST BEND CW","MATCH INNER ENDS"],"PIN OUT / NO LIFT");
    } else if (recipe.form==="corners") {
      lines.push("SLIDE THE GAP","1 CUT TO 3 CUTS","NO LIFT OR TURN");
    } else if (family==="ferry") {
      lines.push("LIFT KEY ONLY","SLIDE ONE CELL","REFIT KEY AT GOAL");
    } else if (family==="comb") {
      lines.push("BIG PEG TOP LEFT","ABC / DEF / GHI","PLAIN TO UNDERLINED","MAX 4 OFF TRAY");
    } else if (family==="quilt") {
      lines.push("TRAY NOTCH AT TOP","START TOP LEFT","MATCH GOAL ON PDF");
    } else if (family==="tilt") {
      if (result.layout.generated) lines.push("START ON CIRCLES","COVER ALL 4 FLAGS");
      else lines.push("NOTCH AT TOP","COVER ALL 4 RINGS");
    } else if (family==="loop") {
      lines.push("START AT DOTS","TURN ONE KNOB","KEEP ONE LOOP","FINISH AT FLAGS");
    } else if (family==="roll") {
      if (result.layout.generated) lines.push("1 UP TO 6 UP","ROLL OVER BRIDGES");
      else lines.push("1 CUT TO 3 CUTS","ROLL OVER BRIDGES","MATCH BOTH FACES");
    } else if (family==="toggles") {
      lines.push("1 CUT A / 3 CUTS B","A ON TO B ON","IN IS ON / SIX MOVES","KEEP ONE ON");
    } else if (family==="breakwater") {
      lines.push(shared?"MATCH GOAL ON PDF":"PUCK AT CENTER","TURN 2×2 PAIRS");
      if (!shared) lines.push("KEEP AN EXIT OPEN");
      if (!shared && params.rule==="Protected") lines.push("NO FLIP MAY TOUCH","AN OPEN EDGE");
      if (!recipe.form) lines.push("LARGE PUCK IS A TEST");
    }
    const {page}=PuzzleLab.engines[family];
    if (page) lines.push(...(page.label||[]));
    if (mark==="specs" && page) lines.push("SEED "+seed);
    else if (mark==="specs" && family==="roll") {
      if (result.layout.generated) lines.push("SEED "+seed,result.metric[0]+" ROLLS");
      lines.push("DIE "+params.pitch+" MM");
    } else if (mark==="specs" && family==="loop") {
      lines.push("SEED "+seed,params.turns+" TURNS",params.bridges===1?"1 BRIDGE":"2 BRIDGES",
        "P"+params.pitch+" G"+params.gap);
    } else if (mark==="specs" && shared) {
      lines.push("P"+params.pitch+" G"+params.gap);
    } else if (mark==="specs" && family==="comb") {
      lines.push("SEED "+seed,"P"+params.pitch+" G"+params.gap);
    } else if (mark==="specs") {
      lines.push("SEED "+seed,["EASY","MEDIUM","HARD","EXPERT"][level]+" / "+["S","M","L"][size],
        "P"+params.pitch+" G"+params.gap);
    }
    const rows=bitmap(lines);
    const pitch=Math.min(.65,Math.floor(100*Math.min(usable/rows[0].length,
      (family==="dials"?40:h-7)/rows.length))/100);
    if (pitch<.44) throw Error("The base is too small for legible text. Increase puzzle size.");
    const labeled=engraveBottom(target,rows,pitch,.6);
    parts[index]=labeled;
    // Every frame uses the same physical base. The optional display stand
    // is separate from all of the block assembly steps.
    if (family!=="blocks") for (const frame of result.walkthrough) frame.parts[index]=labeled;
    recipe.engraving={part:labeled.name,lines,pixel:pitch,depth:.6};
    result.labelIndex=index;
    result.print+=" The underside of the "+labeled.name.toLowerCase()+" carries the puzzle name and All Potential Puzzles. Check the first layers for the "+pitch+" mm strokes."+
      (mark==="specs" && family!=="roll"?" P gives pitch and G gives gap in millimeters.":"");
  }
  globalThis.identifyPuzzle=(result,recipe)=>{
    if (!PuzzleLab.engines[recipe.family].page || recipe.family==="snake") return identify(result,recipe);
    // A base with holes through it has no clear space for lettering. page.label is
    // the list of extra lines, or false for such a base.
    if (PuzzleLab.engines[recipe.family].page.label===false) return;
    try { identify(result,recipe); } catch { /* The kit stays unlabelled. */ }
  };
})();
