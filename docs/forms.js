// Physical versions share the same challenge wherever the move rules agree.
(() => {
  "use strict";
  const forms={
    ferry:{
      corners:["Corner gap","Slide the gap from the single notch to the opposite corner."],
      grips:["Grips","Lift the smooth key. Slide the ribbed pieces to make room for it at the goal."],
      gate:["Key lid","Make space for the tall key. The lid fits over the target position."]
    },
    breakwater:{
      lid:["Canopy","Keep a path open for the puck. Match every post to a hole in the lid."]
    }
  };
  // Open archived recipes without listing retired designs in the workshop.
  Object.defineProperties(forms.breakwater,{
    posts:{value:["Posts","Keep a path open for the puck."]},
    switches:{value:["Rails","Keep a line of joins open to the edge."]}
  });
  function engine(family,form) {
    if (form && !Object.hasOwn(forms[family]||{},form)) throw Error("Unknown physical design.");
    const original=PuzzleLab.engines[family];
    if (form==="corners") return PuzzleCorners;
    if (form==="gate") return {...original,...original.lid};
    if (form==="switches")
      return {...original,printFields:original.printFields.filter(([key])=>!["post","rise"].includes(key))};
    return original;
  }

  function prepare(result,recipe) {
    const {form}=recipe;
    if (form==="gate" || form==="lid") globalThis.PuzzleReset?.orientLidTray(result);
    if (form==="grips") PuzzleGrips.build(result,recipe);
    if (!["posts","lid"].includes(form)) return;
    // Just one playable gauge. Keep the large-puck experiment in the
    // original research kit, where both gauges are part of the question.
    const check=form==="lid";
    // Recess the center ring so the loose gauge can slide in every direction.
    if (check) {
      const G=PuzzleGeometry, {pitch:p,gap}=recipe.params;
      const edge=G.circle(1,48).map(([x,y])=>{
        const s=(p-gap)/2/Math.max(Math.abs(x),Math.abs(y));
        return [x*s,y*s];
      });
      const outer=G.circle(.34*p,48), inner=G.circle(.23*p,48);
      const center=G.part("Center",G.loft([edge,0],[edge,3.6],[outer,3.6],[outer,2.9],
        [inner,2.9],[inner,3.6]),PuzzleLab.colors[0],[0,0,4.2]);
      for (const parts of [result.parts,...result.walkthrough.map(s=>s.parts)])
        parts[parts.findIndex(a=>a.name==="Center")]=center;
    }
    const active=parts=>parts.filter(p=>p.name!=="Large puck");
    result.parts=active(result.parts);
    for (const frame of result.walkthrough) {
      frame.parts=active(frame.parts);
      frame.caption=frame.caption.replaceAll("small puck","puck");
    }
    result.startText=check?"Point the tray notch away from you. Match the PDF start pattern. Set the square ring tile in the center and place the puck on it.":
      "Set the square tile in the center and put the puck on it. Match the dominoes to the starting pattern.";
    result.winText=!check?"Match the pattern and slide the puck out between the posts.":
      "Match the post pattern and check that the puck still has a way out.";
    result.rules="An edge is open if the puck can slide from the center to it between the posts without lifting. "+
      "Set the puck aside. Lift two parallel tiles that fill a 2 × 2 square and turn them together a quarter turn in that square. "+
      (recipe.params.rule==="Protected"?"The square cannot touch an edge that was open before the turn. ":"")+
      "Return the puck to the center. If no edge is open, undo the turn. "+
      (check?"To win, match the goal, remove the puck and line up both notches. The lid should sit flat over every post.":"Match the pattern, then slide the puck out.");
    result.print="Print the tiles upright. Keep the plain square at the center. Slide the puck flat to check an exit. If tile seams catch, check the path against the diagram.";
  }
  function finish(result,recipe) {
    if (recipe.form==="switches") PuzzleSwitches.build(result,recipe);
    if (recipe.form==="gate" || recipe.form==="lid") PuzzleGates.build(result,recipe);
    if (recipe.form==="posts") PuzzleEscape.build(result,recipe);
  }
  globalThis.PuzzleForms={forms,engine,prepare,finish};
})();
