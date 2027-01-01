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
      posts:["Posts","Turn pairs to match the pattern. Keep a path open for the puck."],
      switches:["Rails","Turn pairs of rails. Keep a straight line of joins open from the center ring to an edge."],
      lid:["Post lid","Keep a path open for the puck. Match every post to a hole in the lid."]
    }
  };
  function engine(family,form) {
    if (form && !Object.hasOwn(forms[family]||{},form)) throw Error("Unknown physical design.");
    const original=PuzzleLab.engines[family];
    if (form==="corners") return PuzzleCorners;
    if (form==="switches")
      return {...original,printFields:original.printFields.filter(([key])=>!["post","rise"].includes(key))};
    return original;
  }

  function prepare(result,recipe) {
    const {form}=recipe;
    if (form==="grips") PuzzleGrips.build(result,recipe);
    if (!["posts","lid"].includes(form)) return;
    // Just one playable gauge. Keep the large-puck experiment in the
    // original research kit, where both gauges are part of the question.
    const check=form==="lid";
    const active=parts=>parts.filter(p=>p.name!=="Large puck");
    result.parts=active(result.parts);
    for (const frame of result.walkthrough) {
      frame.parts=active(frame.parts);
      frame.caption=frame.caption.replaceAll("small puck","puck");
    }
    result.startText="Set the square tile in the center and put the puck on it. Match the dominoes to the starting pattern.";
    result.winText=!check?"Match the pattern and slide the puck out between the posts.":
      "Match the post pattern and check that the puck still has a way out.";
    result.rules="Turn two parallel tiles together by a quarter turn inside their 2 × 2 square. "+
      "Set the puck aside to turn a pair, then check that it can still slide from the center to at least one edge. "+
      (recipe.params.rule==="Protected"?"Leave every currently open edge untouched when turning a pair. ":"")+
      (check?"Fit the lid over all posts to check the pattern.":"Match the pattern, then slide the puck out.");
    result.print="Print the tiles upright. Keep the plain square at the center. Slide the puck flat to check an exit. If tile seams catch, check the path against the diagram.";
  }
  function finish(result,recipe) {
    if (recipe.form==="switches") PuzzleSwitches.build(result,recipe);
    if (recipe.form==="gate" || recipe.form==="lid") PuzzleGates.build(result,recipe);
    if (recipe.form==="posts") PuzzleEscape.build(result,recipe);
  }
  globalThis.PuzzleForms={forms,engine,prepare,finish};
})();
