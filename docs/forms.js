// Physical versions share the same challenge wherever the move rules agree.
(() => {
  "use strict";
  const forms={
    ferry:{
      corners:["Corner Run","Slide the gap from the single notch to the opposite corner."],
      freight:["Freight","Lift the smooth cargo key, slide the ribbed crates and dock the key at the other berth."],
      gate:["Gate","Make space for the tall key. The lid fits only over the target position."]
    },
    breakwater:{
      harbor:["Harbor","Turn lighthouse pairs to match the chart. Keep an escape route open for the tugboat."],
      switches:["Switchboard","Rotate pairs of switches. Keep a straight line of joins open from the center ring to an edge."],
      canopy:["Canopy","Keep an escape route open. Match every post to a hole in the lid."]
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
    if (form==="freight") PuzzleCargo.build(result,recipe);
    if (!["harbor","canopy"].includes(form)) return;
    if (form==="harbor") PuzzleHarbor.build(result,recipe);
    // Just one playable gauge. Keep the large-puck experiment in the
    // original research kit, where both gauges are part of the question.
    const boat=form==="harbor", pawn=boat?"tugboat":"puck";
    const active=parts=>parts.filter(p=>p.name!=="Large puck");
    result.parts=active(result.parts);
    for (const frame of result.walkthrough) {
      frame.parts=active(frame.parts);
      frame.caption=frame.caption.replaceAll("small puck",pawn);
    }
    result.startText="Fill the outlines with pairs. Put the "+pawn+" on the center square.";
    result.winText=boat?"Match the chart and slide the tugboat out between the lighthouses.":
      "Match the post pattern and check that the puck still has a way out.";
    result.rules="Turn two parallel tiles together by a quarter turn inside their 2 × 2 square. "+
      "Set the "+pawn+" aside to turn a pair, then check that it can still slide from the center to at least one edge. "+
      (recipe.params.rule==="Protected"?"Leave every currently open edge untouched when turning a pair. ":"")+
      (boat?"Match the chart and sail out.":"Fit the lid over all posts to check the pattern.");
    result.print="Print the tiles upright. Keep the plain square at the center. Slide the "+pawn+
      " flat to check an exit. If tile seams catch, check the path against the diagram.";
  }
  function finish(result,recipe) {
    if (recipe.form==="switches") PuzzleSwitches.build(result,recipe);
    if (recipe.form==="gate" || recipe.form==="canopy") PuzzleGates.build(result,recipe);
  }
  globalThis.PuzzleForms={forms,engine,prepare,finish};
})();
