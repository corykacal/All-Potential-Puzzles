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
      posts:["Posts","Match the dominoes and dot to the goal diagram."]
    }
  };
  function engine(family,form) {
    if (form && !Object.hasOwn(forms[family]||{},form)) throw Error("Unknown physical design.");
    const original=PuzzleLab.engines[family];
    if (form==="corners") return PuzzleCorners;
    if (form==="posts") return original.posts;
    if (form==="gate") return {...original,...original.lid};
    return original;
  }

  function prepare(result,recipe) {
    const {form}=recipe;
    if (form==="gate" || form==="posts") globalThis.PuzzleReset?.orientLidTray(result);
    if (form==="grips") PuzzleGrips.build(result,recipe);
  }
  function finish(result,recipe) {
    if (recipe.form==="gate") PuzzleGates.build(result,recipe);
  }
  globalThis.PuzzleForms={forms,engine,prepare,finish};
})();
