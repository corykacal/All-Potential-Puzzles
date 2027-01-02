// Shared by the workshop and the printed challenge sheet. Describe the
// rules from the kit and its settings, without reading the solution.
(() => {
  "use strict";
  function ferry(form,params) {
    if (form==="corners") return [
      "Put the single notch at the top left. Copy Start, leaving just that corner empty.",
      "Slide one tile one square into the gap. Leave every tile flat in the tray.",
      "Slide bars along their length. A square tile can go up, down, left or right. No turning.",
      "Win when the empty square reaches the bottom right, beside the three notches. The other tiles can finish anywhere."
    ];
    const lid=form==="gate";
    const setup=(lid?"Point the V-notch away from you. ":"")+"Find P by its round hole. "+
      (params.kit==="Generated"?"Match every piece to Start.":"Place P as shown in Start. Fit the other pieces around it.");
    const slide="Slide one piece one square up, down, left or right. Keep it flat and never turn it.";
    if (lid) return [
      setup,
      "Lift out P. "+slide,
      "Make room for P in the spot shown in Win. Turn or flip P as needed and put it back.",
      "Line up the notches and lower the lid, lip down. You win if the lid sits flat with P sticking through the opening."
    ];
    return [
      setup,
      "Lift out P and set it aside. Leave all other pieces in the tray.",
      slide,
      "Win by fitting P into the spot shown in Win. You can turn or flip P before putting it back."
    ];
  }

  function breakwater(params) {
    const turn="Lift two dominoes that fill a square. Turn them together a quarter turn and put them back in that square.";
    if (params.mode==="Moving dot") return [
      "Point the V-notch away from you. Copy Start with the posts up. Find the square tile with the dot.",
      turn,
      "Or lift the dot tile, slide one domino lengthwise one square into its place and put the dot tile in the new gap.",
      "Win when the dot and every domino match the Win picture. Any domino can fill a matching spot."
    ];
    const protectedEdges=params.rule==="Protected";
    return [
      params.mode?"Point the V-notch away from you. Copy Start with the posts up. Keep the dot tile in the center.":
        "Copy Start with the posts up. Keep the center tile in place.",
      "Trace a line from a corner of the center tile straight to the rim. That edge is open if short domino ends meet all along the line.",
      protectedEdges?"Pick two dominoes that fill a square and touch no open edge. Lift and turn the pair a quarter turn in that square.":turn,
      "Keep at least one edge open after every turn. Win when every domino matches the Win picture."
    ];
  }

  function toggles(rule) {
    const check={
      Open:"Keep at least one peg on.",
      Shell:"Keep at least one peg on and at least one peg off.",
      Restricted:"Keep at least one peg on. If both rows are on, each must have exactly one on."
    };
    return [
      "Put the three notches near you. Start with all six pegs pointing toward you.",
      "Lift one tile, turn it halfway and put it back in the same pocket.",
      "Check after every turn. A peg facing the other row is on. "+check[rule],
      "Win in six turns with all six pegs pointing away from you."
    ];
  }

  globalThis.playSteps=function(result) {
    const {family,form,params}=result.recipe, {page}=PuzzleLab.engines[family];
    if (page) return page.steps(result);
    switch(family) {
      case "ferry": return ferry(form,params);
      case "breakwater": return breakwater(params);
      case "toggles": return toggles(params.rule);
      case "quilt": return [
        "Keep the tray notch at the top. Put every tile notch on the top edge, left of center.",
        params.sweeps==="Single"?"For one sweep, pick one whole row or one whole column.":
          "One sweep covers a whole row, a whole column, two neighboring rows or two neighboring columns.",
        "In rows, flip each tile top to bottom. In columns, hold its bottom-left and top-right corners and flip it over.",
        "Return each tile to its own square. No flat spins. Match every notch in Win. Aim for "+result.difficulty.value+" sweeps."
      ];
      case "loop": return [
        "Put a knob in each circle. Point each handle at its dot.",
        "Turn one knob a quarter turn.",
        "Trace the track after each turn. Go straight at crossings. If the loop skips any track, undo the turn.",
        "Win with two handles pointing at flags and the other four back at their dots."
      ];
      case "tilt": return result.layout.generated ? [
        "Put one puck on each circle. Leave the four flags clear.",
        "Lower one edge of the whole tray steeply, about 40 degrees. No diagonal tilts or lifting pucks.",
        "Wait for every puck to reach a wall. If one sticks, nudge it straight to the wall.",
        "Win when the pucks cover all four flags at once."
      ] : [
        "Keep the V-notch at the top. Put one puck in each maze to match the solid dots in Start.",
        "Tilt the whole tray steeply, about 40 degrees, by lowering one edge. Never tilt diagonally or lift a puck.",
        "Let every puck slide to a wall before the next tilt. If one sticks, nudge it the rest of the way.",
        "Win when all four pucks are resting on their rings at the same time."
      ];
      case "blackout": return [
        "Empty the tray. Set out all "+(params.count-1)+" loose plates.",
        "Turn the plates or flip them over. Stack them flat in the tray in any order.",
        "Hold the stack against a bright background. Look straight through the holes.",
        "Win when no hole goes all the way through. If you see a clear opening, try another turn or flip."
      ];
      case "roll": return result.layout.generated ? [
        "Put the die on the one-dot square with 1 on top. Any side can face you.",
        "Roll over one edge across a bridge to the next square. Press on top near that edge and push that way.",
        "You can roll back. No sliding, spinning or lifting.",
        "Win on the six-dot square with 6 on top. Only the top face counts."
      ] : [
        result.startText,
        "Tip the die over one edge to the next square. Press on top near that edge and push. Cross only where a narrow bridge joins the squares.",
        "You can roll back the way you came. Keep the die on the track. No lifting, sliding or spinning.",
        "To win, reach the three notches with "+result.layout.goal[2]+" on top and "+(7-result.layout.goal[1])+" facing you."
      ];
      case "snake": return PuzzleLab.engines.snake.page.steps(result);
      case "sliders": return [
        "Put the three notches on the right. Find bar A by its raised grip.",
        "Lay A across the tray with its grip below the top notch and level with the left notch. Match the other bars to Start.",
        "Slide one bar one square along its length. Stay in the same lane. No lifting or turning.",
        "Win when A reaches the three notches on the right. Keep A inside the tray. The other bars can finish anywhere."
      ];
      case "blocks": {
        const {pieces,box=[4,4,2]}=result.layout;
        return [
          "Lay out all "+pieces.length+" pieces. Aim for a solid "+box.join(" × ")+" block. Count the small cubes along each edge.",
          "Turn the pieces to line them up before joining them.",
          "Slide pieces or groups together in a straight line. Hold groups together by hand. Never twist or force a join.",
          "Win when all the pieces fit and all six faces are flat with no missing cubes."
        ];
      }
      case "dials": return [
        result.layout.branched?"Stand the pin by the spindle. Lower the discs over both, most notches first. Each slot runs clockwise from its round hole.":
          "Stack the discs on the spindle, most notches at the bottom and one on top. From the center, the first bend goes clockwise.",
        result.layout.branched?"Screw the large cap onto the spindle and the small cap onto the pin. Now the pin can slide but never fall out.":
          (result.recipe.fastener?"Screw on the cap. ":"")+"Line up the closed ends of the slots. Put the pin through them from above, wide end up.",
        "Turn one disc at a time by its "+(result.layout.branched?"two-horned gate":"tab")+". "+(result.layout.branched?"Push low on the pin's cap to slide it in or out where the slots let it move.":"Slide the pin toward or away from the center wherever the slots let it move."),
        (result.layout.branched?"Keep both caps on. Bring all the gates together and slide the pin out between the horns to win.":"Keep the pin upright and the stack together. Slide the pin past every rim to win. Never lift it.")
      ];
      case "relay": return [
        result.recipe.engraving?"Hold the frame flat side down. Match its cuts to the reset map. Stand the ring upright with its tips at the dot.":
          "Match the frame to Start, flat side down. Stand the ring upright with its tips between the outer two rails.",
        "Keep the gap facing the center, with one tip above the frame and one below. Use Reassemble to set up a loose ring.",
        "Slide the ring in or out, or swing it around the center. Guide the tips through gaps in the rails and spokes.",
        "Win when the whole ring is free. Never bend the ring or the frame."
      ];
      case "comb": return [
        "Put the larger post of each pair at the top left. Fill the rows ABC, DEF, GHI from top to bottom, plain letters up.",
        "Lift or place one tile at a time. Keep at most four off the tray, including any in your hand.",
        "Flip each tile. Fit both holes over the posts and lower it flat. Never force the teeth.",
        "Win with all nine underlined letters up. Every tile must change places. Old neighbors cannot share an edge."
      ];
      default: throw Error("No play instructions for "+family+".");
    }
  };
})();
