// Setup belongs on the matching diagram. No setup or answer is cut
// into the playing surface, and the tray has no projecting guide shelf.
(() => {
  "use strict";
  function install(result,recipe) {
    const {family,form}=recipe;
    if (!["ferry","breakwater","sliders"].includes(family)) return;
    if (form==="posts") {
      result.setupText="Point the tray notch away from you. Match the starting diagram on the challenge PDF, including the square dot tile.";
      result.print+=" "+result.setupText;
    } else if (form==="gate") {
      result.setupText="Point the tray’s V-notch away from you, toward the top of the setup PDF. "+
        "Use the starting diagram to arrange the pieces. Align the lid’s V-notch with the tray’s to check the goal.";
      result.print+=" "+result.setupText;
    } else {
      result.setupText=result.startText;
    }
  }
  globalThis.PuzzleGuides={install};
})();
