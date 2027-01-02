// The page's scripts in Node, in the order the page loads them. Used by the test.
"use strict";
const docs = "../../../docs/";
module.exports = (from = docs) => {
  for (const f of ["geometry", "solid", "core", "rig"]) require(from + f + ".js");
  globalThis.CrossedRules = require("../rules.js"); globalThis.CrossedWindow = require("../window.js");
  require("../drawers-parts.js");
  globalThis.DrawersKits = require("../kits-drawers.json");
  require("./drawers.js");
  return globalThis.PuzzleLab;
};
