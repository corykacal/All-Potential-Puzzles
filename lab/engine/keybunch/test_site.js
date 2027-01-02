// The Key Bunch of the website must be as safe as the one on the workbench.
//   node lab/engine/keybunch/test_site.js
// docs/keybunch.js and docs/keybunch-mesh.js are copies with small changes for the page.
// A copy left behind can print keys that come apart by a short cut on a loose printer.
"use strict";
const assert=require("node:assert/strict"),{load}=require("../load.js");
// These two seeds once gave keys with no way out, unless the ring tips.
for (const seed of [2749,8558]) {
  let slides; try { slides=load("keybunch",{level:3,seed}).result.slides; } catch (e) { slides=e.message; }
  assert.ok(Number.isFinite(slides),"the website builds no puzzle from Expert seed "+seed+": "+slides);
}
assert.ok(globalThis.KeyBunch.ready,"docs/keybunch.js cuts keys that were never tried as a loose print. Copy the key sets from lab/engine/keybunch/keybunch.js");
process.argv.push("--site");
require("./test.js");
