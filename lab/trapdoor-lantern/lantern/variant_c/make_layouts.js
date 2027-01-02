// Writes one layout per level, and a timing log for a few more seeds.
const G = require("./lantern_c.js"), fs = require("fs");
const seeds = process.argv.slice(2).map(Number), log = [];
for (const s of seeds) for (let lv = 0; lv < 4; lv++) { const t = Date.now(); let L; try { L = G.generate(s, lv); } catch (e) { console.log(s, lv, String(e)); continue; } const ms = Date.now() - t, R = G.report(L);
  fs.writeFileSync(`${__dirname}/layouts/seed${s}_${L.levelName.toLowerCase()}.json`, JSON.stringify({ ...L, report: R }));
  console.log(`s${s} ${L.levelName} ${L.clicks}c ${L.hands}h load ${R.loadHands} flipped ${R.flippedLoadHands} drops ${R.gemDropsAtHand} comp ${R.component} choice ${R.movablePartsMean} idle ${R.idleFeatures}/${R.features} ${ms}ms`); }
