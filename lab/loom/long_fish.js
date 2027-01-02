// Long fish: how long the way out of a Loom card can get, and cards that reach it.
// Still missing: fish of a wished length in the printed form. The proofs are in research/puzzles/loom_length.md.
(() => {
  "use strict";
  const R = typeof require === "function" ? require("./rules.js") : globalThis.LoomRules, {range} = R;
  const sum = list => list.reduce((a, b) => a + b, 0);

  // ---- The limit ------------------------------------------------------------
  // A lane is a longest open run of cells in one row. As long as every float stays in its lane, one push
  // takes the card to any stop these lanes share. So a shortest solution never comes back to a set of
  // lanes, and it makes at most one push of the card in each: at most 2 * sets - 1 pushes.

  /** The sets of lanes a player can reach. Each one is counted where the card cannot step further back. */
  function sets(p) {
    const g = R.space(p);
    return R.graph(p, g).at.filter(at => !(g.free[R.code(g, at)] & 1)).length;
  }

  // ---- Cards that reach it ----------------------------------------------------

  /** Opens a corridor along straight lines from corner to corner. Columns -1 and length are beside the card. */
  function carve({length, rows}, corners) {
    const across = new Uint8Array(rows * (length + 1)), down = new Uint8Array((rows - 1) * length);
    for (const way of corners) way.forEach(([x, y], i) => {
      if (!i) return;
      const [u, v] = way[i - 1];
      for (let c = Math.min(x, u); c < Math.max(x, u); c++) across[y * (length + 1) + c + 1] = 1;
      for (let r = Math.min(y, v); r < Math.max(y, v); r++) down[r * length + x] = 1;
    });
    return R.draw({length, rows, across, down});
  }
  /** The corners of a serpentine: along the first row to column far, back along the second to near, and so on. */
  const folds = (rows, near, far) => rows.slice(1).flatMap((y, i) => { const x = i % 2 ? near : far; return [[x, rows[i]], [x, y]]; });

  /** Every float in a band of its own with an odd number of lanes. The folds of each float lie one stop
   *  inside those of the float before it, so it has to run its whole serpentine for every lane of that one. */
  function nested(lanes, gap = 0) {
    const k = lanes.length, rods = range(k).map(i => i * gap), first = Math.max(0, gap - 1) * (k - 1), length = first + 2 * k;
    const top = lanes.map((_, i) => sum(lanes.slice(0, i)));
    return {rods, start: top, map: carve({length, rows: sum(lanes)}, lanes.map((m, i) => {
      const rows = range(m).map(r => top[i] + r), x = first + i - rods[i];
      return [[-1, top[i]], ...folds(rows, x, x + 2 * (k - i) - 1), [length, rows[m - 1]]];
    }))};
  }

  /** One corridor for all floats: serpentines over all rows side by side, the rods one serpentine apart.
   *  Floats next to each other are always in serpentines of different width, one inside the other. */
  function train(floats, rows, parts = floats) {
    const wide = 2 * floats, length = wide * parts, way = [[-1, 0]];
    for (const s of range(parts)) way.push(...folds(range(rows).map(r => s % 2 ? rows - 1 - r : r), s * wide + s % floats, (s + 1) * wide - 1 - s % floats));
    return {rods: range(floats).map(i => i * wide), start: Array(floats).fill(0), map: carve({length, rows}, [[...way, [length, parts % 2 ? rows - 1 : 0]]])};
  }

  /** The fewest pushes the proofs give for the two families. */
  const nestedPushes = lanes => 2 * lanes.reduce((a, b) => a * b, 1) - 1;
  const trainPushes = (floats, rows, parts = floats) =>
    2 * (sum(range(parts + floats - 1).map(p => rows ** Math.min(p + 1, floats, parts, parts + floats - 1 - p))) - (parts + floats - 2)) - 1;

  const api = {sets, carve, nested, train, nestedPushes, trainPushes};
  globalThis.LoomLong = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
