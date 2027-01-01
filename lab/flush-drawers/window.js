// The opening of one crossing as a rounded maze, in millimetres.
//
// A lane joins every two open cells that share an edge. Dead ends are round,
// wall corners are softened and the goal cell is a wider round pocket. The
// outline is centred on the window. Cell (u,v) sits at
//   x = -sx*(u-(m-1)/2)*pitch,  y = sy*(v-(m-1)/2)*pitch
// because pushing the upper bar one way carries the pin the other way through
// its window. Needs PuzzleSolid (classics/lib/solid.js).
(() => {
  "use strict";
  if (typeof require === "function" && !globalThis.PuzzleSolid) require("../../classics/lib/solid.js");

  /** rule: m*m zeros and ones. pocket: {cell, radius} or null. soft: radius of the wall corners. */
  function outline(rule, m, {pitch = 9, lane = 7, soft = 1.8, pocket = null, sx = 1, sy = 1} = {}) {
    const S = globalThis.PuzzleSolid, mid = (m - 1) / 2;
    const at = k => [-sx * ((k / m | 0) - mid) * pitch, sy * (k % m - mid) * pitch];
    const lines = [], fills = [];
    for (let k = 0; k < m * m; k++) if (rule[k]) {
      const right = k % m < m - 1 && rule[k + 1], up = k + m < m * m && rule[k + m];
      lines.push([at(k), at(k)]);
      if (right) lines.push([at(k), at(k + 1)]);
      if (up) lines.push([at(k), at(k + m)]);
      if (right && up && rule[k + m + 1]) {
        const a = at(k), b = at(k + m + 1);
        fills.push(S.rect(Math.min(a[0], b[0]), Math.min(a[1], b[1]), Math.max(a[0], b[0]), Math.max(a[1], b[1])));
      }
    }
    const discs = lines.filter(([a, b]) => a[0] === b[0] && a[1] === b[1]).map(([a]) => S.disc(a[0], a[1], lane / 2, 32));
    const halls = lines.filter(([a, b]) => a[0] !== b[0] || a[1] !== b[1]).map(([a, b]) => {
      const x = a[0] !== b[0] ? 0 : lane / 2, y = lane / 2 - x;
      return S.rect(Math.min(a[0], b[0]) - x, Math.min(a[1], b[1]) - y, Math.max(a[0], b[0]) + x, Math.max(a[1], b[1]) + y);
    });
    let open = S.union(...discs, ...halls, ...fills);
    if (pocket) open = S.union(open, S.disc(...at(pocket.cell), pocket.radius, 48));
    // Grow, then shrink. Openings keep their size and only the wall corners become round.
    return soft ? S.offset(S.offset(open, soft), -soft) : open;
  }

  const api = {outline};
  globalThis.CrossedWindow = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
