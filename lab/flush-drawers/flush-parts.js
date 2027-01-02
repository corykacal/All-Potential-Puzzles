// Unfinished: the lid has no lock yet, edges are square, no socket rings, no click at the stops, no test file.
//
// The printable solids of Flush, in millimetres.
//
// A tray, two identical lower bars with two pegs each, two upper bars with two
// mazes each, and one lid. Lower bars slide front to back between the walls of
// the tray. Upper bars slide left to right between three deep rails under the
// lid. At home every bar end is level with the frame and every peg stands in
// the round socket in the middle of its maze.
//
// World axes: x right, y away from the player, z up. Heights are whole 0.2 mm
// layers. Needs PuzzleSolid and CrossedWindow, and works in the browser and Node.
(() => {
  "use strict";
  if (typeof require === "function" && !globalThis.CrossedWindow) require("./window.js");
  const G = globalThis.PuzzleGeometry, S = globalThis.PuzzleSolid;

  /** Print settings. Anything here can be overridden by the third argument of parts(). */
  const defaults = {
    pitch: 9, lane: 7, pin: 5.4, soft: 1.8, // one stop, width of a maze lane, thickness of a peg, radius of maze corners
    socket: 5,          // radius of the round home pocket
    rim: 4, rib: 7,     // bar beside a maze, wall between two bars
    edge: 14, strip: 10.5, lip: 1.8, // frame outside the bars, lid across the bar ends, lid over the long sides of the upper bars
    clear: .35, lift: .4, // sliding gap on each side, and above
    floor: 2.4, low: 7, high: 5, cover: 3, // heights of tray floor, lower bar, upper bar and lid
    bite: 12, deep: 8   // radius and depth of the finger notches
  };

  /** Every dimension that follows from a kit and the print settings. */
  function frame(kit, settings = {}) {
    const q = {...defaults, ...settings, sx: 1, sy: 1, nx: kit.nx, ny: kit.ny, m: kit.m};
    const mid = (q.m - 1) / 2;
    if (kit.home.some(h => h !== mid)) throw Error("Flush needs every home stop in the middle");
    q.W = (q.m - 1) * q.pitch + q.lane;       // one maze
    q.B = q.W + 2 * q.rim;                    // width of every bar
    q.S = q.B + q.rib + 2 * q.clear;          // from one bar to the next
    q.Lx = (q.ny * q.S - q.rib) / 2; q.Ly = (q.nx * q.S - q.rib) / 2; // inner faces of the outer walls
    q.Hx = q.Lx + q.edge; q.Hy = q.Ly + q.edge; // outer faces of the frame and ends of the bars
    q.zA = q.floor + q.lift + q.low;          // top of the tray walls
    q.zB = q.zA + q.high + q.lift;            // underside of the lid
    q.top = q.zB + q.cover;
    q.peg = q.lift + q.high + 1.4;            // height of a peg above its bar
    q.cx = Array.from({length: q.ny}, (_, j) => (j - (q.ny - 1) / 2) * q.S);
    q.cy = Array.from({length: q.nx}, (_, i) => ((q.nx - 1) / 2 - i) * q.S);
    return q;
  }

  const range = n => Array.from({length: n}, (_, i) => i);
  const plate = (x, y, r) => [G.rectangle(2 * x, 2 * y, r)];

  /** The notch a finger reaches into at each bar end. */
  function bites(q) {
    const back = q.bite - q.deep;
    return S.union(...q.cx.flatMap(x => [-1, 1].map(s => S.disc(x, s * (q.Hy + back), q.bite))),
      ...q.cy.flatMap(y => [-1, 1].map(s => S.disc(s * (q.Hx + back), y, q.bite))));
  }

  function tray(q) {
    const outer = S.difference(plate(q.Hx, q.Hy, 5), bites(q));
    const channels = q.cx.map(x => S.rect(x - q.B / 2 - q.clear, -q.Hy - 1, x + q.B / 2 + q.clear, q.Hy + 1));
    return S.layers([{z0: 0, z1: q.floor, region: outer}, {z0: 0, z1: q.zA, region: S.difference(outer, ...channels)}]);
  }

  function lower(q) {
    const body = plate(q.B / 2, q.Hy, 2), pegs = S.union(...q.cy.map(y => S.disc(0, y, q.pin / 2, 48)));
    return S.layers([{z0: 0, z1: q.low, region: body}, {z0: 0, z1: q.low + q.peg, region: pegs}]);
  }

  /** One upper bar as printed. rules lists its mazes from left to right. */
  function upper(q, rules, home) {
    const open = rules.map((rule, j) => S.transform(globalThis.CrossedWindow.outline(rule, q.m,
      {pitch: q.pitch, lane: q.lane, soft: q.soft, pocket: {cell: home, radius: q.socket}}), {dx: q.cx[j]}));
    return S.layers([{z0: 0, z1: q.high, region: S.difference(plate(q.Hx, q.B / 2, 2), ...open)}]);
  }

  /** The lid as assembled. It is printed on its flat top. */
  function lid(q) {
    const outer = S.difference(plate(q.Hx, q.Hy, 5), bites(q)), x = q.Hx - q.strip, y = q.B / 2 - q.lip;
    const open = q.cy.map(c => S.transform(plate(x, y, 3), {dy: c}));
    const channels = q.cy.map(c => S.rect(-q.Hx - 1, c - q.B / 2 - q.clear, q.Hx + 1, c + q.B / 2 + q.clear));
    return S.layers([{z0: q.zA, z1: q.zB, region: S.difference(outer, ...channels)}, {z0: q.zB, z1: q.top, region: S.difference(outer, ...open)}]);
  }

  /** Put a mesh built around the origin at its assembled pose. */
  function place(name, role, index, mesh, color, {x = 0, y = 0, z = 0, rotate = 0, invert = false} = {}) {
    const b = G.bounds(mesh.v), c = b.lo.map((v, k) => (v + b.hi[k]) / 2);
    if (invert) { c[1] *= -1; c[2] *= -1; }
    const s = Math.sin(rotate), k = Math.cos(rotate);
    return {...G.part(name, mesh, color, [c[0] * k - c[1] * s + x, c[0] * s + c[1] * k + y, c[2] + z], rotate, invert), role, index};
  }

  const poses = [{}, {invert: true}, {invert: true, rotate: Math.PI}, {rotate: Math.PI}];
  const colors = {tray: "#394e61", lower: "#eeaa3d", upper: "#3b6c91", lid: "#394e61"};

  function parts(kit, level = 0, settings = {}) {
    const q = frame(kit, settings), setup = kit.levels?.[level], out = [];
    const home = kit.home[0] * q.m + kit.home[q.nx], name = (word, n, k) => n > 1 ? word + " " + "ABCDEF"[k] : word;
    out.push(place("Tray", "tray", null, tray(q), colors.tray));
    const bar = lower(q);
    for (const j of range(q.ny)) out.push(place(name("Lower bar", q.ny, j), "lower", j, bar, colors.lower, {x: q.cx[j], z: q.floor + q.lift / 2}));
    for (const i of range(q.nx)) {
      const turn = poses[setup?.pose[i] ?? 0];
      out.push(place(name("Upper bar", q.nx, i), "upper", i, upper(q, kit.bars[i].rules, home), colors.upper,
        {...turn, y: q.cy[i], z: q.zA + q.lift / 2 + (turn.invert ? q.high : 0)}));
    }
    const shut = lid(q), flip = {v: shut.v.map(([x, y, z]) => [x, -y, -z]), f: shut.f};
    out.push(place("Lid", "lid", null, flip, colors.lid, {invert: true}));
    return {parts: out, q};
  }

  const api = {parts, frame, defaults};
  globalThis.FlushParts = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
