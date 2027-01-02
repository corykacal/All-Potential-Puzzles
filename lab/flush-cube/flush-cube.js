// Flush Cube as an engine for lab/engine: rules, maker, solids and moving model.
// Still missing: clicks at the stops, print files and parts that print without supports. Five stops (level 3) do not fit this size of cube.
//
//   node lab/engine/check.js lab/flush-cube 3 --level 1
//   node lab/engine/look.js lab/flush-cube 3 --poses start,win
//
// Three plates slide out of a cube along x, y and z. Plates X and Z have slits in the shape of a maze. A peg
// of plate Y runs in the maze of X, and a peg of plate X runs in the maze of Z. Stop 0 is flat, higher stops
// stick out. Rules and solver are in cube.js, the seeded maker in make.js, the plastic in flush-cube-mesh.js.
(() => {
  "use strict";
  const node = typeof require === "function";
  const C = node ? require("./cube.js") : globalThis.FlushCubeRules;
  const M = node ? require("./make.js") : globalThis.FlushCubeMaker;
  const range = n => Array.from({length: n}, (_, k) => k), xyz = ["X", "Y", "Z"], axes = ["dx", "dy", "dz"];
  const words = ["no stops", "one stop", "two stops", "three stops"];

  /** Everything about one design: parts, moving model and texts. */
  function result(design, {clearance = .35} = {}) {
    const {m, start} = design, L = globalThis.PuzzleLab, R = globalThis.PuzzleRig;
    const S = C.space(design), G = C.graph(design), path = C.solve(design, start), zero = [0, 0, 0];
    // The plate that moves first is yellow, whatever way it slides.
    const first = path.length ? path[0][0] : 0, tint = k => (k - first + 3) % 3;
    const colors = range(3).map(k => L.colors[[0, 1, 3][tint(k)]]), called = range(3).map(k => ["yellow", "blue", "red"][tint(k)]);
    const {parts, q} = globalThis.FlushCubeMesh.parts(design, {clear: clearance, colors, dark: L.dark, white: "#f6f3ea"});

    // ---- Poses. Every plate is made in the place of plate X and turned to its own axis. A peg is made on
    // the plate whose maze it runs in, and it slides with its own plate.
    const turned = k => ({rotate: k * 2 * Math.PI / 3, axis: [1, 1, 1], pivot: [0, 0, 0]}), home = new Map(design.pairs.map(([a, b]) => [b, a]));
    const members = k => [["Plate " + xyz[k], k], ["Heart " + xyz[k], k], ...(home.has(k) ? [["Peg " + xyz[k], home.get(k)]] : [])];
    const shift = (k, move) => Object.fromEntries(members(k).map(([name, frame]) => [name, {...turned(frame), ...move}]));
    const place = (k, stop, more = {}) => shift(k, {[axes[k]]: stop * q.pitch, ...more});
    const pose = at => Object.assign({Core: {}}, ...range(3).map(k => place(k, at[k])));

    // ---- Moves. A push takes one plate along its slide until a wall of a maze meets a peg.
    const set = (at, k, v) => at.map((w, i) => i === k ? v : w);
    const step = (at, k, d) => at[k] + d >= 0 && at[k] + d < m && S.out[k][C.code(S, d > 0 ? at : set(at, k, at[k] - 1))] === 1;
    const reach = (at, k, d) => { const list = []; for (let p = at; step(p, k, d);) list.push((p = set(p, k, p[k] + d))[k]); return list; };
    const say = (k, a, b) => "Push the " + called[k] + " plate " + words[Math.abs(b - a)] + " " + (b > a ? "out" : "in") + ".";
    const moves = at => range(3).flatMap(k => [-1, 1].flatMap(d => reach(at, k, d).map(to => (
      {id: "Plate " + xyz[k] + " to " + to, to: set(at, k, to), path: [{}, place(k, to)], say: say(k, at[k], to)}))));

    // ---- What a player may try that must not work
    /** A whole plate turned about a line. Line and point are given in the frame the plate is made in. */
    function tilt(k, stop, line, point, angle) {
      const world = p => range(3).map(i => p[(i - k + 3) % 3]), far = world(point);
      far[k] += stop * q.pitch;
      const turn = R.motion({rotate: angle, axis: world(line), pivot: far}), by = (a, p) => range(3).map(i => a[3 * i] * p[0] + a[3 * i + 1] * p[1] + a[3 * i + 2] * p[2]);
      return Object.fromEntries(Object.entries(place(k, stop)).map(([name, at]) => {
        const b = R.motion(at), columns = range(3).map(j => by(turn.m, range(3).map(i => b.m[3 * i + j])));
        return [name, {matrix: range(9).map(i => columns[i % 3][i / 3 | 0]), t: by(turn.m, b.t).map((x, i) => x + turn.t[i])}];
      }));
    }
    const same = (a, b) => a.every((v, i) => v === b[i]), lean = 8 * Math.PI / 180;
    function blocked(at) {
      const out = [], stop = (id, ...way) => out.push({id, path: way});
      for (const k of range(3)) for (const d of [-1, 1]) {
        const free = reach(at, k, d), to = (free.length ? free[free.length - 1] : at[k]) + d;
        stop("push the " + called[k] + " plate " + (d > 0 ? "out" : "in") + " past a wall", {}, place(k, to));
      }
      if (!same(at, start)) return out;
      // Pulling a plate off is tried once per puzzle, at home and as far out as each plate can get.
      for (const k of range(3)) for (const v of new Set([0, Math.max(...G.at.map(p => p[k]))])) {
        const here = pose(G.at.find(p => p[k] === v)), name = "the " + called[k] + " plate at stop " + v, up = axes[(k + 2) % 3], side = axes[(k + 1) % 3];
        stop("lift " + name, here, place(k, v, {[up]: 15}));
        for (const d of [-1, 1]) {
          stop("pull " + name + " sideways, way " + d, here, place(k, v, {[side]: 15 * d}));
          stop("tilt " + name + ", end " + d, here, tilt(k, v, [0, -d, 0], [d > 0 ? 0 : q.S, 0, q.W], lean));
          stop("swing " + name + ", way " + d, here, tilt(k, v, [0, 0, d], [q.W / 2, q.W / 2, 0], lean));
          stop("twist " + name + ", way " + d, here, tilt(k, v, [d, 0, 0], [0, d > 0 ? 0 : q.W, q.W], lean));
        }
      }
      return out;
    }

    const solution = path.map(([k, , to]) => "Plate " + xyz[k] + " to " + to);
    const startText = "Start: " + range(3).map(k => called[k] + " plate " + (start[k] ? "out " + words[start[k]] : "flat")).join(", ") + ".";
    const rig = {start: start.slice(), solution, won: at => same(at, zero), pose, moves, blocked, show: {start: pose(start), win: pose(zero)},
      together: xyz.map(n => ["Plate " + n, "Heart " + n]), built: () => parts.map(p => R.posed(p, pose(zero)[p.name]))};
    return {layout: {stops: m, start, lanes: design.lanes, path}, parts, rig, walkthrough: R.walkthrough(parts, rig, {start: startText, end: "You win."}),
      path: solution, startText, winText: "All three plates are flat, the block is a cube and the heart is whole.", setupText: startText,
      metric: [G.depth, "pushes"], secondary: [G.size, "positions"], difficulty: {metric: "pushes", value: path.length, unit: "pushes"},
      difficultyNote: "Pushes in the shortest solution. A push may cover several stops.",
      rules: "Push one plate at a time by its big knob. A peg of the yellow, blue or red plate runs in the slits of another plate and stops it. Make a cube.",
      print: "Print flat as placed. A few spots still need supports. Glue the white pieces into the plates. Slide the plates on, then glue the pegs in through the slits.",
      solution: path.map(([k, a, b]) => called[k] + " " + (b > a ? "out " : "in ") + Math.abs(b - a)).join(", "), reusable: true};
  }

  PuzzleLab.engines["flush-cube"] = {
    title: "Flush Cube", subtitle: "Make it a cube", fields: [], printFields: [["clearance", "Gap per side (mm)", .25, .5, .05]],
    defaults: () => ({clearance: .35}),
    build: (params, level, seed) => {
      if (M.LEVELS[level].m > 4) throw Error("Five stops leave walls of 0.2 mm between the slits. Use level 0, 1 or 2");
      return result(M.make(M.LEVELS[level], seed), params);
    },
    page: {
      note: "The closed cube is the goal. Scramble it by pushing plates out, then hand it on.",
      steps: () => ["Push one plate at a time by its big knob.", "Look at the pegs. A peg has the colour of the plate that carries it, and it can only follow the slit.",
        "You win when the block is a cube and the white heart is whole."],
      info: r => r.metric[0] + " pushes · 3 plates",
      kit: () => "The core stays. A new puzzle needs two new plates."
    }
  };
  globalThis.FlushCube = {result};
  if (typeof module === "object" && module.exports) module.exports = globalThis.FlushCube;
})();
