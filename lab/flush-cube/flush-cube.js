// Flush Cube as an engine for lab/engine: rules, maker, solids and moving model.
// Still missing: this file and the mesh show the first version and do not fit the lanes of make.js yet.
//
//   node lab/engine/check.js lab/flush-cube 42 --level 1
//   node lab/engine/look.js lab/flush-cube 42 --poses start,win
//
// Three bars run along x, y and z. Each has a maze cut through it and a peg
// that runs in the maze of the bar before it: the y peg in the x bar, the z peg
// in the y bar, the x peg in the z bar. Stop 0 is flat, higher stops stick out.
// Rules and solver are in cube.js, the seeded maker in make.js, the plastic in
// flush-cube-mesh.js.
(() => {
  "use strict";
  const node = typeof require === "function";
  const C = node ? require("./cube.js") : globalThis.FlushCubeRules;
  const M = node ? require("./make.js") : globalThis.FlushCubeMaker;
  const range = n => Array.from({length: n}, (_, k) => k), third = 2 * Math.PI / 3, degree = Math.PI / 180;
  const words = ["no stops", "one stop", "two stops", "three stops", "four stops", "five stops"];
  const axes = ["dx", "dy", "dz"];

  /** Everything about one design: parts, moving model and texts. */
  function result(design, {clearance = .3} = {}) {
    const {m, rule, start} = design, G = C.graph(design), path = C.solve(design, start, G), zero = [0, 0, 0];
    // The bar that moves first is yellow, whatever axis it lies on.
    const first = path.length ? path[0][0] : 0, tint = k => (k - first + 3) % 3;
    const L = globalThis.PuzzleLab, colors = range(3).map(k => L.colors[[0, 1, 3][tint(k)]]), called = range(3).map(k => ["yellow", "blue", "red"][tint(k)]);
    const {parts, q} = globalThis.FlushCubeMesh.parts(rule, m, {clear: clearance, colors, dark: L.dark}), xyz = ["X", "Y", "Z"];

    // ---- Poses. Every part is made in the x place and turned to its own axis.
    const turned = k => ({rotate: k * third, axis: [1, 1, 1], pivot: [0, 0, 0]});
    const both = (k, pose) => ({["Bar " + xyz[k]]: pose, ["Peg " + xyz[k]]: pose});
    const place = (k, stop, more = {}) => both(k, {...turned(k), [axes[k]]: stop * q.pitch, ...more});
    const pose = at => Object.assign({}, ...range(3).map(k => ({["Cover " + xyz[k]]: turned(k), ...place(k, at[k])})));
    const set = (at, k, v) => at.map((w, i) => i === k ? v : w);
    const legal = at => at.every(v => v >= 0 && v < m) && design.pairs.every(([a, b], i) => rule[i][at[a] * m + at[b]]);
    const say = (k, a, b) => "Push the " + called[k] + " bar " + words[Math.abs(b - a)] + " " + (b > a ? "out" : "in") + ".";

    function moves(at) {
      const out = [];
      at.forEach((v, k) => {
        for (const d of [-1, 1]) for (let to = v + d; legal(set(at, k, to)); to += d)
          out.push({id: "Bar " + xyz[k] + " to " + to, to: set(at, k, to), path: [{}, place(k, to)], say: say(k, v, to)});
      });
      return out;
    }

    // ---- What a player may try that must not work
    /** A bar with its peg at a stop, then tilted about a line given in the frame of that bar. */
    function tilt(k, stop, line, pivot, angle) {
      const spin = list => { const o = [0, 0, 0]; list.forEach((x, i) => { o[(i + k) % 3] = x; }); return o; };
      const base = globalThis.PuzzleRig.motion({...turned(k), [axes[k]]: stop * q.pitch}), far = spin(pivot);
      far[k] += stop * q.pitch;
      const turn = globalThis.PuzzleRig.motion({rotate: angle, axis: spin(line), pivot: far}), by = (a, p) => range(3).map(i => a[3 * i] * p[0] + a[3 * i + 1] * p[1] + a[3 * i + 2] * p[2]);
      const columns = range(3).map(j => by(turn.m, range(3).map(i => base.m[3 * i + j])));
      return both(k, {matrix: range(9).map(i => columns[i % 3][i / 3 | 0]), t: by(turn.m, base.t).map((x, i) => x + turn.t[i])});
    }
    const same = (a, b) => a.every((v, i) => v === b[i]);
    /** One reachable position for every bar and stop. */
    const stands = range(3).flatMap(k => range(m).map(v => [k, v, G.at.find(at => at[k] === v)])).filter(s => s[2]);
    function blocked(at) {
      const out = [], stop = (id, ...way) => out.push({id, path: way});
      // A push goes on until a maze wall meets a peg. Try one stop further.
      at.forEach((v, k) => {
        for (const d of [-1, 1]) {
          let to = v + d;
          while (legal(set(at, k, to))) to += d;
          stop("push the " + called[k] + " bar " + (d > 0 ? "out" : "in") + " past a wall", {}, place(k, to));
        }
      });
      if (!same(at, start)) return out;
      // The rest is tried once, each bar at every stop it can reach.
      for (const [k, v, where] of stands) {
        const here = pose(where), name = "the " + called[k] + " bar at stop " + v, up = axes[(k + 2) % 3], side = axes[(k + 1) % 3];
        for (const d of [-1, 1]) {
          stop("pull " + name + (d > 0 ? " off the block" : " into the block"), here, place(k, v, {[up]: 15 * d}));
          stop("pull " + name + " sideways, " + (d > 0 ? "inwards" : "outwards"), here, place(k, v, {[side]: 15 * d}));
          stop("pull " + name + (d > 0 ? " right out" : " right through"), here, place(k, v + d * 20));
          // Tilt it about either end and twist it about its own length.
          const steps = range(9), end = d > 0 ? 0 : q.S, which = d > 0 ? "inner" : "outer";
          stop("tilt " + name + " about its " + which + " end", here, ...steps.map(i => tilt(k, v, [0, -d, 0], [end, 0, q.W + q.T / 2], i * degree)));
          stop("swing " + name + " about its " + which + " end", here, ...steps.map(i => tilt(k, v, [0, 0, d], [end, q.W / 2, 0], i * degree)));
          stop("twist " + name + (d > 0 ? " one way" : " the other way"), here, ...steps.map(i => tilt(k, v, [d, 0, 0], [0, q.W / 2, q.W + q.T / 2], i * degree)));
        }
      }
      return out;
    }

    const solution = path.map(([k, , to]) => "Bar " + xyz[k] + " to " + to);
    const startText = "Start: " + range(3).map(k => called[k] + " bar " + (start[k] ? "out " + words[start[k]] : "flat")).join(", ") + ".";
    const winText = "All three bars are flat and the block is a cube.";
    const rig = {start: start.slice(), solution, won: at => same(at, zero), pose, moves, blocked,
      show: {start: pose(start), win: pose(zero)}, press: {"Cover*|Bar*": clearance + q.click + .05},
      built: () => parts.map(p => globalThis.PuzzleRig.posed(p, pose(zero)[p.name]))};
    return {layout: {stops: m, start, rule, path}, parts, rig, walkthrough: globalThis.PuzzleRig.walkthrough(parts, rig, {start: startText, end: "You win."}),
      path: solution, startText, winText, setupText: startText, metric: [G.depth, "pushes"], secondary: [G.size, "positions"],
      difficulty: {metric: "pushes", value: path.length, unit: "pushes"}, difficultyNote: "Pushes in the shortest solution. A push may cover several stops.",
      rules: "Push one bar at a time, in or out. The peg on each bar runs in the maze of another bar. Make all three bars flat.",
      print: "Print flat as placed, without supports. Glue the three covers to the block. Slide the bars in, then press the pegs in through the windows. A new puzzle needs only three new bars.",
      solution: path.map(([k, a, b]) => called[k] + " " + (b > a ? "out " : "in ") + Math.abs(b - a)).join(", "), reusable: true};
  }

  PuzzleLab.engines["flush-cube"] = {
    title: "Flush Cube", subtitle: "Make it a cube", fields: [],
    printFields: [["clearance", "Gap per side (mm)", .15, .6, .05]],
    defaults: () => ({clearance: .3}),
    build: (params, level, seed) => result(M.make(M.LEVELS[level], seed), params),
    page: {
      note: "The closed cube is the goal. Scramble it by pushing bars out, then hand it on.",
      steps: () => ["Push one bar at a time, in or out. It clicks at every stop.",
        "A peg on each bar runs in the maze of another bar. Look through the windows to see what holds a bar.",
        "You win when nothing sticks out and the block is a cube.",
        "To play again, push the bars out at random, or set the start from the picture."],
      info: r => r.metric[0] + " pushes · 3 bars",
      kit: () => "The block, covers and pegs stay. A new puzzle needs three new bars."
    }
  };
  globalThis.FlushCube = {result};
  if (typeof module === "object" && module.exports) module.exports = globalThis.FlushCube;
})();
