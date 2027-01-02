// Flush as an engine for lab/engine: one level with its rules, solids and moving model.
//
//   node lab/engine/check.js lab/flush-drawers/flush 0 --level 3
//   node lab/engine/look.js lab/flush-drawers/flush 0 --poses start,win --out FILE
//
// The seed picks a kit from ../kits-flush.json and the level picks one of the
// four settings of that kit. All four use the same prints. The rule and the
// shortest solution come from ../rules.js, the solids from ../flush-parts.js.
(() => {
  "use strict";
  const node = typeof require === "function";
  const R = node ? require("../rules.js") : globalThis.CrossedRules;
  const P = node ? require("../flush-parts.js") : globalThis.FlushParts;
  const kits = node ? require("../kits-flush.json") : globalThis.FlushKits;

  const bars = ["back", "front", "left", "right"], count = ["no", "one stop", "two stops", "three stops", "four stops"];
  const corner = ["front left", "back left", "front right", "back right"], turn = Math.PI, degree = turn / 180;
  const range = n => Array.from({length: n}, (_, k) => k);

  function build(params, level, seed) {
    const kit = kits[seed % kits.length], l = kit.levels[level], design = R.design(kit, level), solved = R.solve(design);
    const made = P.parts(kit, level, {clear: params.clearance}), {q} = made, {nx, ny, m, home} = design, n = nx + ny, mid = (m - 1) / 2;
    const names = [...range(nx).map(i => "Upper bar " + "AB"[i]), ...range(ny).map(j => "Lower bar " + "AB"[j])];
    const shift = (i, stops) => (i < nx ? {dx: stops * q.pitch} : {dy: stops * q.pitch});
    // The solids come with every bar at home. The engine wants them at the start.
    const parts = made.parts.map(p => {
      const i = names.indexOf(p.name), by = i < 0 ? {} : shift(i, design.start[i] - mid);
      return {...p, center: [p.center[0] + (by.dx || 0), p.center[1] + (by.dy || 0), p.center[2]]};
    });

    // ---- Poses, counted from the start
    const place = (i, stop, more = {}) => ({[names[i]]: {...shift(i, stop - design.start[i]), ...more}});
    const pose = at => Object.assign({}, ...at.map((v, i) => place(i, v)));
    const set = (at, i, v) => at.map((w, k) => k === i ? v : w);
    const legal = at => at.every(v => v >= 0 && v < m) && range(nx).every(i => range(ny).every(j => design.rule[i * ny + j][at[i] * m + at[nx + j]]));
    const way = (i, d) => i < nx ? (d > 0 ? "to the right" : "to the left") : d > 0 ? "away from you" : "towards you";

    function moves(at) {
      const out = [];
      at.forEach((v, i) => {
        for (const d of [-1, 1]) for (let to = v + d; legal(set(at, i, to)); to += d)
          out.push({id: names[i] + " to " + to, to: set(at, i, to), path: [{}, place(i, to)], say: "Push the " + bars[i] + " bar " + count[Math.abs(to - v)] + " " + way(i, d) + "."});
      });
      return out;
    }

    // ---- Everything a player may try that must not work
    const start = design.start.slice(), same = (a, b) => a.every((v, i) => v === b[i]);
    /** For every bar and stop one position of the puzzle that a player can reach. */
    const reached = R.graph(design).at, stands = range(n).flatMap(i => range(m).map(v => [i, v, reached.find(at => at[i] === v)])).filter(s => s[2]);
    function blocked(at) {
      const out = [], stop = (id, ...path) => out.push({id, path});
      // A push goes on until a wall of a maze stops a peg. Try one stop further.
      at.forEach((v, i) => {
        for (const d of [-1, 1]) {
          let to = v + d;
          while (legal(set(at, i, to))) to += d;
          stop("push the " + bars[i] + " bar " + way(i, d) + " past a wall", {}, place(i, to));
        }
      });
      if (!same(at, start)) return out;

      // The rest does not depend on the position, so it is tried once, each bar at every stop.
      for (const [i, v, where] of stands) {
        const upper = i < nx, here = pose(where), end = (upper ? q.Hx : q.Hy), c = shift(i, v - mid), z = upper ? q.zA : q.floor;
        stop("lift the " + bars[i] + " bar at stop " + v, here, place(i, v, {dz: 20}));
        for (const d of [-1, 1]) {
          const far = upper ? [c.dx - d * end, 0, z] : [0, c.dy - d * end, z];
          // A turn comes before the shift, so its line is given where the bar stood at the start.
          const was = shift(i, v - start[i]), pivot = [far[0] - (was.dx || 0), far[1] - (was.dy || 0), z], axis = upper ? [0, -d, 0] : [d, 0, 0];
          stop("lift one end of the " + bars[i] + " bar at stop " + v + ", " + way(i, d), here, place(i, v, {axis, pivot, rotate: 8 * degree}));
        }
      }
      range(n).forEach(i => {
        for (const d of [-1, 1]) {
          stop("pull the " + bars[i] + " bar right out " + way(i, d), {}, place(i, start[i], i < nx ? {dx: 150 * d} : {dy: 150 * d}));
          stop("push the " + bars[i] + " bar sideways " + way(i < nx ? nx : 0, d), {}, place(i, start[i], i < nx ? {...shift(i, 0), dy: 12 * d} : {...shift(i, 0), dx: 12 * d}));
        }
      });
      const H = [q.Hx, q.Hy], lidAt = more => ({Lid: more});
      stop("lift the lid", {}, lidAt({dz: 20}));
      for (const [side, axis, pivot] of [["left", [0, 1, 0], [H[0], 0, q.zA]], ["right", [0, -1, 0], [-H[0], 0, q.zA]], ["front", [-1, 0, 0], [0, H[1], q.zA]], ["back", [1, 0, 0], [0, -H[1], q.zA]]])
        stop("lift the " + side + " side of the lid", {}, lidAt({axis, pivot, rotate: 6 * degree}));
      stop("push the lid further left", {}, lidAt({dx: -12}));
      stop("push the lid further right than it opens", {}, lidAt({dx: q.slip + 12}));
      for (const d of [-1, 1]) stop("push the lid " + way(nx, d), {}, lidAt({dy: 12 * d}));
      // Half open, the lid must not come off, so nobody thinks it is shut when it is not.
      stop("lift the lid half open", lidAt({dx: q.slip / 2}), lidAt({dx: q.slip / 2, dz: 20}));

      // Parts put in the wrong way, each dropped onto the place where it belongs.
      const bare = {Lid: false, ...Object.fromEntries(names.map(x => [x, false]))}, drop = (id, name, at, rest = {}) =>
        stop(id, {...bare, ...rest, [name]: {...at, dz: (at.dz || 0) + 60}}, {[name]: at});
      const lower = range(ny).map(j => nx + j), all = at => Object.assign({}, ...at.map(i => place(i, home[i])));
      const centre = i => i < nx ? [shift(i, start[i] - mid).dx, q.cy[i], q.zA + q.lift / 2 + q.high / 2] : [q.cx[i - nx], shift(i, start[i] - mid).dy, q.floor + q.lift / 2 + q.low / 2];
      for (const i of lower) {
        const back = shift(i, mid - start[i]);
        drop("drop the " + bars[i] + " bar in upside down", names[i], {axis: [0, 1, 0], pivot: centre(i), rotate: turn, ...back});
        drop("drop the " + bars[i] + " bar in across the tray", names[i], {pivot: centre(i), rotate: turn / 2, ...back});
        // On top, where an upper bar belongs, and then the lid.
        const [x, y] = centre(i), on = {pivot: centre(i), rotate: turn / 2, dx: -x, dy: q.cy[i - nx] - y, dz: q.zA - q.floor};
        drop("shut the lid over the " + bars[i] + " bar in an upper place", "Lid", {dx: q.slip}, {[names[i]]: on});
      }
      for (const i of range(nx)) {
        const [x, y] = centre(i), on = {pivot: centre(i), rotate: turn / 2, dx: q.cx[i] - x, dy: -y};
        drop("shut the lid over the " + bars[i] + " bar laid front to back", "Lid", {dx: q.slip}, {...all(lower), [names[i]]: on});
      }
      const over = {axis: [1, 0, 0], pivot: [0, 0, (q.zA + q.top) / 2], rotate: turn};
      for (const dx of [0, q.slip]) drop("drop the lid on upside down, " + dx + " mm to the right", "Lid", {...over, dx});
      for (const dx of [-1, -.5, 0, .5, 1].map(k => k * q.slip)) drop("drop the lid on turned around, " + dx + " mm to the right", "Lid", {rotate: turn, dx});
      return out;
    }

    const solution = solved.path.map(([i, , to]) => names[i] + " to " + to);
    const off = (i, v) => v === home[i] ? "level" : count[Math.abs(v - home[i])] + " " + (i < nx ? (v > home[i] ? "right" : "left") : v > home[i] ? "back" : "forward");
    const far = 1e5; // The lid opens with a straight push. The checker knows turns, so this is a turn about a line 100 m away.
    const rig = {start, solution, won: at => same(at, home), pose, moves, blocked, show: {start: pose(start), win: pose(home)},
      press: {"Tray|Lower bar*": 1.1, "Lid|Upper bar*": 1.1, "Tray|Lid": .85}, twist: {Lid: {rotate: q.slip / far, axis: [0, 0, 1], pivot: [0, far, 0]}}};
    const startText = "Start: " + start.map((v, i) => bars[i] + " bar " + off(i, v)).join(", ") + ".";
    const winText = "All four pegs stand in their round sockets, and all eight bar ends are level with the frame.";
    const holes = l.pose.map((p, i) => "The " + bars[i] + " bar has " + ["one hole", "two holes"][i] + ", at the " + corner[p] + ".").join(" ");
    return {layout: {kit: kit.seed, pose: l.pose, start, path: solved.path}, parts, rig,
      walkthrough: globalThis.PuzzleRig.walkthrough(parts, rig, {start: startText, end: "You win."}), path: solution, startText, winText,
      setupText: holes + " " + startText, metric: [solved.depth, "pushes"], secondary: [solved.states, "positions"],
      difficulty: {metric: "pushes", value: solved.depth, unit: "pushes"}, difficultyNote: "Pushes in the shortest solution. A push may cover several stops.",
      rules: "Push one bar at a time. Upper bars go left and right, lower bars go back and forth. A peg on each lower bar runs in a maze of each upper bar. Get all eight bar ends level with the frame.",
      print: "Print flat as placed, without supports. One kit holds four levels. A new kit needs only its two upper bars.",
      solution: solved.path.map(([i, a, b]) => bars[i] + " " + Math.abs(b - a) + " " + (i < nx ? (b > a ? "right" : "left") : b > a ? "back" : "forward")).join(", "), reusable: true};
  }

  PuzzleLab.engines.flush = {
    title: "Flush", subtitle: "Make all bar ends level", fields: [],
    printFields: [["clearance", "Gap per side (mm)", .15, .6, .05]],
    defaults: () => ({clearance: .35}), build,
    page: {
      note: "One printed kit holds four levels. Turn the two upper bars around or over to set the next one.",
      steps: r => ["Push the lid to the right and lift it off. Lay the upper bars in with their holes as in the picture, one hole at the back and two at the front.",
        "Put the lid on and push it left until it clicks. Push the bars to the start in the picture.",
        "Push one bar at a time. Each peg shows how far its maze lets the bar go.", r.winText],
      info: r => r.metric[0] + " pushes · 4 bars",
      kit: () => "The next level uses the same pieces. A new kit needs two new upper bars."
    }
  };
})();
