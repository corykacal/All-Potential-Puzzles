// Drawers as an engine for lab/engine: one level with its rules, solids and moving model.
//
//   node lab/engine/check.js lab/flush-drawers/drawers 0 --level 3
//   node lab/engine/look.js lab/flush-drawers/drawers 0 --poses start,win --out FILE
//
// The seed picks a kit from ../kits-drawers.json and the level picks one of the
// four settings of that kit. All four use the same prints. The rule and the
// shortest solution come from ../rules.js, the solids from ../drawers-parts.js.
(() => {
  "use strict";
  const node = typeof require === "function";
  const R = node ? require("../rules.js") : globalThis.CrossedRules;
  const P = node ? require("../drawers-parts.js") : globalThis.DrawersParts;
  const kits = node ? require("../kits-drawers.json") : globalThis.DrawersKits;

  const front = ["left", "middle", "right"], side = ["back", "middle", "front"], words = ["no", "one step", "two steps", "three steps"];

  function build(params, level, seed) {
    const kit = kits[seed % kits.length], l = kit.levels[level], design = R.design(kit, level), solved = R.solve(design);
    const {parts, q} = P.parts(kit, level, {clear: params.clearance}), {nx, ny, m, gem} = design, last = m - 1, turn = Math.PI;
    const names = [...kit.bars.map((_, i) => "Upper drawer " + (i + 1)), ...Array.from({length: ny}, (_, j) => "Lower drawer " + (j + 1))];
    const said = [...side.map(x => "the " + x + " side drawer"), ...front.map(x => "the " + x + " front drawer")], mine = nx + gem;

    // ---- Poses. Everything stands at stop 0 in `parts`, and the gem rides in its drawer.
    const place = (i, stop, more = {}) => ({[i < nx ? "dx" : "dy"]: q.pitch * stop * (i < nx ? q.sx : q.sy), ...more});
    const ride = (i, stop, more) => ({[names[i]]: place(i, stop, more), ...(i === mine && {Gem: place(i, stop, more)})});
    const pose = s => ({...Object.assign({}, ...s.at.map((v, i) => ride(i, v))), ...(s.out && {Gem: false})});
    const legal = at => at.every((v, i) => v >= 0 && v < m && (i >= nx || Array.from({length: ny}, (_, j) => j).every(j => design.rule[i * ny + j][v * m + at[nx + j]])));
    const set = (at, i, v) => at.map((w, k) => k === i ? v : w);

    function moves(s) {
      const out = [];
      if (s.out) return out;
      s.at.forEach((v, i) => {
        for (const d of [-1, 1]) for (let to = v + d; legal(set(s.at, i, to)); to += d)
          out.push({id: names[i] + " to " + to, to: {at: set(s.at, i, to), out: false}, path: [{}, ride(i, to)],
            say: (d > 0 ? "Pull " : "Push ") + said[i] + " " + words[Math.abs(to - v)] + (d > 0 ? " out." : " in.")});
      });
      if (s.at[mine] === last) out.push({id: "Lift the gem", to: {at: s.at, out: true}, say: "Lift the gem out.",
        path: [{}, {Gem: place(mine, last, {dz: 45})}, {Gem: false}]});
      return out;
    }

    // ---- Everything a player may try that must not work.
    const bottom = q.floor + 2.4, deep = q.gemDeep / 2, wide = q.gemWide / 2, x = q.cx[gem], degree = turn / 180;
    const edges = {forwards: [[1, 0, 0], [x, q.gemY - deep, bottom]], back: [[-1, 0, 0], [x, q.gemY + deep, bottom]],
      left: [[0, -1, 0], [x - wide, q.gemY, bottom]], right: [[0, 1, 0], [x + wide, q.gemY, bottom]]};
    function blocked(s) {
      const out = [], stop = (id, ...path) => out.push({id, path});
      if (s.out) return out;
      s.at.forEach((v, i) => {
        for (const d of [-1, 1]) if (!legal(set(s.at, i, v + d))) stop((d > 0 ? "pull " : "push ") + names[i] + " past a wall", {}, ride(i, v + d));
        stop("pull " + names[i] + " right out", {}, ride(i, v + 30));
        stop("lift " + names[i], {}, ride(i, v, {dz: 15}));
      });
      if (s.at[mine] < last) {
        const here = more => ({Gem: place(mine, s.at[mine], more)});
        stop("lift the gem early", {}, here({dz: 45}));
        for (const [way, [axis, pivot]] of Object.entries(edges)) {
          for (const angle of [4, 10]) stop("tip the gem " + way + " " + angle + " degrees and lift", {}, here({axis, pivot, rotate: angle * degree}), here({axis, pivot, rotate: angle * degree, dz: 45}));
          stop("lay the gem down " + way, {}, here({axis, pivot, rotate: 60 * degree}));
        }
        stop("pull the gem through the front of its drawer", {}, {Gem: place(mine, s.at[mine] + 5)});
      }
      if (s.at.some(Boolean)) return out;
      // The lid, and parts put in the wrong way. These do not depend on the stops.
      stop("lift the lid", {}, {Lid: {dz: 20}});
      stop("lift the front of the lid", {}, {Lid: {axis: [-1, 0, 0], pivot: [0, q.y1, q.zB], rotate: 8 * degree}});
      stop("push the lid out at the front", {}, {Lid: {dy: -60}});
      for (const d of [-1, 1]) stop("push the lid to the " + (d < 0 ? "left" : "right"), {}, {Lid: {dx: 30 * d}});
      const lidTurn = {pivot: [0, (q.y0 + q.y1) / 2], rotate: turn}; // turned about its own middle, so it would end on its seat
      stop("slide the lid in back to front", {Lid: {...lidTurn, dy: 200}}, {Lid: lidTurn});
      const lidOver = {axis: [0, 1, 0], pivot: [0, 0, q.zB + q.cover / 2], rotate: turn};
      stop("slide the lid in upside down", {Lid: {...lidOver, dy: 200}}, {Lid: lidOver});
      const open = {Lid: false, Gem: false}, upper = (q.zA + q.zB) / 2, lower = q.floor + q.low / 2 + q.lift / 2;
      names.forEach((name, i) => {
        const u = i < nx, c = u ? [0, q.cy[i], upper] : [q.cx[i - nx], 0, lower];
        const ways = u ? {"end for end": [0, 0, 1], "over end for end": [0, 1, 0]} : {"the other way round": [0, 0, 1], "upside down": [0, 1, 0], "over front to back": [1, 0, 0]};
        for (const [way, axis] of Object.entries(ways)) for (const off of u ? [-20, 0, 20] : [0]) {
          const at = {axis, pivot: c, rotate: turn, ...(off && {dx: off})};
          stop("drop in " + name + " " + way + (off ? " " + off + " mm along" : ""), {...open, [name]: {...at, dz: 60}}, {[name]: at});
        }
      });
      return out;
    }

    const solution = solved.path.map(([i, , to]) => names[i] + " to " + to).concat("Lift the gem"), start = {at: design.start, out: false};
    const open = {at: R.replay(design, solved.path), out: false};
    const rig = {start, solution, won: s => s.out, pose, moves, blocked, press: {"Lid|Cabinet": .7},
      show: {start: pose(start), win: {...pose(open), Gem: place(mine, last, {dz: 34})}}};
    const turned = l.pose.map((p, i) => p ? side[i] : "").filter(Boolean);
    const startText = "Every drawer is shut. The gem stands in the " + front[gem] + " front drawer. " +
      (turned.length ? "Turned over front to back: " + turned.join(", ") + "." : "No side drawer is turned over.");
    const winText = "The " + front[gem] + " front drawer is fully open and the gem lifts out.";
    return {layout: {kit: kit.seed, pose: l.pose, gem, start: design.start, path: solved.path}, parts, rig,
      walkthrough: globalThis.PuzzleRig.walkthrough(parts, rig, {start: startText, end: "You win."}), path: solution, startText, winText,
      setupText: "Side drawers from back to front have 1, 2 and 3 holes. " + startText,
      metric: [solved.depth, "pushes"], secondary: [solved.states, "positions"],
      difficulty: {metric: "pushes", value: solved.depth, unit: "pushes"}, difficultyNote: "Pushes in the shortest solution. A push may cover several steps.",
      rules: "Pull or push one drawer at a time. A peg on each front drawer runs in the maze of every side drawer. Get the gem's drawer fully open and lift the gem out.",
      print: "Print flat as placed, without supports. One kit holds four levels. A new kit needs only its three side drawers.",
      solution: solved.path.map(([i, a, b]) => said[i].slice(4) + " " + a + " to " + b).join(", ") + ", gem out", reusable: true};
  }

  PuzzleLab.engines.drawers = {
    title: "Drawers", subtitle: "Get the gem out", fields: [],
    printFields: [["clearance", "Gap per side (mm)", .15, .6, .05]],
    defaults: () => ({clearance: .35}), build,
    page: {
      note: "One printed kit holds four levels. Turn side drawers over and move the gem to set the next one.",
      steps: r => ["Slide the lid off to the back. Lay the side drawers in, 1 hole at the back, 3 at the front. The picture shows which side is up.",
        "Shut every drawer, stand the gem in its drawer and slide the lid on until it clicks.",
        "Pull or push one drawer at a time. You can see each peg stop at a wall of its maze.", r.winText],
      info: r => r.metric[0] + " pushes · 6 drawers",
      kit: () => "The next level uses the same pieces. A new kit needs three new side drawers."
    }
  };
})();
