// STILL MISSING: a printed chest. Everything here is checked on the computer only.
//
// Drawers on the page: a chest with three drawers, two side bars and a ruby in the
// middle drawer. The seed picks a stored kit, the level one of its four locks.
// The moves come from rules.js, the solids from drawers-parts.js.
//
// A state is {at:[stop of every bar and drawer],out:true once the ruby is lifted}.
// Bars come first, back to front, then drawers from left to right.
(() => {
  "use strict";
  const R = globalThis.CrossedRules, G = globalThis.PuzzleGeometry, kits = globalThis.DrawersKits;
  const drawers = ["left", "middle", "right"], bars = ["back", "front"], count = ["no stops", "one stop", "two stops", "three stops"];
  const cap = s => s[0].toUpperCase() + s.slice(1);

  /** Everything about the moves of one lock. The play view, the pictures and the tests all use it. */
  function game(kit, level) {
    const d = R.design(kit, level), {nx, ny, m} = d, mine = nx + d.gem, shut = d.start;
    const said = [...bars.slice(0, nx).map(x => "the " + x + " bar"), ...drawers.slice(0, ny).map(x => "the " + x + " drawer")];
    const open = (i, j, u, v) => d.rule[i * ny + j][u * m + v] === 1;
    const fits = at => at.every(v => v >= 0 && v < m) && at.slice(0, nx).every((u, i) => at.slice(nx).every((v, j) => open(i, j, u, v)));
    const put = (at, i, v) => at.map((w, k) => k === i ? v : w);
    /** How far piece i can slide from here with all others standing still: [lowest stop, highest stop]. */
    function reach(at, i) {
      let lo = at[i], hi = at[i];
      while (fits(put(at, i, lo - 1))) lo--;
      while (fits(put(at, i, hi + 1))) hi++;
      return [lo, hi];
    }
    /** What holds piece i at the end of its reach. way is -1 or 1.
     *  {bar, hits:[{drawer, u, v, du, dv}]}: the pegs of one bar that touch, and the closed cell beyond each.
     *  null where the piece is simply shut or fully open. */
    function stop(at, i, way) {
      const end = reach(at, i)[way < 0 ? 0 : 1], next = end + way, here = put(at, i, end);
      if (next < 0 || next >= m) return null;
      const hits = (b, j) => i < nx ? {drawer: j, u: end, v: here[nx + j], du: way, dv: 0} : {drawer: j, u: here[b], v: end, du: 0, dv: way};
      if (i < nx) return {bar: i, hits: drawers.slice(0, ny).map((_, j) => j).filter(j => !open(i, j, next, here[nx + j])).map(j => hits(i, j))};
      const b = bars.slice(0, nx).findIndex((_, b) => !open(b, i - nx, here[b], next));
      return {bar: b, hits: [hits(b, i - nx)]};
    }
    const outward = (i, from, to) => Math.abs(to - shut[i]) > Math.abs(from - shut[i]);
    const say = (i, from, to) => (outward(i, from, to) ? "Pull " : "Push ") + said[i] + " " + count[Math.abs(to - from)] + (outward(i, from, to) ? " out." : " in.");
    const freed = s => !s.out && s.at[mine] === m - 1;
    return {design: d, nx, ny, m, mine, said, fits, put, reach, stop, say, outward, freed, start: {at: shut.slice(), out: false}};
  }

  /** One attempt at a lock. Pushing the same piece again counts as the same move, as it does on the card. */
  class Attempt {
    constructor(g) { this.g = g; this.reset(); }
    reset() { this.state = {at: this.g.start.at.slice(), out: false}; this.history = []; }
    get count() { return this.history.filter(h => h.i !== "gem").length; }
    /** Slide piece i to a stop. False, and nothing moves, when a pin or a wall is in the way. */
    slide(i, to) {
      const {g, state} = this, from = state.at[i], [lo, hi] = g.reach(state.at, i);
      if (state.out || !Number.isInteger(to) || to === from || to < lo || to > hi) return false;
      const last = this.history.at(-1), same = last?.i === i;
      if (!same) this.history.push({i, from: state});
      this.state = {at: g.put(state.at, i, to), out: false};
      if (same && last.from.at[i] === to) this.history.pop(); // back where it was
      return true;
    }
    lift() {
      if (!this.g.freed(this.state)) return false;
      this.history.push({i: "gem", from: this.state});
      this.state = {at: this.state.at, out: true};
      return true;
    }
    undo() {
      const last = this.history.pop();
      if (last) this.state = last.from;
      return last;
    }
    /** The next push of a shortest way from here: {i, to}, or {i:"gem"}. */
    next() {
      const {g, state} = this;
      if (state.out) return null;
      if (g.freed(state)) return {i: "gem"};
      const found = R.solve({...g.design, start: state.at});
      return found && {i: found.path[0][0], to: found.path[0][2]};
    }
  }

  function build(params, level, seed) {
    const kit = kits[seed % kits.length], g = game(kit, level), {design, nx, mine, said} = g, solved = R.solve(design);
    const made = globalThis.DrawersParts.parts(kit, level, {clear: params.clearance}), {q} = made;
    const parts = made.parts.map(({role, index, ...p}) => role === "gem" ? {...p, name: "Ruby"} : p);
    const index = new Map(made.parts.flatMap(({role, index}, k) => role === "bar" ? [[parts[k].name, index]] : role === "drawer" ? [[parts[k].name, nx + index]] : role === "gem" ? [[parts[k].name, "gem"]] : []));
    const name = [...index].reduce((o, [n, i]) => ({...o, [i]: n}), {});
    /** Where piece i stands, in millimetres from shut. stop may lie between two stops. */
    const shift = (i, stop) => i < nx ? {dx: q.sx * (stop - design.start[i]) * q.pitch} : {dy: q.sy * (stop - design.start[i]) * q.pitch};
    const lifted = 42;
    const place = (at, lift = 0) => ({...Object.fromEntries(at.map((v, i) => [name[i], shift(i, v)])), [name.gem]: {...shift(mine, at[mine]), dz: lift}});
    const pose = s => place(s.at, s.out ? lifted : 0);
    function moves(s) {
      if (s.out) return [];
      const list = s.at.flatMap((v, i) => {
        const [lo, hi] = g.reach(s.at, i), out = [];
        for (let to = lo; to <= hi; to++) if (to !== v) {
          const end = {at: g.put(s.at, i, to), out: false}, way = {[name[i]]: shift(i, to)};
          if (i === mine) way[name.gem] = shift(i, to);
          out.push({id: name[i] + " to " + to, part: name[i], to: end, path: [{}, way], say: g.say(i, v, to)});
        }
        return out;
      });
      if (g.freed(s)) list.push({id: "Ruby", part: name.gem, to: {at: s.at, out: true}, path: [{}, {[name.gem]: {...shift(mine, s.at[mine]), dz: lifted}}], say: "Lift out the ruby."});
      return list;
    }
    const solution = solved.path.map(([i, , to]) => name[i] + " to " + to).concat("Ruby");
    const rig = {start: g.start, solution, won: s => s.out, pose, moves};
    const startText = "Everything is shut. The ruby is locked in the middle drawer.", winText = "The middle drawer is all the way open. The ruby is yours.";
    const sides = design.pose.map((p, i) => "the " + bars[i] + " bar from the " + (p > 1 ? "left" : "right") + ", square corner to the " + (p % 2 ? "front" : "back"));
    return {layout: {kit: kit.seed, pose: design.pose, start: design.start, path: solved.path}, parts, rig,
      chest: {...g, q, index, name, place, lifted, bodyAt: made.parts.findIndex(p => p.role === "body")},
      walkthrough: PuzzleRig.walkthrough(parts, rig, {start: startText, end: "You win."}), path: solution, startText, winText,
      setupText: "Shut everything, slide the lid forward and lift it off. Put in " + sides.join(" and ") + ". Shut everything and put the lid back on.",
      metric: [solved.depth, "pulls and pushes"], secondary: [solved.states, "positions"],
      difficulty: {metric: "moves", value: solved.depth, unit: "moves"}, difficultyNote: "Pulls and pushes in the shortest solution. One may cover several stops.",
      rules: "Pull or push one bar or drawer at a time. Open the middle drawer all the way and lift out the ruby.",
      print: "Print flat as placed, without supports. One print holds all four levels. A new seed may need two new bars.",
      solution: solved.path.map(([i, a, b]) => said[i].slice(4) + " " + a + " to " + b).join(", ") + ", ruby out", reusable: true};
  }

  PuzzleLab.engines.drawers = {
    title: "Drawers", subtitle: "Free the ruby", fields: [],
    printFields: [["clearance", "Gap per side (mm)", .3, .7, .05]],
    defaults: () => ({clearance: .5}), build, game, Attempt, kits,
    nextSeed: (params, seed) => (seed + 1) % kits.length,
    page: {
      label: false, view: {yaw: .12, pitch: .93, factor: 1.35},
      note: "One print holds all four levels. Put a side bar in another way and the chest has a new lock.",
      steps: () => ["Start with both bars and all three drawers shut. The ruby is locked in the middle drawer.",
        "Pull or push one bar or one drawer at a time, as far as it goes or only part of the way.",
        "Stuck? A pin has met a wall. Look through the windows and move something else first.",
        "Open the middle drawer all the way and lift out the ruby. You win."],
      info: r => r.metric[0] + " pulls and pushes · 2 bars · 3 drawers",
      kit: () => "The next level uses the same print. Put the bars in as its setup says."
    }
  };
})();
