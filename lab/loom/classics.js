// Known puzzles written as sliders that block each other only in pairs, and a
// check that the sliders really have the same position graph as the original.
(() => {
  "use strict";
  const R = typeof require === "function" ? require("./rules.js") : globalThis.LoomRules, {range} = R;
  const table = (ma, mb, fits) => range(ma * mb).map(k => fits(k / mb | 0, k % mb) ? 1 : 0);

  // ---- Chinese rings --------------------------------------------------------
  // Ring k may move only when ring k-1 is on and every ring before that is off.
  // One bar per ring and no helper bars. Odd rings slide one way, even rings the
  // other. Stops: 0 off, 1 crossing, 2 on, 3 on and holding the next ring free.

  /** n rings as n bars of four stops. */
  function rings(n) {
    const rules = [];
    for (let k = 2; k <= n; k++) for (let j = k - 1; j > 0; j -= 2)
      rules.push({a: k - 1, b: j - 1, t: table(4, 4, (u, v) => u === 1 ? v === (j === k - 1 ? 3 : 0) : u < 3 || v === 0)});
    return {stops: range(n).map(() => 4), rules, start: range(n).map(() => 0), won: list => list.every((v, i) => i < n - 1 ? v === 0 : v > 1),
      // Ring 1 has no crossing: leaving stop 0 puts it on.
      label: list => list.some((v, i) => i && v === 1) ? null : list.map(v => v ? 1 : 0).join("")};
  }
  /** The original: 2^n states as strings of 0 and 1, ring 1 first. */
  function ringsGraph(n) {
    return walk("0".repeat(n), s => range(n).filter(k => k === 0 || s[k - 1] === "1" && !s.slice(0, k - 1).includes("1"))
      .map(k => s.slice(0, k) + (1 - s[k]) + s.slice(k + 1)));
  }

  // ---- Tower of Hanoi, moves between neighbour pegs only ----------------------
  // Any number of discs on one card. The card is the second smallest disc and every
  // other disc is a bead with its own three rows, peg A B C. Along the card the second
  // disc stands on peg A, B or C. Next to each end of the card are small rooms: in
  // room i all smaller discs are held on that peg, so disc i+2 may change between the
  // other two. That is the whole rule of the game, and the way out is the goal.

  function hanoi(n, shift = 2) {
    const beads = n - 1, rows = 3 * beads, length = 2 * n - 1 + shift * (beads - 1), A = 0, C = 2;
    // x counts columns from the middle one, where disc 2 stands on peg B. Bead i enters shift*i columns later.
    const x = (i, column) => column - shift * (beads - 1 - i) - (n - 1);
    const across = range(rows * (length + 1)).map(k => {
      const r = k / (length + 1) | 0, i = r / 3 | 0, peg = r % 3, at = x(i, k % (length + 1) - 1);
      if (!i && at === -1) return +(peg === C);
      if (!i && at === 0) return +(peg === A);
      return +(at < -1 - i ? peg === A : at > i ? peg === C : true);
    });
    const down = range((rows - 1) * length).map(k => {
      const r = k / length | 0, i = r / 3 | 0, peg = r % 3, at = x(i, k % length);
      return +(peg < 2 && (i ? at === (peg ? -1 - i : 1 + i) : Math.abs(at) < 2));
    });
    const card = {map: R.draw({length, rows, across, down}), rods: range(beads).map(i => shift * i), start: range(beads).map(i => 3 * i)}, p = R.weave(card);
    return {...p, card, label: ([u, ...beadRows]) => {
      const at = x(0, u - 1), peg = beadRows.map(v => "ABC"[v % 3]);
      return at < 1 - n ? "before" : at > n - 1 ? "after" : peg[0] + (at < 0 ? "A" : at ? "C" : "B") + peg.slice(1).join("");
    }};
  }
  /** The original with one extra state before and after, because the card is then out. */
  function hanoiGraph(n) {
    const near = {A: "B", B: "AC", C: "B"}, first = "A".repeat(n), last = "C".repeat(n);
    return walk("before", s => {
      if (s === "before") return [first];
      if (s === "after") return [last];
      const out = range(n).flatMap(d => [...near[s[d]]].filter(to => !s.slice(0, d).includes(s[d]) && !s.slice(0, d).includes(to))
        .map(to => s.slice(0, d) + to + s.slice(d + 1)));
      return s === first ? [...out, "before"] : s === last ? [...out, "after"] : out;
    });
  }

  // ---- Sliding block levels ---------------------------------------------------
  // At most one car per row and per column. One bar per car. Two cars exclude each
  // other exactly when both would stand on the square where their lanes cross.
  // level = {side, cars:[{down, lane, length, at}], exit}. Car 0 leaves at the far end.

  function cars(level) {
    const {side, cars} = level, rules = [];
    cars.forEach((p, a) => cars.forEach((q, b) => {
      if (p.down || !q.down) return;
      rules.push({a, b, t: table(side - p.length + 1, side - q.length + 1, (u, v) =>
        !(q.lane >= u && q.lane < u + p.length && p.lane >= v && p.lane < v + q.length))});
    }));
    return {stops: cars.map(c => side - c.length + 1), rules, start: cars.map(c => c.at), won: list => list[0] === side - cars[0].length,
      label: list => list.join("")};
  }
  /** The original, moved square by square on a board. */
  function carsGraph(level) {
    const {side, cars} = level, squares = (c, at) => range(c.length).map(i => c.down ? (at + i) * side + c.lane : c.lane * side + at + i);
    return walk(cars.map(c => c.at).join(""), s => {
      const full = new Set(cars.flatMap((c, i) => squares(c, +s[i]))), out = [];
      cars.forEach((c, i) => { for (const to of [+s[i] - 1, +s[i] + 1]) if (to >= 0 && to <= side - c.length) {
        const own = new Set(squares(c, +s[i]));
        if (squares(c, to).every(q => own.has(q) || !full.has(q))) out.push(s.slice(0, i) + to + s.slice(i + 1));
      } });
      return out;
    });
  }

  // ---- Same graph? --------------------------------------------------------------

  /** All states reachable from one, with their neighbours. */
  function walk(start, near) {
    const states = new Map(), todo = [start];
    while (todo.length) { const s = todo.pop(); if (!states.has(s)) { states.set(s, near(s)); todo.push(...states.get(s)); } }
    return states;
  }

  /** Compare sliders with an original. Positions with the same label are one original state, and null
   *  means a slider is between two states. The graphs agree when
   *  1. the labels are exactly the original states,
   *  2. positions with one label hang together without leaving it, and
   *  3. leaving a label, directly or through null positions, leads exactly to its original neighbours.
   *  Returns "" or the first difference. */
  function compare(p, original) {
    const g = R.space(p), start = R.code(g, p.start), seen = new Uint8Array(g.size), order = [start], label = [];
    const near = s => range(2 * g.n).filter(k => g.free[s] & 1 << k).map(k => s + (k % 2 ? 1 : -1) * g.step[k >> 1]);
    seen[start] = 1;
    for (let h = 0; h < order.length; h++) for (const t of near(order[h])) if (!seen[t]) { seen[t] = 1; order.push(t); }
    for (const s of order) label[s] = p.label(R.read(g, s));
    // Pieces of equal label, and the labels that touch each piece
    const piece = new Int32Array(g.size).fill(-1), names = [], touch = [];
    for (const s of order) if (piece[s] < 0) {
      const k = names.length, list = [s]; names.push(label[s]); touch.push(new Set()); piece[s] = k;
      for (let h = 0; h < list.length; h++) for (const t of near(list[h]))
        if (label[t] !== label[s]) touch[k].add(label[t]); else if (piece[t] < 0) { piece[t] = k; list.push(t); }
    }
    const found = new Map();
    for (let k = 0; k < names.length; k++) if (names[k] !== null) {
      if (!original.has(names[k])) return "extra state " + names[k];
      if (found.has(names[k])) return "state " + names[k] + " falls apart";
      found.set(names[k], new Set([...touch[k]].filter(x => x !== null)));
    }
    for (let k = 0; k < names.length; k++) if (names[k] === null) for (const a of touch[k]) for (const b of touch[k]) if (a !== b) found.get(a).add(b);
    for (const [s, list] of original) {
      if (!found.has(s)) return "missing state " + s;
      for (const t of list) if (!found.get(s).has(t)) return "missing move " + s + " to " + t;
      for (const t of found.get(s)) if (!list.includes(t)) return "extra move " + s + " to " + t;
    }
    return "";
  }

  const api = {table, rings, ringsGraph, hanoi, hanoiGraph, cars, carsGraph, walk, compare};
  globalThis.LoomClassics = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
