// Landslide: a closed tray of bars that all slide at once when it is tilted.
// Still missing: seeded generator, graded levels, parts, tests, pictures.
//
// One plain script for the browser and Node. No clock and no Math.random.
//
// The tray has w columns and h rows. Column 0 is left, row 0 is at the back.
// A piece is {axis, x, y, n}. An "x" bar covers n cells of its row and only
// slides left and right. A "y" bar covers n cells of its column and only
// slides back and front. A "xy" piece is a ball in one cell and goes both ways.
// A tilt sends every piece that can move that way as far as it will go.
(() => {
  "use strict";
  const tilts = ["L", "R", "B", "F"];              // left, right, back, front side down
  const X = 1, Y = 2, axes = {x: X, y: Y, xy: X | Y};

  /** n => a whole number from 0 to n-1. The same seed gives the same list everywhere. */
  function random(seed) {
    let s = seed | 0;
    return n => {
      s = s + 0x6D2B79F5 | 0;
      let t = Math.imul(s ^ s >>> 15, 1 | s);
      t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
      return Math.floor(((t ^ t >>> 14) >>> 0) / 4294967296 * n);
    };
  }

  /** Everything the solver needs about one board. A state lists the first cell of every piece. */
  function board(d) {
    const {w, h} = d, N = w * h, wall = new Uint8Array(N);
    for (const [x, y] of d.walls || []) wall[y * w + x] = 1;
    const kind = d.pieces.map(p => axes[p.axis]), len = d.pieces.map(p => p.n || 1);
    const start = d.pieces.map(p => p.y * w + p.x);
    return {w, h, N, wall, kind, len, start, grid: new Int8Array(N), goal: d.goal};
  }

  /** Put the pieces on the grid. Returns false when two of them overlap. */
  function fill(b, s) {
    const {w, grid, wall, kind, len} = b;
    for (let c = 0; c < b.N; c++) grid[c] = wall[c] ? -1 : 0;
    for (let i = 0; i < s.length; i++) for (let k = 0, c = s[i]; k < len[i]; k++, c += kind[i] & X ? 1 : w) {
      if (grid[c]) return false;
      grid[c] = i + 1;
    }
    return true;
  }

  /** Where everything lies after tilt t. Walls and bars of the other axis hold still,
   *  so each lane is swept once from its low end and nothing depends on who moves first. */
  function tilt(b, s, t) {
    const {w, h, grid, kind, len} = b, out = s.slice(), across = t < 2, move = across ? X : Y;
    fill(b, s);
    const lanes = across ? h : w, cells = across ? w : h, up = t === 1 || t === 3;
    const step = (across ? 1 : w) * (up ? -1 : 1);
    for (let l = 0; l < lanes; l++) {
      let c = across ? l * w : l;
      if (up) c += (cells - 1) * (across ? 1 : w);
      let free = c;                                // the lowest cell still open
      for (let k = 0; k < cells; k++, c += step) {
        const i = grid[c] - 1;
        if (i === -1) continue;                    // empty
        if (i < 0 || !(kind[i] & move)) { free = c + step; continue; }
        const n = len[i];
        out[i] = up ? free + step * (n - 1) : free;
        free += step * n;
        k += n - 1; c += step * (n - 1);
      }
    }
    return out;
  }

  /** The goal is a list of [piece, first cell]. All of them must hold at once. */
  const won = (b, s) => b.goal.every(([i, c]) => s[i] === c);

  /** Every state a player can reach from the start, with the four results of each. */
  function graph(d, limit = 200000) {
    const b = board(d);
    if (!fill(b, b.start)) throw Error("Two pieces overlap");
    const at = [b.start], id = new Map([[b.start.join(), 0]]), next = [];
    for (let k = 0; k < at.length; k++) {
      const row = [];
      for (let t = 0; t < 4; t++) {
        const s = won(b, at[k]) ? at[k] : tilt(b, at[k], t), key = s.join();
        if (!id.has(key)) { if (at.length >= limit) return null; id.set(key, at.length); at.push(s); }
        row.push(id.get(key));
      }
      next.push(row);
    }
    const back = at.map(() => []);
    next.forEach((row, k) => { for (const t of row) if (t !== k) back[t].push(k); });
    const left = new Int32Array(at.length).fill(-1), order = [];
    at.forEach((s, k) => { if (won(b, s)) { left[k] = 0; order.push(k); } });
    for (let head = 0; head < order.length; head++) for (const p of back[order[head]])
      if (left[p] < 0) { left[p] = left[order[head]] + 1; order.push(p); }
    return {b, at, next, left, order, stuck: at.length - order.length};
  }

  /** A shortest solution as a word of letters, or null. */
  function solve(d) {
    const g = graph(d);
    if (!g || g.left[0] < 0) return null;
    let k = 0, word = "";
    while (g.left[k]) {
      const t = g.next[k].findIndex(n => g.left[n] === g.left[k] - 1);
      word += tilts[t]; k = g.next[k][t];
    }
    return {word, par: word.length, states: g.at.length, stuck: g.stuck};
  }

  const api = {tilts, random, board, fill, tilt, won, graph, solve};
  globalThis.Landslide = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
