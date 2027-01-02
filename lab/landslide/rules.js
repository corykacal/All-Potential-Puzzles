// Landslide: free a coin from a box in which every bar slides at once.
// Still missing: seeded generator, graded levels, parts, tests, pictures.
//
// One plain script for the browser and Node. No clock and no Math.random.
//
// A board is w columns by h rows, column 0 at the left and row 0 at the back.
// An "x" bar covers n cells of its row and only slides left and right. A "y"
// bar covers n cells of its column and only slides back and front. The coin
// takes one cell and goes both ways. It leaves through a slot in the right side
// that is too low for a bar. Nothing in the box is fixed.
//
// A state is a list of cells (y * w + x): the coin first, then the first cell
// of every bar. The coin is outside when its entry is w * h.
(() => {
  "use strict";
  const sides = "LRBF";                            // which side goes down: left, right, back, front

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

  /** Read a board from its picture, one letter per cell: o is the coin, a dot is
   *  empty, any other letter is a bar. The slot is at the end of the row with ">". */
  function parse(rows) {
    const bars = new Map(), h = rows.length, w = rows[0].replace(">", "").length, b = {w, h, slot: -1, coin: [0, 0], bars: []};
    rows.forEach((row, y) => [...row].forEach((c, x) => {
      if (c === ">") b.slot = y;
      else if (c === "o") b.coin = [x, y];
      else if (c !== ".") (bars.get(c) || bars.set(c, []).get(c)).push([x, y]);
    }));
    for (const k of [...bars.keys()].sort()) {
      const c = bars.get(k);
      b.bars.push({axis: c[0][1] === c[1][1] ? "x" : "y", x: c[0][0], y: c[0][1], n: c.length});
    }
    return b;
  }

  /** Fixed facts about the board in the shape the solver wants. */
  function plan(d) {
    const {w, h} = d, N = w * h;
    return {w, h, N, slot: d.slot, kind: [3, ...d.bars.map(p => p.axis === "x" ? 1 : 2)], len: [1, ...d.bars.map(p => p.n)],
      start: [d.coin[1] * w + d.coin[0], ...d.bars.map(p => p.y * w + p.x)], grid: new Int8Array(N)};
  }

  /** Lay the pieces on the grid as 1, 2, 3 and so on. False when two of them overlap. */
  function fill(b, s) {
    const {w, N, grid, kind, len} = b;
    grid.fill(0);
    for (let i = 0; i < s.length; i++) for (let k = 0, c = s[i]; k < len[i] && c < N; k++, c += kind[i] === 1 ? 1 : w) {
      if (grid[c]) return false;
      grid[c] = i + 1;
    }
    return true;
  }

  /** The picture of a state, the inverse of parse. */
  function show(b, s) {
    fill(b, s);
    return Array.from({length: b.h}, (_, y) => Array.from({length: b.w}, (_, x) => {
      const v = b.grid[y * b.w + x];
      return v > 1 ? String.fromCharCode(63 + v) : v ? "o" : ".";
    }).join("") + (y === b.slot ? ">" : ""));
  }

  /** Where everything lies after side t has gone down. Each lane is swept once from
   *  its low end, because bars of the other axis hold still and nothing can overtake. */
  function tilt(b, s, t) {
    const {w, h, N, grid, kind, len} = b, out = s.slice(), across = t < 2, move = across ? 1 : 2;
    fill(b, s);
    const lanes = across ? h : w, cells = across ? w : h, unit = across ? 1 : w, up = t & 1, step = up ? -unit : unit;
    for (let l = 0; l < lanes; l++) {
      let c = (across ? l * w : l) + (up ? (cells - 1) * unit : 0), free = c;
      for (let k = 0; k < cells; k++, c += step) {
        const i = grid[c] - 1;
        if (i < 0) continue;
        if (!(kind[i] & move)) { free = c + step; continue; }
        const n = len[i];
        out[i] = up ? free + step * (n - 1) : free;
        free += step * n; k += n - 1; c += step * (n - 1);
      }
    }
    if (t === 1 && out[0] === b.slot * w + w - 1) out[0] = N;
    return out;
  }

  const won = (b, s) => s[0] === b.N;

  /** A whole number for each state, small enough to be exact. */
  const code = (b, s) => {
    let v = s[0];
    for (let i = 1; i < s.length; i++) v = v * (b.kind[i] === 1 ? b.w : b.h) + (b.kind[i] === 1 ? s[i] % b.w : s[i] / b.w | 0);
    return v;
  };

  /** Every state that clean tilts can reach from the start: next[k] lists the four
   *  results, left[k] the tilts still needed (-1 when the coin can never get out). */
  function graph(d, limit = 60000, from) {
    const b = plan(d), first = from || b.start;
    if (!fill(b, first)) throw Error("Two pieces overlap");
    const at = [first], id = new Map([[code(b, first), 0]]), next = [];
    for (let k = 0; k < at.length; k++) {
      const row = [k, k, k, k];
      if (!won(b, at[k])) for (let t = 0; t < 4; t++) {
        const s = tilt(b, at[k], t), key = code(b, s);
        let n = id.get(key);
        if (n === undefined) { if (at.length >= limit) return null; id.set(key, n = at.length); at.push(s); }
        row[t] = n;
      }
      next.push(row);
    }
    const back = at.map(() => []), left = new Int32Array(at.length).fill(-1), todo = [];
    next.forEach((row, k) => row.forEach(t => { if (t !== k) back[t].push(k); }));
    at.forEach((s, k) => { if (won(b, s)) { left[k] = 0; todo.push(k); } });
    for (let i = 0; i < todo.length; i++) for (const p of back[todo[i]]) if (left[p] < 0) { left[p] = left[todo[i]] + 1; todo.push(p); }
    return {b, at, next, left, stuck: at.length - todo.length};
  }

  /** A shortest solution as letters, or null when there is none. */
  function solve(d, g = graph(d)) {
    if (!g || g.left[0] < 0) return null;
    let word = "";
    for (let k = 0; g.left[k];) { const t = g.next[k].findIndex(n => g.left[n] === g.left[k] - 1); word += sides[t]; k = g.next[k][t]; }
    return word;
  }

  const api = {sides, random, parse, plan, fill, show, tilt, won, code, graph, solve};
  globalThis.Landslide = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
