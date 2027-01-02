// Landslide: free a coin from a box in which every bar slides at once.
// Still missing: graded levels, parts, tests, pictures.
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
    const bars = new Map(), h = rows.length, w = rows[0].replace(">", "").length, d = {w, h, slot: -1, coin: [0, 0], bars: []};
    rows.forEach((row, y) => [...row].forEach((c, x) => {
      if (c === ">") d.slot = y;
      else if (c === "o") d.coin = [x, y];
      else if (c !== ".") (bars.get(c) || bars.set(c, []).get(c)).push([x, y]);
    }));
    for (const k of [...bars.keys()].sort()) {
      const c = bars.get(k);
      d.bars.push({axis: c[0][1] === c[1][1] ? "x" : "y", x: c[0][0], y: c[0][1], n: c.length});
    }
    return d;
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
   *  its low end: bars of the other axis hold still and nothing can overtake, so the
   *  result does not depend on which piece starts first. In a short stroke nothing
   *  travels more than `reach` cells. */
  function tilt(b, s, t, reach = 99) {
    const {w, h, N, grid, kind, len} = b, out = s.slice(), across = t < 2, move = across ? 1 : 2, up = t & 1;
    const lanes = across ? h : w, cells = across ? w : h, unit = across ? 1 : w, step = up ? -unit : unit;
    fill(b, s);
    for (let l = 0; l < lanes; l++) {
      const low = (across ? l * w : l) + (up ? (cells - 1) * unit : 0);
      for (let k = 0, free = 0; k < cells; k++) {
        const i = grid[low + k * step] - 1;
        if (i < 0) continue;
        if (!(kind[i] & move)) { free = k + 1; continue; }
        if (!i && t === 1 && l === b.slot && !free && reach > k) { out[0] = N; continue; }
        const n = len[i], to = Math.max(free, k - reach);
        out[i] = low + step * (up ? to + n - 1 : to);
        free = to + n; k += n - 1;
      }
    }
    return out;
  }

  /** A whole number for each state, small enough to be exact. */
  const code = (b, s) => {
    let v = s[0];
    for (let i = 1; i < s.length; i++) v = v * (b.kind[i] === 1 ? b.w : b.h) + (b.kind[i] === 1 ? s[i] % b.w : s[i] / b.w | 0);
    return v;
  };

  /** Tilts still needed from every state, -1 when the coin can never get out. */
  function distances(next, won) {
    const back = next.map(() => []), left = new Int32Array(next.length).fill(-1), todo = [];
    next.forEach((row, k) => row.forEach(t => { if (t !== k) back[t].push(k); }));
    next.forEach((_, k) => { if (won(k)) { left[k] = 0; todo.push(k); } });
    for (let i = 0; i < todo.length; i++) for (const p of back[todo[i]]) if (left[p] < 0) { left[p] = left[todo[i]] + 1; todo.push(p); }
    return left;
  }

  /** Every state that clean tilts can reach: next[k] lists the four results, left[k]
   *  the tilts still needed and stuck counts the states without a way out. */
  function graph(d, limit = 60000) {
    const b = plan(d), {N} = b;
    if (!fill(b, b.start)) throw Error("Two pieces overlap");
    const at = [b.start], id = new Map([[code(b, b.start), 0]]), next = [];
    for (let k = 0; k < at.length; k++) {
      const row = [k, k, k, k];
      if (at[k][0] < N) for (let t = 0; t < 4; t++) {
        const s = tilt(b, at[k], t), key = code(b, s);
        let n = id.get(key);
        if (n === undefined) { if (at.length >= limit) return null; id.set(key, n = at.length); at.push(s); }
        row[t] = n;
      }
      next.push(row);
    }
    const left = distances(next, k => at[k][0] === N);
    return {b, at, next, left, stuck: left.reduce((a, v) => a + (v < 0), 0)};
  }

  /** A shortest solution as letters, or null when there is none. */
  function solve(d, g = graph(d)) {
    if (!g || g.left[0] < 0) return null;
    let word = "";
    for (let k = 0; g.left[k];) { const t = g.next[k].findIndex(n => g.left[n] === g.left[k] - 1); word += sides[t]; k = g.next[k][t]; }
    return word;
  }

  /** The state after a word of tilts. */
  const replay = (d, word) => { const b = plan(d); return [...word].reduce((s, c) => tilt(b, s, sides.indexOf(c)), b.start); };

  /** Everything that any handling can reach, shaking, short strokes and slanted tilts
   *  included: one piece moves one cell at a time. dead counts the positions that clean
   *  tilts cannot solve. least is the number of strokes for somebody who could stop
   *  every single piece wherever he likes, so no trick with the box is shorter. */
  function loose(d, limit = 400000) {
    const b = plan(d), {w, N, kind, len, grid} = b, at = [b.start], id = new Map([[code(b, b.start), 0]]), next = [], hop = [];
    const find = s => { const key = code(b, s); let n = id.get(key); if (n === undefined) { id.set(key, n = at.length); at.push(s); } return n; };
    for (let k = 0; k < at.length; k++) {
      if (at.length > limit) return null;
      const s = at[k], row = [], list = [];
      if (s[0] < N) {
        fill(b, s);
        for (let i = 0; i < s.length; i++) for (let t = 0; t < 4; t++) if (kind[i] & (t < 2 ? 1 : 2)) {
          const end = t & 1 ? len[i] - 1 : 0, c = s[i] + end * (t < 2 ? 1 : w), v = t < 2 ? c % w : c / w | 0;
          if (!i && t === 1 && c === b.slot * w + w - 1) { const e = s.slice(); e[0] = N; list.push([t, find(e)]); continue; }
          if (t & 1 ? v === (t < 2 ? w : b.h) - 1 : !v) continue;
          const by = (t & 1 ? 1 : -1) * (t < 2 ? 1 : w);
          if (!grid[c + by]) { const e = s.slice(); e[i] += by; list.push([t, find(e)]); }
        }
        for (let t = 0; t < 4; t++) row.push(find(tilt(b, s, t)));
      }
      hop.push(list); next.push(row);
    }
    const left = distances(next, k => at[k][0] === N), mark = new Uint8Array(at.length);
    let least = 0, now = [0];
    for (let found = false; !found && now.length;) {
      const fresh = []; least++;
      for (let t = 0; t < 4; t++) for (const stack = now.slice(); stack.length;) for (const [u, n] of hop[stack.pop()]) if (u === t && !(mark[n] & 1 << t)) {
        if (!mark[n]) fresh.push(n);
        mark[n] |= 1 << t; stack.push(n);
        if (at[n][0] === N) found = true;
      }
      now = fresh;
    }
    return {size: at.length, dead: left.reduce((a, v) => a + (v < 0), 0), least};
  }

  /** How far the coin is from the outside, as a glance tells. */
  const away = (b, s) => s[0] === b.N ? 0 : b.w - s[0] % b.w + Math.abs(b.slot - (s[0] / b.w | 0));

  /** What makes a solution worth finding, averaged over a few shortest ones, without
   *  the last tilt. A wrong side can be taken back at once by the other side. It only
   *  counts when the next tilt along the other axis follows.
   *  live: share of steps whose wrong side leads at least three tilts off the solution.
   *  trap: share of steps whose wrong side costs at least three extra tilts.
   *  bait: share of live steps where that side also brings the coin at least as near.
   *  dull: longest run without a live step. off: steps that take the coin further away. */
  function quality(g, start = 0, tries = 4) {
    const {b, at, next, left} = g, dice = random(5), far = at.map(s => away(b, s));
    let live = 0, trap = 0, bait = 0, dull = 0, off = 0, steps = 0;
    for (let i = 0; i < tries; i++) {
      const path = [start], turn = [];
      for (let k = start; left[k];) { const good = [0, 1, 2, 3].filter(t => left[next[k][t]] === left[k] - 1), t = good[dice(good.length)]; turn.push(t); path.push(k = next[k][t]); }
      const on = new Set(path);
      // The furthest state that can be reached from u without touching the solution.
      const depth = u => { let far = 0; const seen = new Map(on.has(u) ? [] : [[u, 1]]); for (const [k, v] of seen) { far = v; for (const n of next[k]) if (!on.has(n) && !seen.has(n)) seen.set(n, v + 1); } return far; };
      let run = 0, longest = 0;
      for (let j = 0; j < turn.length - 1; j++) {
        const k = path[j], n = path[j + 1], u = next[k][turn[j] ^ 1], v = turn[j] < 2 ? 2 : 0;
        steps++;
        if (2 + Math.min(...[v, v + 1].map(x => left[next[u][x]] < 0 ? 99 : left[next[u][x]])) - left[k] >= 3) trap++;
        if (depth(u) >= 3) { live++; run = 0; if (far[u] <= far[n]) bait++; } else longest = Math.max(longest, ++run);
        if (far[n] > far[k]) off++;
      }
      dull += longest;
    }
    return {live: live / (steps || 1), trap: trap / (steps || 1), bait: bait / (live || 1), dull: dull / tries, off: off / tries};
  }

  /** Strokes until luck alone frees the coin: the quickest tenth, the middle and the
   *  slowest tenth. Clean strokes change the axis every time and go all the way. Rough
   *  ones take any side and stop anywhere, like shaking. */
  function shaken(d, rough, runs = 200, limit = 20000, seed = 7) {
    const b = plan(d), dice = random(seed), all = [];
    for (let r = 0; r < runs; r++) {
      let s = b.start, k = 0;
      for (let axis = dice(2); s[0] < b.N && k < limit; k++, axis ^= 1) s = rough ? tilt(b, s, dice(4), 1 + dice(b.w - 1)) : tilt(b, s, 2 * axis + dice(2));
      all.push(k);
    }
    all.sort((x, y) => x - y);
    return [.1, .5, .9].map(p => all[Math.floor(p * runs)]);
  }

  /** Lay bars of the given lengths and the coin at random. Null when they do not fit. */
  function scatter(w, h, slot, lengths, dice) {
    const used = new Uint8Array(w * h), d = {w, h, slot, coin: [0, 0], bars: []};
    for (const n of lengths) for (let t = 0; ; t++) {
      if (t === 60) return null;
      const axis = dice(2) ? "x" : "y", x = dice(axis === "x" ? w - n + 1 : w), y = dice(axis === "y" ? h - n + 1 : h);
      const c = Array.from({length: n}, (_, k) => axis === "x" ? y * w + x + k : (y + k) * w + x);
      if (c.some(i => used[i])) continue;
      for (const i of c) used[i] = 1;
      d.bars.push({axis, x, y, n}); break;
    }
    const free = [...used.keys()].filter(i => !used[i]), c = free[dice(free.length)];
    d.coin = [c % w, c / w | 0];
    return d;
  }

  /** The same board with its pieces where state s has them, bars in reading order. */
  function moved(d, s) {
    const bars = d.bars.map((p, i) => ({...p, x: s[i + 1] % d.w, y: s[i + 1] / d.w | 0})).sort((p, q) => p.y * d.w + p.x - q.y * d.w - q.x);
    return {...d, coin: [s[0] % d.w, s[0] / d.w | 0], bars};
  }

  const api = {sides, random, parse, plan, fill, show, tilt, code, graph, solve, replay, loose, away, quality, shaken, scatter, moved};
  globalThis.Landslide = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
