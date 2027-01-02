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

  /** Every state that clean tilts can reach from the start, or from a list of states:
   *  next[k] lists the four results, left[k] the tilts still needed and stuck counts the
   *  states without a way out. Null when there are more than limit. */
  function graph(d, limit = 60000, from) {
    const b = plan(d), {N} = b, at = [], id = new Map(), next = [];
    if (!fill(b, b.start)) throw Error("Two pieces overlap");
    const find = s => { const key = code(b, s); let n = id.get(key); if (n === undefined) { id.set(key, n = at.length); at.push(s); } return n; };
    (from || [b.start]).forEach(find);
    for (let k = 0; k < at.length; k++) {
      if (at.length > limit) return null;
      next.push(at[k][0] === N ? [k, k, k, k] : [0, 1, 2, 3].map(t => find(tilt(b, at[k], t))));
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

  /** One piece one cell further: [[side, state]] for everything that is free to move. The
   *  coin may also go out through the slot and come back in. */
  function nudges(b, s) {
    const {w, h, N, kind, len, grid} = b, door = b.slot * w + w - 1, out = s[0] === N, list = [];
    fill(b, s);
    const to = (i, c) => { const e = s.slice(); e[i] = c; return e; };
    if (out && !grid[door]) list.push([0, to(0, door)]);
    for (let i = out ? 1 : 0; i < s.length; i++) for (let t = 0; t < 4; t++) if (kind[i] & (t < 2 ? 1 : 2)) {
      const unit = t < 2 ? 1 : w, c = s[i] + (t & 1 ? len[i] - 1 : 0) * unit, v = t < 2 ? c % w : c / w | 0;
      if (!i && t === 1 && c === door) list.push([t, to(0, N)]);
      else if ((t & 1 ? v < (t < 2 ? w : h) - 1 : v) && !grid[c + (t & 1 ? unit : -unit)]) list.push([t, to(i, s[i] + (t & 1 ? unit : -unit))]);
    }
    return list;
  }

  /** The whole world of a box: every position that any handling can lead to, shaking and
   *  putting the coin back in through the slot included. size counts them. After a full tilt
   *  nothing can move any further to that side, so the positions in which the box can come
   *  to rest are those with such a side. They are returned as a graph. When stuck is 0, clean
   *  tilts free the coin from everywhere. Null when there are more than limit positions. */
  function world(d, limit = 1000000) {
    const b = plan(d), {w, h, N, kind, len, grid} = b, m = len.length, door = b.slot * w + w - 1, unit = kind.map(k => k === 1 ? 1 : w);
    // A position packs into one number: the coin's cell, then three bits for every bar.
    const base = b.start.map((c, i) => kind[i] === 1 ? c - c % w : c % w), place = Array(m), rest = [], s = Array(m);
    for (let i = m - 1, v = 1; i >= 0; i--, v *= 8) place[i] = v;
    const seen = new Set([b.start.reduce((v, c, i) => i ? v * 8 + (c - base[i]) / unit[i] : c, 0)]), o = place[0];
    let size = 0;
    for (const v of seen) {
      if (seen.size > limit) return null;
      let u = v, free = 0;                         // one bit for each side to which something can move
      grid.fill(0);
      for (let i = m - 1; i; i--) { const p = u % 8; u = (u - p) / 8; let c = s[i] = base[i] + p * unit[i]; for (let k = len[i]; k; k--, c += unit[i]) grid[c] = 1; }
      const c = s[0] = u;
      for (let i = 1; i < m; i++) {
        const p = (s[i] - base[i]) / unit[i], t = kind[i] === 1 ? 1 : 4;
        if (p && !grid[s[i] - unit[i]] && s[i] - unit[i] !== c) { seen.add(v - place[i]); free |= t; }
        const e = s[i] + len[i] * unit[i];
        if (p + len[i] < (t === 1 ? w : h) && !grid[e] && e !== c) { seen.add(v + place[i]); free |= 2 * t; }
      }
      if (c === N) { if (!grid[door]) seen.add(v - (N - door) * o); continue; }
      size++;
      if (c % w && !grid[c - 1]) { seen.add(v - o); free |= 1; }
      if (c === door) { seen.add(v + (N - door) * o); free |= 2; } else if (c % w < w - 1 && !grid[c + 1]) { seen.add(v + o); free |= 2; }
      if (c >= w && !grid[c - w]) { seen.add(v - w * o); free |= 4; }
      if (c < N - w && !grid[c + w]) { seen.add(v + w * o); free |= 8; }
      if (free < 15) rest.push(s.slice());
    }
    return {...graph(d, Infinity, rest), size, rest: rest.length};
  }

  /** One list of tilts that frees the coin from every state of a graph without a look. It
   *  exists exactly when none of them is stuck. Each round takes the state that is closest
   *  to the way out and plays it, and all the others move along. */
  function blind(g) {
    const {next, left} = g; let crowd = [...next.keys()].filter(k => left[k]), word = "";
    while (crowd.length) {
      let k = crowd.reduce((p, q) => left[q] < left[p] ? q : p);
      if (left[k] < 0) return null;
      while (left[k]) { const t = next[k].findIndex(n => left[n] === left[k] - 1); word += sides[t]; k = next[k][t]; crowd = [...new Set(crowd.map(n => next[n][t]))].filter(n => left[n]); }
    }
    return word;
  }

  /** Strokes for somebody who could stop every single piece wherever he likes. No trick
   *  with the box gets the coin out in fewer. */
  function least(d) {
    const b = plan(d), mark = new Map(); let now = [b.start];
    for (let n = 1; now.length; n++) {
      const fresh = [];
      for (let t = 0; t < 4; t++) for (const stack = now.slice(); stack.length;) for (const [u, s] of nudges(b, stack.pop())) if (u === t) {
        if (s[0] === b.N) return n;
        const key = code(b, s), m = mark.get(key) || 0;
        if (m & 1 << t) continue;
        if (!m) fresh.push(s);
        mark.set(key, m | 1 << t); stack.push(s);
      }
      now = fresh;
    }
    return Infinity;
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

  /** Strokes after which 10, 50 and 90 of 100 players who move at random have the coin.
   *  Clean strokes take either side of the axis whose turn it is and go all the way. Rough
   *  ones take any side and stop anywhere, like shaking. Nothing is sampled: the chance of
   *  every position is carried along stroke by stroke. Once the same share gets out of every
   *  pair of strokes, that share is repeated. Null when there are more than limit positions. */
  function shaken(d, rough, limit = 20000, far = 1e6) {
    const b = plan(d), ways = rough ? 4 * (b.w - 1) : 2, at = [null], turn = [0], id = new Map(), next = Array(ways).fill(0);
    const find = (s, a) => {
      if (s[0] === b.N) return 0;
      const key = 2 * code(b, s) + a; let n = id.get(key);
      if (n === undefined) { id.set(key, n = at.length); at.push(s); turn.push(a); }
      return n;
    };
    const first = rough ? [find(b.start, 0)] : [find(b.start, 0), find(b.start, 1)];
    for (let k = 1; k < at.length; k++) {
      if (at.length > limit) return null;
      if (rough) for (let t = 0; t < 4; t++) for (let r = 1; r < b.w; r++) next.push(find(tilt(b, at[k], t, r), 0));
      else for (let t = 2 * turn[k]; t < 2 * turn[k] + 2; t++) next.push(find(tilt(b, at[k], t), 1 - turn[k]));
    }
    const n = at.length, out = [], marks = [.9, .5, .1], keep = [1, 1];
    let p = new Float64Array(n), q = new Float64Array(n), left = 1, steady = false, old = 0;
    for (const k of first) p[k] = 1 / first.length;
    for (let k = 1, check = 64; marks.length && k < far; k++) {
      if (steady) left *= keep[k & 1];
      else {
        q.fill(0);
        for (let i = 1, j = ways; i < n; i++) { const v = p[i] / ways; for (const e = j + ways; j < e; j++) q[next[j]] += v; }
        let now = q[0] = 0;
        for (let i = 1; i < n; i++) now += q[i];
        keep[k & 1] = now / left; left = now; [p, q] = [q, p];
        if (k === check) { const lost = 1 - keep[0] * keep[1]; check *= 2; steady = Math.abs(lost - old) < .002 * old; old = lost; }
      }
      while (marks.length && left <= marks[0]) { out.push(k); marks.shift(); }
    }
    return [...out, ...marks.map(() => far)];
  }

  /** Strokes between two escapes while somebody shakes the box and starts again each time.
   *  A quick sample for the search. shaken gives the exact figures. */
  function pace(d, cap = 8000) {
    const b = plan(d), dice = random(9);
    let s = b.start, out = 0, k = 0;
    while (k < cap && out < 4) { s = tilt(b, s, dice(4), 1 + dice(b.w - 1)); k++; if (s[0] === b.N) { out++; s = b.start; } }
    return out ? k / out : 2 * cap;
  }

  /** Lay the coin and the bars, given as [axis, cells], at random. Null when they do not fit. */
  function scatter(w, h, slot, bars, dice) {
    const used = new Uint8Array(w * h), d = {w, h, slot, coin: [0, 0], bars: []};
    for (const [axis, n] of bars) for (let t = 0; ; t++) {
      if (t === 60) return null;
      const x = dice(axis === "x" ? w - n + 1 : w), y = dice(axis === "y" ? h - n + 1 : h);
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

  // One set of pieces serves every level and every seed: four bars that lie across and four
  // that lie upright. The slot is in the front right corner.
  const kit = {w: 6, h: 6, slot: 5, bars: [["x", 3], ["y", 3], ["x", 2], ["y", 2], ["x", 2], ["y", 2], ["x", 2], ["y", 2]]};
  // Tilts of the shortest solution, least share of live steps, longest dull run, strokes a
  // shaker needs, finds to pick the best from.
  const grades = [
    {lo: 5, hi: 8, live: .3, dull: 2, strokes: 0, finds: 3},
    {lo: 9, hi: 13, live: .4, dull: 2, strokes: 600, finds: 3},
    {lo: 14, hi: 19, live: .45, dull: 3, strokes: 1500, finds: 3},
    {lo: 20, hi: 30, live: .45, dull: 4, strokes: 3000, finds: 3}];

  /** True when shaking can lead to a position without a way out. A sample that finds most
   *  such boxes before the full search of world. */
  function risky(d, rounds = 1200) {
    const b = plan(d), dice = random(4), from = []; let s = b.start;
    for (let k = 1; k <= rounds; k++) { const e = tilt(b, s, dice(4), 1 + dice(b.w - 1)); if (e[0] < b.N) s = e; if (k % 30 === 0) from.push(s); }
    const g = graph(d, 30000, from);
    return !g || g.stuck > 0;
  }

  /** A new box for a level and a seed. Random layouts are tried until enough of them resist
   *  shaking and have a start with many tempting wrong sides. The best one that can never
   *  get stuck is taken. */
  function make(level, seed, tries = 40000) {
    const G = grades[level], dice = random(seed * 4 + level), finds = [];
    let count = 0;
    while (count < tries) {
      for (; count < tries && finds.length < G.finds; count++) {
        const d = scatter(kit.w, kit.h, kit.slot, kit.bars, dice), g = d && graph(d, 3000);
        if (!g || g.stuck) continue;
        // Everything lies at the front already, so the first tilt is to a side.
        const fit = [...g.left.keys()].filter(k => g.left[k] >= G.lo && g.left[k] <= G.hi && g.next[k][3] === k);
        if (!fit.length) continue;
        const k = fit[dice(fit.length)], q = quality(g, k, 1);
        if (q.live < G.live || q.dull > G.dull) continue;
        const e = moved(d, g.at[k]);
        if (pace(e, 4 * G.strokes) < G.strokes || risky(e)) continue;
        finds.push({d: e, par: g.left[k], states: g.at.length, ...q, score: q.live + q.trap - q.dull / g.left[k]});
      }
      finds.sort((p, q) => q.score - p.score);
      while (finds.length) { const all = world(finds[0].d); if (all && !all.stuck) return {...finds[0], world: all, count}; finds.shift(); }
    }
    return null;
  }

  const api = {sides, kit, grades, random, parse, plan, fill, show, tilt, code, graph, solve, replay, nudges, world, blind, least, away, quality, pace, shaken, scatter, moved, risky, make};
  globalThis.Landslide = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
