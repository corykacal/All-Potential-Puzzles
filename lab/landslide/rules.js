// Landslide: free a coin from a box in which every bar slides at once.
// Still missing: the boxes of the 7 by 7 floor. make still draws 6 by 6 boxes that have no reset.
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

  /** The natural logarithm from plain arithmetic, so that every machine gets the same last digit. */
  function ln(x) {
    let k = 0, sum = 0;
    while (x < .75) { x *= 2; k--; }
    while (x > 1.5) { x /= 2; k++; }
    const t = (x - 1) / (x + 1), q = t * t;
    for (let i = 23; i > 0; i -= 2) sum = sum * q + 1 / i;
    return k * 0.6931471805599453 + 2 * t * sum;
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
        // Start from a rest position in which everything lies at the front, towards the player.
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

  // ---- The fast part: the same tips on a few whole numbers. The search, the tests and the blind shakers use it. ----

  const clz = Math.clz32;

  /** A box held as lanes. Bar i across lies in row[i] at p[i], upright j in column col[j] at q[j]. The order in a
   *  lane never changes, so these places say everything. A position packs into one number: the coin's cell, or
   *  w * h when it is outside, times `unit`, plus one digit for every bar. bits sets the room for E.clean. */
  function engine(w, h, slot, bits = 16) {
    const N = w * h, list = () => new Int32Array(12), mask = new Int32Array(Math.max(w, h));
    const row = list(), xn = list(), xf = list(), p = list(), rx = list(), col = list(), yn = list(), yf = list(), q = list(), ry = list();
    let nx = 0, ny = 0, cx = 0, cy = 0;
    const E = {w, h, slot, N, row, xn, xf, p, rx, col, yn, yf, q, ry};

    /** The lengths of the bars in every row from the left and in every column from the back. */
    E.lay = (x, y) => {
      nx = ny = 0; E.unit = 1;
      x.forEach((lens, r) => lens.forEach(n => { row[nx] = r; xn[nx] = n; xf[nx] = (1 << n) - 1; p[nx] = 0; E.unit *= rx[nx++] = w - n + 1; }));
      y.forEach((lens, c) => lens.forEach(n => { col[ny] = c; yn[ny] = n; yf[ny] = (1 << n) - 1; q[ny] = 0; E.unit *= ry[ny++] = h - n + 1; }));
      E.nx = nx; E.ny = ny; cx = w; cy = slot;
    };
    /** The lanes of a board from parse. */
    E.lanes = d => {
      const lane = (axis, room, at, place) => Array.from({length: room}, (_, l) => d.bars.filter(b => b.axis === axis && b[at] === l).sort((a, b) => a[place] - b[place]));
      return [lane("x", h, "y", "x"), lane("y", w, "x", "y")];
    };
    E.load = d => {
      const [x, y] = E.lanes(d), flat = [x.flat(), y.flat()];
      E.lay(x.map(l => l.map(b => b.n)), y.map(l => l.map(b => b.n)));
      flat[0].forEach((b, i) => { p[i] = b.x; }); flat[1].forEach((b, j) => { q[j] = b.y; });
      [cx, cy] = d.coin;
    };
    E.get = () => {
      let v = cx === w ? N : cy * w + cx;
      for (let i = 0; i < nx; i++) v = v * rx[i] + p[i];
      for (let j = 0; j < ny; j++) v = v * ry[j] + q[j];
      return v;
    };
    E.set = v => {
      for (let j = ny - 1; j >= 0; j--) { const r = ry[j], u = Math.floor(v / r); q[j] = v - u * r; v = u; }
      for (let i = nx - 1; i >= 0; i--) { const r = rx[i], u = Math.floor(v / r); p[i] = v - u * r; v = u; }
      if (v === N) { cx = w; cy = slot; } else { cx = v % w; cy = v / w | 0; }
    };
    E.out = () => cx === w;
    /** How far the coin is from the outside, as a glance tells. */
    E.away = () => cx === w ? 0 : w - cx + Math.abs(slot - cy);
    E.board = () => {
      const bars = [];
      for (let i = 0; i < nx; i++) bars.push({axis: "x", x: p[i], y: row[i], n: xn[i]});
      for (let j = 0; j < ny; j++) bars.push({axis: "y", x: col[j], y: q[j], n: yn[j]});
      return {w, h, slot, coin: [cx, cy], bars};
    };

    // One number per row or column holds the cells that are taken. low: the first cell that a piece at a can slide to.
    // high: the number of free cells above it, when f holds what lies there and n is the way to the wall.
    const low = (m, a) => 32 - clz(m & (1 << a) - 1), high = (f, n) => f ? 31 - clz(f & -f) : n;
    const left = reach => { const m = mask[cy]; let u = low(m, cx); if (cx - u > reach) u = cx - reach; cx = u; if (u < w) mask[cy] = m | 1 << u; };
    const right = reach => { if (cx === w) return; const m = mask[cy]; let u = high(m >> cx + 1, cy === slot ? w - cx : w - 1 - cx); if (u > reach) u = reach; cx += u; if (cx < w) mask[cy] = m | 1 << cx; };
    const back = reach => { const m = mask[cx]; let u = low(m, cy); if (cy - u > reach) u = cy - reach; cy = u; mask[cx] = m | 1 << u; };
    const front = reach => { const m = mask[cx]; let u = high(m >> cy + 1, h - 1 - cy); if (u > reach) u = reach; cy += u; mask[cx] = m | 1 << cy; };
    /** Side t goes down. Nothing travels more than `reach` cells. A coin outside comes back in on the left tip when its cell is free. */
    E.tip = (t, reach = 99) => {
      let wait = t < 2 || cx < w;                  // the coin moves when its turn in the lane comes
      mask.fill(0);
      if (t < 2) for (let j = 0; j < ny; j++) { const b = 1 << col[j]; for (let r = q[j], e = r + yn[j]; r < e; r++) mask[r] |= b; }
      else for (let i = 0; i < nx; i++) { const b = 1 << row[i]; for (let x = p[i], e = x + xn[i]; x < e; x++) mask[x] |= b; }
      if (t === 0) {
        for (let i = 0; i < nx; i++) {
          const y = row[i], a = p[i]; if (wait && y === cy && a > cx) { left(reach); wait = false; }
          const m = mask[y]; let u = low(m, a); if (a - u > reach) u = a - reach; p[i] = u; mask[y] = m | xf[i] << u;
        }
        if (wait) left(reach);
      } else if (t === 1) {
        for (let i = nx - 1; i >= 0; i--) {
          const y = row[i], a = p[i]; if (wait && y === cy && a < cx) { right(reach); wait = false; }
          const n = xn[i], m = mask[y]; let u = high(m >> a + n, w - n - a); if (u > reach) u = reach; p[i] = a + u; mask[y] = m | xf[i] << a + u;
        }
        if (wait) right(reach);
      } else if (t === 2) {
        for (let j = 0; j < ny; j++) {
          const x = col[j], a = q[j]; if (wait && x === cx && a > cy) { back(reach); wait = false; }
          const m = mask[x]; let u = low(m, a); if (a - u > reach) u = a - reach; q[j] = u; mask[x] = m | yf[j] << u;
        }
        if (wait) back(reach);
      } else {
        for (let j = ny - 1; j >= 0; j--) {
          const x = col[j], a = q[j]; if (wait && x === cx && a < cy) { front(reach); wait = false; }
          const n = yn[j], m = mask[x]; let u = high(m >> a + n, h - n - a); if (u > reach) u = reach; q[j] = a + u; mask[x] = m | yf[j] << a + u;
        }
        if (wait) front(reach);
      }
    };

    // A table with open addressing finds a position again. Every position has a number in the order it was met.
    const H = 1 << bits, key = new Float64Array(H), val = new Int32Array(H), used = new Int32Array(H), at = new Float64Array(H);
    const next = new Int32Array(4 * H), dist = new Int32Array(H), head = new Int32Array(H), link = new Int32Array(4 * H), todo = new Int32Array(H), seen = new Int8Array(H);
    let stamp = 0;
    Object.assign(E, {at, next, left: dist, seen});
    /** All positions that whole tips reach from a list of positions: their number, or 0 when there are more than limit.
     *  Then E.next holds the four followers of each, E.left the tips still needed or -1, E.seen the glance of E.away
     *  and E.stuck the number of positions without a way out. */
    E.clean = (starts, limit = 20000) => {
      let n = 0, m = 0;
      stamp++;
      const find = v => {
        let k = (v * 0.6180339887498949 % 1) * H | 0;
        while (used[k] === stamp) { if (key[k] === v) return val[k]; k = k + 1 & H - 1; }
        used[k] = stamp; key[k] = v; at[n] = v; val[k] = n; dist[n] = head[n] = -1;
        return n++;
      };
      for (const v of starts) find(v);
      for (let k = 0; k < n; k++) {
        if (n > limit) return 0;
        E.set(at[k]); seen[k] = E.away();
        for (let t = 0; t < 4; t++) if (!seen[k]) next[4 * k + t] = k; else { if (t) E.set(at[k]); E.tip(t); next[4 * k + t] = find(E.get()); }
      }
      for (let k = 0; k < n; k++) {
        if (!seen[k]) { dist[k] = 0; todo[m++] = k; }
        else for (let e = 4 * k; e < 4 * k + 4; e++) { const u = next[e]; if (u !== k) { link[e] = head[u]; head[u] = e; } }
      }
      for (let i = 0; i < m; i++) for (let e = head[todo[i]]; e >= 0; e = link[e]) { const k = e >> 2; if (dist[k] < 0) { dist[k] = dist[todo[i]] + 1; todo[m++] = k; } }
      E.stuck = n - m; E.size = n;
      return n;
    };
    return E;
  }

  // A simulated player on the graph that E.clean has just built. He looks one or two tips ahead, likes the coin near
  // the slot, avoids the last ten positions he remembers, never tips back and forth, and is careless now and then:
  // every option gets a random bonus that follows the Gumbel law.
  const noise = Float64Array.from({length: 1024}, (_, k) => -ln(-ln((k + .5) / 1024)));
  function person(E, dice, limit = 3000, start = 0) {
    const {next, seen, left} = E, count = E.count || (E.count = new Uint8Array(1 << 20)), memory = [start];
    count.fill(0, 0, E.size); count[start] = 1;
    const look = (s, last, depth) => {
      if (!left[s]) return -5;
      let best = seen[s] + (count[s] ? 3 : 0);
      if (depth) for (let t = 0; t < 4; t++) {
        const u = next[4 * s + t]; if (u === s || t >> 1 === last) continue;
        const x = look(u, t >> 1, depth - 1) + .3; if (x < best) best = x;
      }
      return best;
    };
    let s = start, last = -1, k = 0;
    while (left[s] && k < limit) {
      const depth = 1 + dice(2);
      let any = false, best = Infinity, pick = -1, side = 0;
      for (let t = 0; t < 4; t++) if (next[4 * s + t] !== s && t >> 1 !== last) any = true;
      for (let t = 0; t < 4; t++) {
        const u = next[4 * s + t]; if (u === s || any && t >> 1 === last) continue;
        const v = look(u, t >> 1, depth) + (count[u] ? 3 : 0) - noise[dice(1024)];
        if (v < best) { best = v; pick = u; side = t >> 1; }
      }
      if (pick < 0) return limit;
      s = pick; last = side; k++; memory.push(s); count[s]++;
      if (memory.length > 10) count[memory.shift()]--;
    }
    return k;
  }
  /** Tips that 10 %, half and 90 % of the simulated players need. Null when one of them does not get out. */
  function effort(E, runs = 200, start = 0) {
    const dice = random(9), all = [];
    for (let i = 0; i < runs; i++) { const k = person(E, dice, 3000, start); if (k >= 3000) return null; all.push(k); }
    all.sort((a, b) => a - b);
    return [all[runs * .1 | 0], all[runs * .5 | 0], all[runs * .9 | 0]];
  }

  // Blind shakers, people who do not look: 0 takes any side each time, 1 goes back and forth, 2 and 3 go round and
  // round, 4 to 7 pull mostly towards one corner. Their strokes end anywhere. 8 to 15 do the same with full strokes.
  // 16 to 18 roll the box like a wheel, one way, the other way, or either way each time.
  const shakers = 19, round = [[2, 3, 1, 0], [3, 2, 0, 1]], corner = [[0, 2], [1, 2], [1, 3], [0, 3]];
  function turn(m, t, dice) {
    if (!m) return dice(4);
    const r = dice(100);
    if (m === 1) return r < 80 ? t ^ 1 : (t < 2 ? 2 : 0) + (r & 1);
    if (m < 4) return r < 80 ? round[m - 2][t] : dice(4);
    return corner[m - 4][r & 1] ^ (r >= 80);
  }
  /** Over a corner from side a to side b: cleanly, with a few loose steps of both sides, or with both pulling until nothing moves. */
  function roll(E, a, b, dice) {
    const way = dice(3);
    if (way === 1) for (let j = 1 + dice(6); j; j--) E.tip(dice(2) ? a : b, 1 + dice(2));
    else if (way) for (let v = -1; ;) { E.tip(a); E.tip(b); const u = E.get(); if (u === v) break; v = u; E.tip(dice(2) ? a : b, 1 + dice(5)); }
    E.tip(b);
  }
  /** Share of `runs` tries in which shaker m has the coin out after at most `strokes` strokes from position v.
   *  1 as soon as more than `most` tries have succeeded. */
  function share(E, v, m, runs, strokes, dice, most = runs) {
    let out = 0;
    for (let n = 0; n < runs; n++) {
      let t = dice(4);
      E.set(v);
      for (let i = 0; i < strokes; i++) {
        if (m > 15) { const u = round[m < 18 ? (dice(10) ? m - 16 : 17 - m) : dice(2)][t]; roll(E, t, u, dice); t = u; }
        else { t = turn(m & 7, t, dice); E.tip(t, m > 7 ? 99 : 1 + dice(5)); }
        if (E.out()) { if (++out > most) return 1; break; }
      }
    }
    return out / runs;
  }

  const api = {sides, kit, grades, random, parse, plan, fill, show, tilt, code, graph, solve, replay, nudges, world, blind, least, away, quality, pace, shaken, scatter, moved, risky, make,
    ln, engine, person, effort, shakers, share, turn, roll};
  globalThis.Landslide = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
