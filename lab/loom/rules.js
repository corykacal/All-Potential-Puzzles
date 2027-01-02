// Loom: a card slides under cross bars, and the goal is to get it out the other side.
// Rules, shortest solutions and measures. Still missing: seeded generator, solid model, sample cards.
//
// Every puzzle here is a set of sliders with whole stops. Each rule is a table
// for two sliders: t[u*mb+v] is 1 when slider a at u and slider b at v fit
// together. One push moves one slider any distance and ends on a stop.
(() => {
  "use strict";
  const Crossed = typeof require === "function" ? require("../flush-drawers/rules.js") : globalThis.CrossedRules;
  const range = n => Array.from({length: n}, (_, i) => i);

  // ---- A card -------------------------------------------------------------
  // card = {shift, tracks}. tracks[i] is the road for bar i, drawn as one string
  // per row of the bar, "." for groove and "#" for wall. All strings are as long
  // as the card, and their first letter is at the edge that goes in first. Pins
  // stand `shift` columns apart, so pin i is `shift*i` columns behind pin 0.

  /** The card as slider 0 and the bars as sliders 1 and up. Stop 0 is fully out on the entry side. */
  function weave({shift, tracks}) {
    const length = tracks[0][0].length, last = length + shift * (tracks.length - 1) + 1;
    const rules = tracks.map((track, i) => ({a: 0, b: i + 1, t: range((last + 1) * track.length).map(k => {
      const depth = (k / track.length | 0) - 1 - shift * i;
      return depth < 0 || depth >= length || track[k % track.length][depth] === "." ? 1 : 0;
    })}));
    return {stops: [last + 1, ...tracks.map(t => t.length)], rules, start: [0, ...tracks.map(() => 0)],
      won: list => list[0] === last, far: list => last - list[0]};
  }

  // ---- Positions ----------------------------------------------------------

  /** Every position as one number, and which of them are legal. */
  function space(p) {
    const n = p.stops.length, step = Array(n).fill(1);
    for (let i = n - 2; i >= 0; i--) step[i] = step[i + 1] * p.stops[i + 1];
    const size = step[0] * p.stops[0], ok = new Uint8Array(size).fill(1);
    for (const {a, b, t} of p.rules) for (let s = 0; s < size; s++)
      if (!t[(s / step[a] | 0) % p.stops[a] * p.stops[b] + (s / step[b] | 0) % p.stops[b]]) ok[s] = 0;
    return {n, step, size, ok, stops: p.stops};
  }
  const code = (g, list) => list.reduce((s, v, i) => s + v * g.step[i], 0);
  const read = (g, s) => g.step.map((w, i) => (s / w | 0) % g.stops[i]);

  /** Every position a player can reach, each with its [position, slider] pushes. Same form as in flush-drawers. */
  function graph(p) {
    const g = space(p), id = new Int32Array(g.size).fill(-1), order = [code(g, p.start)], next = [];
    if (!g.ok[order[0]]) throw Error("The start is blocked");
    id[order[0]] = 0;
    for (let h = 0; h < order.length; h++) {
      const s = order[h], out = [];
      for (let i = 0; i < g.n; i++) for (const e of [-1, 1]) {
        const w = g.step[i], at = (s / w | 0) % g.stops[i];
        for (let v = at + e, t = s + e * w; v >= 0 && v < g.stops[i] && g.ok[t]; v += e, t += e * w) {
          if (id[t] < 0) { id[t] = order.length; order.push(t); }
          out.push([id[t], i]);
        }
      }
      next.push(out);
    }
    const at = order.map(s => read(g, s)), win = at.map(p.won), left = new Int32Array(order.length).fill(-1), todo = [];
    win.forEach((w, k) => { if (w) { left[k] = 0; todo.push(k); } });
    for (let h = 0; h < todo.length; h++) for (const [t] of next[todo[h]]) if (left[t] < 0) { left[t] = left[todo[h]] + 1; todo.push(t); }
    return {size: order.length, at, next, win, left, seen: at.map(p.far || (() => 0))};
  }

  /** A shortest solution as [slider, from stop, to stop] pushes, or null. */
  function solve(p, G = graph(p)) {
    if (G.left[0] < 0) return null;
    const path = [];
    for (let s = 0; G.left[s] > 0;) {
      const [t, i] = G.next[s].find(x => G.left[x[0]] === G.left[s] - 1);
      path.push([i, G.at[s][i], G.at[t][i]]);
      s = t;
    }
    return path;
  }

  /** Follow pushes one stop at a time. Returns the last position, or throws where a step is blocked. */
  function replay(p, path) {
    const at = p.start.slice(), fits = () => p.rules.every(({a, b, t}) => t[at[a] * p.stops[b] + at[b]]);
    if (!fits()) throw Error("The start is blocked");
    path.forEach(([i, from, to], k) => {
      if (at[i] !== from) throw Error("Step " + (k + 1) + " starts from the wrong stop");
      while (at[i] !== to) {
        at[i] += to > at[i] ? 1 : -1;
        if (at[i] < 0 || at[i] >= p.stops[i] || !fits()) throw Error("Step " + (k + 1) + " is blocked");
      }
    });
    return at;
  }

  const api = {range, weave, space, code, read, graph, solve, replay, random: Crossed.random, play: Crossed.play};
  globalThis.LoomRules = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
