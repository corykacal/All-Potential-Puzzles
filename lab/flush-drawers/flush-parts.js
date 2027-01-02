// Unfinished: no click at the stops, no test file, strength not computed yet.
//
// The printable solids of Flush, in millimetres.
//
// A tray, two identical lower bars with two pegs each, two upper bars with two
// mazes each, and one lid. Lower bars slide front to back between the walls of
// the tray. Upper bars slide left to right between three deep rails under the
// lid. At home every bar end is level with the frame and every peg stands in
// the round socket in the middle of its maze.
//
// The lid drops on a little to the right and slides left. Dovetail hooks on the
// tray then hold it down everywhere, and a bump clicks into a dimple.
//
// World axes: x right, y away from the player, z up. Heights are whole 0.2 mm
// layers and every slope is 45 degrees or steeper, so nothing needs supports.
// Needs PuzzleSolid and CrossedWindow, and works in the browser and Node.
(() => {
  "use strict";
  if (typeof require === "function" && !globalThis.CrossedWindow) require("./window.js");
  const G = globalThis.PuzzleGeometry, S = globalThis.PuzzleSolid;

  /** Print settings. Anything here can be overridden by the third argument of parts(). */
  const defaults = {
    pitch: 9, lane: 7, pin: 5.4, soft: 1.8, // one stop, width of a maze lane, thickness of a peg, radius of maze corners
    socket: 5, ring: 1.4, // radius of the round home pocket, width of the slope around it
    rim: 4, rib: 8,     // bar beside a maze, wall between two bars
    edge: 14, strip: 11, lip: 1.8, // frame outside the bars, lid across the bar ends, lid over the long sides of the upper bars
    clear: .35, lift: .4, // sliding gap on each side, and above
    floor: 2.4, low: 7, high: 5, cover: 3, // heights of tray floor, lower bar, upper bar and lid
    dome: 1.4, moat: 9, // rounded tip of a peg, radius of the dark ring around it
    bite: 12, deep: 8,  // radius and depth of the finger notches
    bevel: .4, seam: .6, // broken edges of the bars, and of the frame
    slip: 6, grip: .3, snap: .6, // how far the lid slides, gap around its hooks, height of the bump that clicks (0 for none)
    mark: 2.8           // holes that tell how an upper bar lies
  };

  /** Every dimension that follows from a kit and the print settings. */
  function frame(kit, settings = {}) {
    const q = {...defaults, ...settings, sx: 1, sy: 1, nx: kit.nx, ny: kit.ny, m: kit.m};
    const mid = (q.m - 1) / 2;
    if (kit.home.some(h => h !== mid)) throw Error("Flush needs every home stop in the middle");
    q.W = (q.m - 1) * q.pitch + q.lane;       // one maze
    q.B = q.W + 2 * q.rim;                    // width of every bar
    q.S = q.B + q.rib + 2 * q.clear;          // from one bar to the next
    q.Lx = (q.ny * q.S - q.rib) / 2; q.Ly = (q.nx * q.S - q.rib) / 2; // inner faces of the outer walls
    q.Hx = q.Lx + q.edge; q.Hy = q.Ly + q.edge; // outer faces of the frame and ends of the bars
    q.zA = q.floor + q.lift + q.low;          // top of the tray walls
    q.zB = q.zA + q.high + q.lift;            // underside of the lid
    q.top = q.zB + q.cover;
    q.peg = q.lift + q.high + q.dome;         // height of a peg above its bar
    q.cx = Array.from({length: q.ny}, (_, j) => (j - (q.ny - 1) / 2) * q.S);
    q.cy = Array.from({length: q.nx}, (_, i) => ((q.nx - 1) / 2 - i) * q.S);
    return q;
  }

  // ---- Solids with slopes ---------------------------------------------------

  const range = n => Array.from({length: n}, (_, i) => i);
  const plate = (x, y, r) => [G.rectangle(2 * x, 2 * y, r)];
  const grid = x => Math.round(x * 1e4) / 1e4;
  const key = (x, y) => Math.round(x * 1e4) * 1e7 + Math.round(y * 1e4);
  const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
  /** Drop corners that sit right behind another one. Rounding leaves a few, and a slope would fold over them. */
  const clean = region => region.map(loop => loop.filter(([x, y], i) => {
    const [a, b] = loop[(i || loop.length) - 1];
    return Math.hypot(x - a, y - b) > .05;
  }));

  /** (x,y) => the outward direction of an outline there: a mitre at a corner, a normal on an edge, null elsewhere. */
  function rim(region) {
    const corners = new Map(), edges = [];
    for (const loop of S.union(region)) loop.forEach((b, i) => {
      const a = loop[(i + loop.length - 1) % loop.length], c = loop[(i + 1) % loop.length];
      const [p, n] = [[a, b], [b, c]].map(([s, t]) => {
        const d = Math.hypot(t[0] - s[0], t[1] - s[1]);
        return [(t[1] - s[1]) / d, (s[0] - t[0]) / d];
      });
      const k = 1 + p[0] * n[0] + p[1] * n[1];
      corners.set(key(...b), [(p[0] + n[0]) / k, (p[1] + n[1]) / k]);
      edges.push([b, c, n]);
    });
    return (x, y) => corners.get(key(x, y)) || edges.find(([b, c, n]) =>
      Math.abs((x - b[0]) * n[0] + (y - b[1]) * n[1]) < 2e-4 &&
      (x - b[0]) * (x - c[0]) + (y - b[1]) * (y - c[1]) <= 0)?.[2] || null;
  }
  const inset = (p, n, d) => n && d > 0 ? [p[0] - d * n[0], p[1] - d * n[1]] : p;

  /** Stacked slabs, then bend(x,y,z) moves points sideways to turn steps into slopes. */
  function build(slabs, bend) {
    const {v, f} = S.layers(slabs), w = v.map(([x, y, z]) => [...bend(x, y, z).map(grid), z]);
    const area = (v, [a, b, c]) => (v[b][0] - v[a][0]) * (v[c][1] - v[a][1]) - (v[b][1] - v[a][1]) * (v[c][0] - v[a][0]);
    for (const t of f) if (v[t[0]][2] === v[t[1]][2] && v[t[0]][2] === v[t[2]][2] && !(area(v, t) * area(w, t) > 0))
      throw Error("A slope folds over near " + w[t[0]].map(x => x.toFixed(1)));
    return {v: w, f};
  }

  /** One outline that changes with height. shape(p, n, z) moves corner p, whose outward direction is n. Heights are symmetric. */
  function loft(region, levels, shape) {
    const loops = S.union(region), out = rim(loops), v = [], f = [], last = levels.length - 1;
    const rings = levels.map(z => loops.map(loop => loop.map(p => v.push([...shape(p, out(...p), z).map(grid), z]) - 1)));
    for (let k = 0; k < last; k++) loops.forEach((loop, l) => loop.forEach((_, i) => {
      const j = (i + 1) % loop.length, a = rings[k][l][i], b = rings[k][l][j], c = rings[k + 1][l][j], d = rings[k + 1][l][i];
      f.push([a, b, c], [a, c, d]);
    }));
    // Both faces share one triangulation of the changed outline.
    const top = new Map(rings[last].flat().map((i, n) => [key(v[i][0], v[i][1]), [i, rings[0].flat()[n]]]));
    const cap = S.layers([{z0: 0, z1: 1, region: rings[last].map(ring => ring.map(i => v[i].slice(0, 2)))}]);
    for (const t of cap.f) if (t.every(i => cap.v[i][2] === 1)) {
      const pair = t.map(i => top.get(key(cap.v[i][0], cap.v[i][1])));
      if (pair.some(p => !p)) throw Error("A sloped outline crosses itself");
      f.push(pair.map(p => p[0]), pair.map(p => p[1]).reverse());
    }
    return {v, f};
  }

  // ---- Lock between tray and lid --------------------------------------------

  /** Dovetail hooks on the tray. a: half width of the neck, f: how far it flares, up: height where the flare
   *  starts on the hook, lid: the same on the lid. The middle row may rise a little so the bump can pass. */
  function hooks(q) {
    const left = -q.Hx + q.slip + 4.5, right = q.Hx - 7, out = [];
    for (const y of [-q.Hy + q.edge / 2, 0, q.Hy - q.edge / 2]) for (const x of [left, 0, right]) if (x || y)
      out.push(y ? {x, y, half: 2.5, a: 1.8, f: 1.6, up: 1.6, lid: 1.6, tip: 1} : {x, y, half: 2.5, a: 1, f: 1, up: 1.8, lid: 1.2, tip: .8});
    return out;
  }
  const pocket = 4.6; // depth of the pockets in the rails
  const flare = (h, from, f) => clamp(h - from, 0, f);

  /** The notches a finger reaches into, one at each bar end. Each is an arc that starts exactly on the face of the frame. */
  function bites(q) {
    const back = q.bite - q.deep, half = Math.acos(back / q.bite), n = 2 * Math.round(half * q.bite / 1.5);
    const arc = range(n + 1).map(k => half * (2 * k / n - 1)).map(t => [q.bite * Math.sin(t), q.bite * Math.cos(t) - back]);
    const notch = [...arc, [arc[n][0], -1], [arc[0][0], -1]]; // along a face, and how deep
    return [...q.cx.flatMap(x => [-1, 1].map(s => notch.map(([a, d]) => [x + a, s * (q.Hy - d)]))),
      ...q.cy.flatMap(y => [-1, 1].map(s => notch.map(([a, d]) => [s * (q.Hx - d), y + a])))];
  }

  // ---- The parts ------------------------------------------------------------

  function tray(q) {
    const outer = S.difference(plate(q.Hx, q.Hy, 5), bites(q)), {zA, seam} = q;
    const walls = S.difference(outer, ...q.cx.map(x => S.rect(x - q.B / 2 - q.clear, -q.Hy - 1, x + q.B / 2 + q.clear, q.Hy + 1)));
    const foot = rim(outer), crest = rim(walls), pins = hooks(q);
    const slabs = [{z0: 0, z1: seam, region: outer}, {z0: seam, z1: q.floor, region: outer},
      {z0: 0, z1: zA - seam, region: walls}, {z0: zA - seam, z1: zA, region: walls}];
    for (const h of pins) {
      const top = h.up + h.f + h.tip, z = [0, h.up, h.up + h.f, top - .4, top];
      for (let k = 1; k < z.length; k++) slabs.push({z0: zA + z[k - 1], z1: zA + z[k], region: S.rect(h.x - h.half, h.y - h.a, h.x + h.half, h.y + h.a)});
    }
    if (q.snap) slabs.push({z0: zA, z1: zA + q.snap, region: S.rect(-.4 - q.snap * 1.5, -2.2, .4 + q.snap * 1.5, 2.2)});
    return build(slabs, (x, y, z) => {
      if (z === 0) return inset([x, y], foot(x, y), seam);
      const up = grid(z - zA);
      if (up < 0) return [x, y];
      if (up === 0) return inset([x, y], crest(x, y), seam);
      const h = pins.find(h => Math.abs(x - h.x) < h.half + .01 && Math.abs(y - h.y) < h.a + .01);
      if (!h) return [Math.sign(x) * (.4 + 1.5 * (q.snap - up)), y];
      const side = h.a + flare(up, h.up, h.f) - Math.max(0, up - (h.up + h.f + h.tip - .4));
      return [x, h.y + Math.sign(y - h.y) * side];
    });
  }

  function lid(q) {
    const outer = S.difference(plate(q.Hx, q.Hy, 5), bites(q)), {zA, zB, top, seam, grip} = q;
    const rails = S.difference(outer, ...q.cy.map(y => S.rect(-q.Hx - 1, y - q.B / 2 - q.clear, q.Hx + 1, y + q.B / 2 + q.clear)));
    const face = S.difference(outer, ...q.cy.map(y => S.transform(plate(q.Hx - q.strip, q.B / 2 - q.lip, 3), {dy: y})));
    const pins = hooks(q).map(h => ({...h, thin: h.a + grip, wide: h.a + h.f + grip + .1,
      x0: h.x - h.half - q.slip - grip, x1: h.x + h.half - q.slip + grip, x3: h.x + h.half + grip}));
    for (const h of pins) h.x2 = h.x1 + 1;
    const keyholes = pins.map(h => [[[h.x0, -h.wide], [h.x1, -h.wide], [h.x2, -h.thin], [h.x3, -h.thin],
      [h.x3, h.thin], [h.x2, h.thin], [h.x1, h.wide], [h.x0, h.wide]].map(([x, y]) => [x, y + h.y])]);
    const open = S.difference(rails, ...keyholes), slope = q.snap * 1.5 + .6, deep = q.snap + .2;
    const dimples = q.snap ? [0, -q.slip].map(x => S.rect(x - slope, -2.5, x + slope, 2.5)) : [];
    const slabs = [{z0: top - seam, z1: top, region: face}, {z0: zB, z1: top - seam, region: face}, {z0: zA + pocket, z1: zB, region: rails}];
    const steps = [...new Set([0, deep, seam, pocket, ...pins.flatMap(h => [h.lid, h.lid + h.f])].map(grid))].sort((a, b) => a - b);
    for (let k = 1; k < steps.length; k++)
      slabs.push({z0: zA + steps[k - 1], z1: zA + steps[k], region: steps[k] <= deep ? S.difference(open, ...dimples) : open});
    const crest = rim(face), foot = rim(rails);
    return build(slabs, (x, y, z) => {
      if (z === top) return inset([x, y], crest(x, y), seam);
      const up = grid(z - zA), h = pins.find(h => x > h.x2 - .01 && x < h.x3 + .01 && Math.abs(Math.abs(y - h.y) - h.thin) < .01);
      if (up === 0) return inset([x, y], foot(x, y), seam);
      if (h && up <= pocket) return [x, h.y + Math.sign(y - h.y) * (h.thin + flare(up, h.lid, h.f))];
      if (q.snap && up <= deep && Math.abs(y) < 2.51) for (const c of [0, -q.slip])
        if (Math.abs(Math.abs(x - c) - slope) < .01) return [c + Math.sign(x - c) * (slope - 1.5 * Math.min(up, q.snap)), y];
      return [x, y];
    });
  }

  /** A lower bar. Gaps around each peg let the dark tray show, so the peg stands out. */
  function lower(q) {
    const {low, bevel, pin, moat} = q, r = pin / 2, pegs = q.cy.map(y => S.disc(0, y, r, 48));
    const gaps = q.cy.map(y => {
      const bars = S.stroke([[[-moat, y - moat], [moat, y + moat]], [[-moat, y + moat], [moat, y - moat]]], 3);
      return clean(S.offset(S.offset(S.difference(S.disc(0, y, moat), S.disc(0, y, r + 1.3), bars), -.6), .6));
    });
    const body = S.difference(plate(q.B / 2, q.Hy, 2), ...gaps), edge = rim(body), round = low + q.lift + q.high;
    const slabs = [[0, bevel], [bevel, low - bevel], [low - bevel, low]].map(([z0, z1]) => ({z0, z1, region: body}));
    const z = [low, low + bevel, round, round + .4, round + .8, round + 1.2, low + q.peg].filter((z, i, a) => !i || z > a[i - 1]);
    for (let k = 1; k < z.length; k++) slabs.push({z0: z[k - 1], z1: z[k], region: S.union(...pegs)});
    return build(slabs, (x, y, z) => {
      const c = q.cy.find(c => Math.hypot(x, y - c) < r + .01);
      if (c === undefined) return inset([x, y], edge(x, y), bevel - Math.min(z, low - z));
      if (z < low) return [x, y];
      const t = Math.max(0, z - round) / q.dome, k = (z === low ? r + bevel : r * Math.sqrt(1 - .8 * t * t)) / r;
      return [x * k, c + (y - c) * k];
    });
  }

  /** One upper bar as printed. rules lists its mazes from left to right, count the holes near its front left corner. */
  function upper(q, rules, home, count) {
    const {high, bevel, ring, socket} = q;
    const open = rules.map((rule, j) => S.transform(clean(globalThis.CrossedWindow.outline(rule, q.m,
      {pitch: q.pitch, lane: q.lane, soft: q.soft, pocket: {cell: home, radius: socket}})), {dx: q.cx[j]}));
    const marks = range(count).map(k => S.disc((q.cx[0] - q.W / 2 - q.Hx + q.strip) / 2, -q.B / 2 + 4.6 + 5.2 * k, q.mark / 2, 24));
    const body = S.difference(plate(q.Hx, q.B / 2, 2), ...open, ...marks), wide = new Map();
    // The slope around a socket gets narrower next to a mouth or a thin wall.
    for (const c of q.cx) {
      const near = body.flat().filter(([x, y]) => Math.hypot(x - c, y) < socket + 3 * ring), round = ([x, y]) => Math.abs(Math.hypot(x - c, y) - socket) < .01;
      const others = near.filter(p => !round(p));
      for (const p of near) if (round(p)) wide.set(key(...p), Math.min(ring, ...others.map(o => Math.hypot(o[0] - p[0], o[1] - p[1]) / 2)));
    }
    return loft(body, [0, bevel, ring, high - ring, high - bevel, high], (p, n, z) =>
      inset(p, n, Math.max(bevel, wide.get(key(...p)) || 0) - Math.min(z, high - z)));
  }

  // ---- Assembly -------------------------------------------------------------

  /** Put a mesh built around the origin at its assembled pose. */
  function place(name, role, index, mesh, color, {x = 0, y = 0, z = 0, rotate = 0, invert = false} = {}) {
    const b = G.bounds(mesh.v), c = b.lo.map((v, k) => (v + b.hi[k]) / 2);
    if (invert) { c[1] *= -1; c[2] *= -1; }
    const s = Math.sin(rotate), k = Math.cos(rotate);
    return {...G.part(name, mesh, color, [c[0] * k - c[1] * s + x, c[0] * s + c[1] * k + y, c[2] + z], rotate, invert), role, index};
  }

  const poses = [{}, {invert: true}, {invert: true, rotate: Math.PI}, {rotate: Math.PI}];
  const colors = {tray: "#394e61", lower: "#eeaa3d", upper: "#3b6c91", lid: "#394e61"};

  function parts(kit, level = 0, settings = {}) {
    const q = frame(kit, settings), setup = kit.levels?.[level], out = [];
    const home = kit.home[0] * q.m + kit.home[q.nx], name = (word, n, k) => n > 1 ? word + " " + "ABCDEF"[k] : word;
    out.push(place("Tray", "tray", null, tray(q), colors.tray));
    const bar = lower(q);
    for (const j of range(q.ny)) out.push(place(name("Lower bar", q.ny, j), "lower", j, bar, colors.lower, {x: q.cx[j], z: q.floor + q.lift / 2}));
    for (const i of range(q.nx)) {
      const turn = poses[setup?.pose[i] ?? 0];
      out.push(place(name("Upper bar", q.nx, i), "upper", i, upper(q, kit.bars[i].rules, home, i + 1), colors.upper,
        {...turn, y: q.cy[i], z: q.zA + q.lift / 2 + (turn.invert ? q.high : 0)}));
    }
    const shut = lid(q), flip = {v: shut.v.map(([x, y, z]) => [x, -y, -z]), f: shut.f};
    out.push(place("Lid", "lid", null, flip, colors.lid, {invert: true}));
    return {parts: out, q};
  }

  const api = {parts, frame, defaults};
  globalThis.FlushParts = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
