// Unfinished: strength is not computed yet, and the shared checker in lab/engine has not seen these parts.
//
// The printable solids of Flush, in millimetres.
//
// A tray, two identical lower bars with two pegs each, two upper bars with two
// mazes each, and one lid. Lower bars slide front to back between the walls of
// the tray. Upper bars slide left to right between three deep rails under the
// lid. At home every bar end is level with the frame and every peg stands in
// the round socket in the middle of its maze. The frame is long enough that no
// maze ever slides under the lid.
//
// The lid drops on one stop too far to the right and slides left. Dovetail
// hooks on the tray then hold it down everywhere, and a bump clicks into a
// dimple. Leaf springs, two in the tray and two in the lid, click into notches
// along the bars at every stop. They are relaxed whenever a bar stands at one.
//
// World axes: x right, y away from the player, z up. Every slope is 45 degrees
// or steeper, so nothing needs supports.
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
    edge: 14, strip: 12.5, lip: 1.8, // frame in front of and behind the bars, lid across the bar ends, lid over the long sides of the upper bars
    clear: .35, lift: .4, // sliding gap on each side, and above. Every other gap follows clear
    floor: 2.4, low: 7, high: 5, cover: 3, // heights of tray floor, lower bar, upper bar and lid
    dome: 1.4, strut: 2.4, beam: 3.5, // rounded tip of a peg, width and height of the four struts that hold it
    bite: 12, deep: 8,  // radius and depth of the finger notches
    bevel: .4, seam: .6, // broken edges of the bars, and of the frame
    grip: .35, snap: .8, // gap around the hooks of the lid, height of the bump that clicks (0 for none)
    click: 1, leaf: 1.6, long: 26, slit: 1.2, // how far a stop spring bends (0 for none), its thickness, its length, room behind it
    mark: 3.2           // holes that tell how an upper bar lies
  };

  /** Every dimension that follows from a kit and the print settings. */
  function frame(kit, settings = {}) {
    const more = (settings.clear ?? defaults.clear) - defaults.clear, {lift, lane, pin, socket, grip} = defaults;
    const gaps = {lift: lift + more, lane: lane + more, pin: pin - more, socket: socket + more / 2, grip: grip + more};
    for (const k in gaps) gaps[k] = grid(gaps[k]);
    const q = {...defaults, ...gaps, ...settings, sx: 1, sy: 1, nx: kit.nx, ny: kit.ny, m: kit.m};
    const mid = (q.m - 1) / 2;
    if (kit.home.some(h => h !== mid)) throw Error("Flush needs every home stop in the middle");
    q.W = (q.m - 1) * q.pitch + q.lane;       // one maze
    q.B = q.W + 2 * q.rim;                    // width of every bar
    q.S = q.B + q.rib + 2 * q.clear;          // from one bar to the next
    q.Lx = (q.ny * q.S - q.rib) / 2; q.Ly = (q.nx * q.S - q.rib) / 2; // inner faces of the outer walls
    q.cx = range(q.ny).map(j => (j - (q.ny - 1) / 2) * q.S);
    q.cy = range(q.nx).map(i => ((q.nx - 1) / 2 - i) * q.S);
    q.open = q.cx[q.ny - 1] + q.W / 2 + mid * q.pitch + 1; // the openings of the lid end here
    q.Hx = q.open + q.strip; q.Hy = q.Ly + q.edge; // outer faces of the frame and ends of the bars
    q.zA = q.floor + q.lift + q.low;          // top of the tray walls
    q.zB = q.zA + q.high + q.lift;            // underside of the lid
    q.top = q.zB + q.cover;
    q.peg = q.lift + q.high + q.dome;         // height of a peg above its bar
    q.slip = q.pitch;                         // way of the lid. One stop, so the springs meet notches at both ends
    q.reach = q.clear + q.click;              // how far a stop spring stands out of its wall
    q.holes = [(q.cx[0] - q.W / 2 - q.open) / 2, 5.5 - q.B / 2, 6]; // first hole of an upper bar from its middle, and the step to the next
    // Boxes in which solids meet on purpose, because a spring bends there.
    const r = q.reach, w = r + .3, s = .4 + 1.5 * q.snap;
    q.springs = [...(q.click ? [-1, 1].flatMap(k => [
      {part: "Tray", lo: [k < 0 ? -q.Lx : q.Lx - r, -w, 0], hi: [k < 0 ? r - q.Lx : q.Lx, w, q.zA]},
      {part: "Lid", lo: [-w, k < 0 ? -q.Ly : q.Ly - r, q.zA], hi: [w, k < 0 ? r - q.Ly : q.Ly, q.top]}]) : []),
      ...(q.snap ? [{part: "Tray", lo: [-s, -2.2, q.zA], hi: [s, 2.2, q.zA + q.snap]}] : [])];
    return q;
  }

  // ---- Solids with slopes ---------------------------------------------------

  const range = n => Array.from({length: n}, (_, i) => i);
  const plate = (x, y, r) => [G.rectangle(2 * x, 2 * y, r)];
  const map = (region, f) => region.map(loop => loop.map(f));
  const grid = x => Math.round(x * 1e4) / 1e4;
  const key = (x, y) => Math.round(x * 1e4) * 1e7 + Math.round(y * 1e4);
  const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
  const near = (a, b) => Math.abs(a - b) < .01;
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

  /** Stack slabs {z0, z1, region}. Then bend(x, y, z) moves points sideways, which turns steps into slopes. */
  function build(slabs, bend) {
    const {v, f} = S.layers(slabs), w = v.map(([x, y, z]) => [...bend(x, y, z).map(grid), z]);
    const area = (v, [a, b, c]) => (v[b][0] - v[a][0]) * (v[c][1] - v[a][1]) - (v[b][1] - v[a][1]) * (v[c][0] - v[a][0]);
    const flat = f.filter(([a, b, c]) => v[a][2] === v[b][2] && v[a][2] === v[c][2]), side = new Map(flat.map(t => [t, Math.sign(area(v, t))]));
    const right = t => side.get(t) * area(w, t) > 1e-7, edges = new Map(), edge = (t, k) => t[k] + " " + t[(k + 1) % 3];
    for (const t of flat) for (const k of [0, 1, 2]) edges.set(edge(t, k), t);
    // A long thin triangle can turn over. Then it and its neighbour share the other diagonal instead.
    for (let pass = 0; pass < 9; pass++) for (const t of flat) if (!right(t)) for (const k of [0, 1, 2]) {
      const p = t[k], q = t[(k + 1) % 3], r = t[(k + 2) % 3], n = edges.get(q + " " + p), s = n?.find(i => i !== p && i !== q);
      if (!n || side.get(n) !== side.get(t) || [[p, s, r], [s, q, r]].some(u => side.get(t) * area(w, u) <= 1e-7)) continue;
      t.splice(0, 3, p, s, r); n.splice(0, 3, s, q, r);
      for (const u of [t, n]) for (const i of [0, 1, 2]) edges.set(edge(u, i), u);
      break;
    }
    const bad = flat.find(t => !right(t));
    if (bad) throw Error("A slope folds over near " + w[bad[0]].map(x => x.toFixed(1)));
    return {v: w, f};
  }
  /** Slabs of one region between the given heights. */
  const stack = (zs, region) => zs.slice(1).map((z1, k) => ({z0: zs[k], z1, region})).filter(s => s.z1 > s.z0);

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

  // ---- Lock and springs -----------------------------------------------------

  /** Dovetail hooks on the tray, sliding in pockets of the lid. a: half width of the neck, f: how far it flares,
   *  up and lid: where the flare starts on the hook and in the pocket. The difference lets the lid rise a little,
   *  by half a millimetre in front and behind, and more in the middle so the bump can pass. */
  function hooks(q) {
    const left = -q.Hx + 3.5 + q.grip + q.slip + 2.5, right = q.Hx - 6.5, out = [];
    for (const y of [-q.Hy + 5.5, 0, q.Hy - 5.5]) for (const x of [left, 0, right]) if (x || y)
      out.push({x, y, half: 2.5, ...y ? {a: 1.8, f: 1.6, up: 1.8, lid: 1.6, tip: 1} : {a: 1, f: 1, up: 2.2, lid: 1.2, tip: .8}});
    return out;
  }
  const pocket = 5, free = .6; // depth of the pockets, and room above or below a stop spring
  const flare = (h, from, f) => clamp(h - from, 0, f);

  /** A stop spring, drawn in (along the wall, into the wall). Its bump stands at 0 and its root at -long. */
  function leaf(q) {
    const {reach, slit, long, leaf: t} = q, end = reach + .8, back = t + slit / 2;
    return {
      gap: S.stroke([[[-long, back], [end + slit / 2, back], [end + slit / 2, -.5]]], slit, 16),
      zone: S.union(S.rect(-long, 0, end + slit, t + slit), S.stroke([[[-long, back], [0, back]]], slit, 16)),
      bump: [[[-reach - .3, .2], [-reach - .3, 0], [-.3, -reach], [.3, -reach], [reach + .3, 0], [reach + .3, .2]]],
      room: S.rect(-reach - .9, -reach - .6, end + slit, 0)
    };
  }
  /** Notches along a straight edge, in (along the edge, into the bar). */
  const notches = (q, reach) => q.click ? range(2 * reach + 1).map(k => (k - reach) * q.pitch).map(a =>
    [[a - q.click - .4, -1], [a - q.click - .4, 0], [a - .35, q.click + .1], [a + .35, q.click + .1], [a + q.click + .4, 0], [a + q.click + .4, -1]]) : [];
  /** How far a bump stands out at distance d from the end where it starts. */
  const rise = (q, d) => clamp(d + .15, .15, q.reach);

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
    const outer = S.difference(plate(q.Hx, q.Hy, 5), bites(q)), {zA, seam, Lx} = q;
    const walls = S.difference(outer, ...q.cx.map(x => S.rect(x - q.B / 2 - q.clear, -q.Hy - 1, x + q.B / 2 + q.clear, q.Hy + 1)));
    const foot = rim(outer), crest = rim(walls), pins = hooks(q), high = zA - free, l = leaf(q);
    // One stop spring in each side wall. It goes down through the floor, so it is free all around.
    const sides = q.click ? [-1, 1].map(s => ([a, d]) => [s * (Lx + d), a]) : [];
    const at = part => sides.map(f => map(part, f)), slits = at(l.gap), bumps = at(l.bump);
    const cut = (region, ...more) => S.union(S.difference(region, ...slits, ...more), ...bumps);
    const slabs = [...stack([0, seam, q.floor], cut(outer, ...at(l.room))),
      ...stack([0, seam, high - q.reach + .15, high], cut(walls)), ...stack([high, zA], S.difference(walls, ...at(l.zone)))];
    for (const h of pins) {
      const top = h.up + h.f + h.tip;
      slabs.push(...stack([0, h.up, h.up + h.f, top - .4, top].map(z => zA + z), S.rect(h.x - h.half, h.y - h.a, h.x + h.half, h.y + h.a)));
    }
    const s = .4 + 1.5 * q.snap;
    if (q.snap) slabs.push({z0: zA, z1: zA + q.snap, region: S.rect(-s, -2.2, s, 2.2)});
    return build(slabs, (x, y, z) => {
      if (z === 0) return inset([x, y], foot(x, y), seam);
      const up = grid(z - zA);
      if (up < 0) return q.click && near(Math.abs(y), .3) && near(Math.abs(x), Lx - q.reach) ? [Math.sign(x) * (Lx - rise(q, high - z)), y] : [x, y];
      if (up === 0) return inset([x, y], crest(x, y), seam);
      const h = pins.find(h => Math.abs(x - h.x) < h.half + .01 && Math.abs(y - h.y) < h.a + .01);
      if (!h) return [Math.sign(x) * (.4 + 1.5 * (q.snap - up)), y];
      const side = h.a + flare(up, h.up, h.f) - Math.max(0, up - (h.up + h.f + h.tip - .4));
      return [x, h.y + Math.sign(y - h.y) * side];
    });
  }

  function lid(q) {
    const outer = S.difference(plate(q.Hx, q.Hy, 5), bites(q)), {zA, zB, top, seam, grip, Ly, slip} = q, l = leaf(q);
    const rails = S.difference(outer, ...q.cy.map(y => S.rect(-q.Hx - 1, y - q.B / 2 - q.clear, q.Hx + 1, y + q.B / 2 + q.clear)));
    const face = S.difference(outer, ...q.cy.map(y => S.transform(plate(q.open, q.B / 2 - q.lip, 3), {dy: y})));
    const pins = hooks(q).map(h => ({...h, thin: h.a + grip, wide: h.a + h.f + grip + .1,
      x0: h.x - h.half - slip - grip, x1: h.x + h.half - slip + grip, x2: h.x + h.half - slip + grip + 1, x3: h.x + h.half + grip}));
    const keyholes = pins.map(h => [[[h.x0, -h.wide], [h.x1, -h.wide], [h.x2, -h.thin], [h.x3, -h.thin],
      [h.x3, h.thin], [h.x2, h.thin], [h.x1, h.wide], [h.x0, h.wide]].map(([x, y]) => [x, y + h.y])]);
    // Two dimples for the bump, one for each end of the way.
    const slope = 1.5 * q.snap + .6, deep = q.snap + .2, dimples = q.snap ? [0, -slip].map(x => S.rect(x - slope, -2.5, x + slope, 2.5)) : [];
    // Stop springs for the first and the last upper bar, in the front and back rail.
    const ends = q.click ? [-1, 1].map(s => ([a, d]) => [a, s * (Ly + d)]) : [];
    const at = part => ends.map(f => map(part, f)), slits = at(l.gap), bumps = at(l.bump);
    const cut = (region, ...more) => S.union(S.difference(region, ...slits, ...more), ...bumps);
    const lips = at(S.rect(-q.long, -q.clear - q.lip - 1, q.reach + .8 + q.slit, 0));
    const slabs = [...stack([zB, top - seam, top], cut(face, ...lips)), {z0: zA + pocket, z1: zB, region: cut(rails)}];
    const steps = [...new Set([0, free, free + q.reach - .15, pocket, ...(q.snap ? [q.snap, deep] : []), ...pins.flatMap(h => [h.lid, h.lid + h.f])].map(grid))].sort((a, b) => a - b);
    for (let k = 1; k < steps.length; k++) {
      const gone = [...keyholes, ...(steps[k] <= deep ? dimples : [])];
      slabs.push({z0: zA + steps[k - 1], z1: zA + steps[k], region: steps[k] <= free ? S.difference(rails, ...gone, ...at(l.zone)) : cut(rails, ...gone)});
    }
    const crest = rim(face), foot = rim(rails);
    return build(slabs, (x, y, z) => {
      const up = grid(z - zA);
      if (q.click && near(Math.abs(x), .3) && near(Math.abs(y), Ly - q.reach)) return [x, Math.sign(y) * (Ly - rise(q, up - free))];
      if (z === top) return inset([x, y], crest(x, y), seam);
      if (up === 0) return inset([x, y], foot(x, y), seam);
      const h = pins.find(h => x > h.x2 - .01 && x < h.x3 + .01 && near(Math.abs(y - h.y), h.thin));
      if (h && up <= pocket) return [x, h.y + Math.sign(y - h.y) * (h.thin + flare(up, h.lid, h.f))];
      if (q.snap && up <= deep && Math.abs(y) < 2.51) for (const c of [0, -slip])
        if (near(Math.abs(x - c), slope)) return [c + Math.sign(x - c) * (slope - 1.5 * Math.min(up, q.snap)), y];
      return [x, y];
    });
  }

  /** A lower bar. It is open under the mazes, so a maze shows the dark tray and the pegs stand out.
   *  Each peg stands on a round foot that four low struts hold. */
  function lower(q) {
    const {low, bevel, pin, strut, beam} = q, r = pin / 2, foot = r + 3 * bevel, a = q.W / 2, b = (q.S - q.rib) / 2;
    const pegs = q.cy.map(y => S.disc(0, y, r, 48)), feet = q.cy.map(y => S.disc(0, y, foot, 48));
    const teeth = [-1, 1].map(s => map(notches(q, (q.m - 1) / 2), ([a, d]) => [s * (q.B / 2 - d), a]));
    const open = q.cy.map(y => G.rectangle(2 * a + .6, 2 * b + .6, 1.5).map(([x, v]) => [x, v + y])).map(loop => [loop]);
    const webs = q.cy.map(y => {
      const x = S.stroke([[[-b, y - b], [b, y + b]], [[-b, y + b], [b, y - b]]], strut);
      return clean(S.offset(S.offset(S.difference(S.rect(-a, y - b, a, y + b), S.disc(0, y, foot + bevel), x), -.8), .8));
    });
    const plain = S.difference(plate(q.B / 2, q.Hy, 2), ...teeth), deep = S.difference(plain, ...webs), high = S.union(S.difference(plain, ...open), ...feet);
    const base = rim(plain), edge = rim(high), round = low + q.lift + q.high;
    const slabs = [...stack([0, bevel, beam], deep), ...stack([beam, low - bevel, low], high),
      ...stack([low, low + bevel, round, round + .4, round + .8, round + 1.2, low + q.peg].filter((z, i, a) => !i || z > a[i - 1]), S.union(...pegs))];
    return build(slabs, (x, y, z) => {
      const c = q.cy.find(c => Math.hypot(x, y - c) < r + .01);
      if (c === undefined) return z < beam ? inset([x, y], base(x, y), bevel - z) : z > beam ? inset([x, y], edge(x, y), bevel - (low - z)) : [x, y];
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
    const marks = range(count).map(k => S.disc(q.holes[0], q.holes[1] + q.holes[2] * k, q.mark / 2, 24));
    // One notch more than there are stops, because the lid goes on one stop to the right.
    const teeth = [-1, 1].map(s => map(notches(q, (q.m + 1) / 2), ([a, d]) => [a, s * (q.B / 2 - d)]));
    const body = S.difference(plate(q.Hx, q.B / 2, 2), ...open, ...marks, ...teeth), wide = new Map();
    // The slope around a socket gets narrower next to a mouth or a thin wall.
    for (const c of q.cx) {
      const close = body.flat().filter(([x, y]) => Math.hypot(x - c, y) < socket + 3 * ring), round = ([x, y]) => near(Math.hypot(x - c, y), socket);
      const others = close.filter(p => !round(p));
      for (const p of close) if (round(p)) wide.set(key(...p), Math.min(ring, ...others.map(o => Math.hypot(o[0] - p[0], o[1] - p[1]) / 2)));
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

  // Meshes are kept, because all levels of a kit share them.
  const made = new Map();
  function once(make, q, ...rest) {
    const id = JSON.stringify([make.name, q, rest]);
    if (!made.has(id)) {
      if (made.size > 20) made.clear();
      made.set(id, make(q, ...rest));
    }
    return made.get(id);
  }

  const poses = [{}, {invert: true}, {invert: true, rotate: Math.PI}, {rotate: Math.PI}];
  const colors = {tray: "#394e61", lower: "#eeaa3d", upper: "#3b6c91", lid: "#394e61"};

  /** Solids of one level with every bar at home, and q, all dimensions used. */
  function parts(kit, level = 0, settings = {}) {
    const q = frame(kit, settings), setup = kit.levels?.[level], out = [];
    const home = kit.home[0] * q.m + kit.home[q.nx], name = (word, n, k) => n > 1 ? word + " " + "ABCDEF"[k] : word;
    out.push(place("Tray", "tray", null, once(tray, q), colors.tray));
    for (const j of range(q.ny)) out.push(place(name("Lower bar", q.ny, j), "lower", j, once(lower, q), colors.lower, {x: q.cx[j], z: q.floor + q.lift / 2}));
    for (const i of range(q.nx)) {
      const turn = poses[setup?.pose[i] ?? 0];
      out.push(place(name("Upper bar", q.nx, i), "upper", i, once(upper, q, kit.bars[i].rules, home, i + 1), colors.upper,
        {...turn, y: q.cy[i], z: q.zA + q.lift / 2 + (turn.invert ? q.high : 0)}));
    }
    // The lid prints with its outer face down.
    const shut = once(lid, q), flip = {v: shut.v.map(([x, y, z]) => [x, -y, -z]), f: shut.f};
    out.push(place("Lid", "lid", null, flip, colors.lid, {invert: true}));
    return {parts: out, q};
  }

  const api = {parts, frame, defaults};
  globalThis.FlushParts = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
