// Printable solids of Drawers: a chest of three drawers locked by two side bars.
//
//   parts(kit, level, settings) -> {parts, q}      placed(set) -> the same solids where they stand
//
// x runs to the right, y away from the player, z up. Each drawer pulls towards the player and has
// two pegs on its deck, one under each bar. Each bar slides out at the side and has one maze per
// drawer, so a peg lets its drawer and its bar move only along open lanes. The gem stands in the
// front of its drawer, behind bars and under the lid, and lifts out only when that drawer is fully
// open. With both bars shut the lid slides 5 mm towards the player and lifts off. Then a bar can go
// back in from the left or the right with either face up, which gives the next level. A bar that is
// out by one stop holds the lid in place, so this is no way to win.
//
// `parts` stand with everything shut, which is the start of every level. A web page has to load
// docs/solid.js before this file, because classics/lib/solid.js has no sloped slabs.
// STILL MISSING: the friction test, pictures and shared check of this two-bar form. Its old tests do not fit it yet.
(() => {
  "use strict";
  if (typeof require === "function") {
    if (!globalThis.PuzzleSolid?.stack) require("../../docs/solid.js");
    if (!globalThis.CrossedWindow) require("./window.js");
  }
  const G = globalThis.PuzzleGeometry, S = globalThis.PuzzleSolid;

  /** Print settings. The third argument of parts() overrides any of them. */
  const defaults = {
    pitch: 9, lane: 7, pin: 5.4, soft: 1.8, // one stop, width of a maze lane, thickness of a peg, radius of the maze corners
    rim: 4, rib: 3,               // bar beside its mazes, guide between two bars
    clear: .5, lift: .8,          // sliding gap on each side, and above
    floor: 2.4, skid: .6, low: 32.2, high: 5, cover: 3.5, // heights of base, runners, drawer, bar and lid
    wall: 3, face: 2.8, slim: 1.6, // thickness of cabinet wall, drawer front and drawer wall
    gemWide: 42, gemDeep: 21.6, gemTall: 35, // the gem at its widest, and its height. Smaller ones fit a throat
    knob: 7, ring: 19, hole: 11.5, neck: 24, // radius of a knob, of a bar's ring and of its hole, width of the neck before it
    shift: 5, rail: 2.4,          // the lid slides this far before it lifts, and its catches hold by this much
    click: .8, bevel: .35         // bumps that keep the lid shut (0 for none), broken edges on the print bed
  };
  const colors = {body: "#553a2a", top: "#553a2a", drawer: "#fff3dc", gem: "#ff1746", bar: ["#1e6fe0", "#ffc400"]};

  /** Every dimension that follows from a kit and the print settings. Plain numbers and lists only. */
  function frame(kit, settings = {}) {
    const q = {...defaults, ...settings, sx: 1, sy: -1, nx: kit.nx, ny: kit.ny, m: kit.m}, c = q.clear;
    if (kit.home.some(h => h)) throw Error("Drawers need every home stop at 0, where they are shut");
    q.mid = (q.m - 1) / 2; q.run = (q.m - 1) * q.pitch; q.W = q.run + q.lane; // travel, and the width of one maze
    q.S = q.W + 2 * q.rim + q.rib + 1; q.B = q.S - q.rib - 2 * c;            // from one bar to the next, and the width of a bar
    q.cx = Array.from({length: q.ny}, (_, j) => (j - (q.ny - 1) / 2) * q.S);  // peg line of every drawer
    q.cy = Array.from({length: q.nx}, (_, i) => ((q.nx - 1) / 2 - i) * q.S);  // middle line of every bar
    q.peg = q.mid * q.pitch;                                                 // a shut drawer has its pegs this far behind that line
    // Heights: drawer bottom, deck, underside of the bars, underside of the lid, top, peg tip, upper edge of the fronts.
    q.zD = q.floor + q.skid; q.deck = q.zD + q.low; q.zA = q.deck + q.lift; q.zB = q.zA + q.high + q.lift; q.top = q.zB + q.cover;
    q.zPeg = q.zA + q.high - .2; q.head = q.zB - .5;
    // Left to right. The cabinet is as wide on the right as on the left, and the drawer fronts share it evenly.
    q.left = q.cx[0] - q.peg - q.W / 2 - q.rim;                              // left end of a shut bar
    q.inner = c - q.left; q.X = q.inner + q.wall;                            // wall, inside and outside
    q.shoulder = -q.left - q.run;                                            // a bar is narrower from here on, which stops it when fully out
    q.third = 2 * q.inner / q.ny; q.post = 2;                                // share of one front, and half a divider
    const edge = j => j * q.third - q.inner;
    q.front = q.cx.map((_, j) => [edge(j) + c, edge(j + 1) - c]);
    q.body = q.cx.map((_, j) => [edge(j) + (j ? q.post : 0) + c, edge(j + 1) - (j < q.ny - 1 ? q.post : 0) - c]);
    q.D = q.body[1][1] - q.body[1][0];
    q.ringX = q.X + 1 + q.ring; q.reach = q.ringX + q.ring;                  // middle and outer edge of the ring of a shut bar
    // Front to back.
    q.end = q.cy[0] + q.B / 2; q.back = q.end + c; q.y1 = q.back + 3.5;      // back of a bar, inside and outside of the back wall
    q.boxBack = -q.end - 5; q.boxFront = q.boxBack - q.gemDeep - 1.6;        // the box that holds the gem
    q.y0 = q.boxFront - q.face; q.gemY = (q.boxBack + q.boxFront) / 2;
    // Posts stand between the slots of the bars. Each has a catch for the lid on its outer side.
    const gaps = q.cy.map(y => [y - q.W / 2 - c, y + q.W / 2 + c]).reverse();
    q.posts = [[q.y0, gaps[0][0]], ...gaps.slice(1).map(([a], i) => [gaps[i][1], a]), [gaps[q.nx - 1][1], q.y1]];
    q.rails = q.posts.map(([a, b], k) => k === 0 ? [b - 5, b - 1] : k === q.nx ? [a + 1, a + 5] : [(a + b) / 2 - 2, (a + b) / 2 + 2]);
    return q;
  }

  /** Drop points that change an outline by less than tol. */
  function tidy(region, tol = .006) {
    const cut = (p, a, b, keep) => { // the usual split at the farthest point
      const [x, y] = p[a], dx = p[b % p.length][0] - x, dy = p[b % p.length][1] - y, l = Math.hypot(dx, dy);
      let far = tol, at = 0;
      for (let k = a + 1; k < b; k++) {
        const u = p[k][0] - x, w = p[k][1] - y, d = l < tol ? Math.hypot(u, w) : Math.abs(u * dy - w * dx) / l;
        if (d > far) { far = d; at = k; }
      }
      if (at) { keep[at] = 1; cut(p, a, at, keep); cut(p, at, b, keep); }
    };
    return region.map(p => {
      const keep = new Uint8Array(p.length);
      let far = 0;
      p.forEach((a, k) => { if (Math.hypot(a[0] - p[0][0], a[1] - p[0][1]) > Math.hypot(p[far][0] - p[0][0], p[far][1] - p[0][1])) far = k; });
      keep[0] = keep[far] = 1; cut(p, 0, far, keep); cut(p, far, p.length, keep);
      return p.filter((_, k) => keep[k]);
    });
  }
  /** Shrink a tidy region by a small d, point by point. Material lies to the left of every edge. */
  const inset = (region, d) => region.map(p => p.map(([x, y], k) => {
    const [a, b] = p[(k || p.length) - 1], [c, e] = p[(k + 1) % p.length], s = Math.hypot(x - a, y - b), t = Math.hypot(c - x, e - y);
    const nx = (b - y) / s, ny = (x - a) / s, mx = (y - e) / t, my = (c - x) / t, f = d / Math.max(.3, 1 + nx * mx + ny * my);
    return [x + (nx + mx) * f, y + (ny + my) * f];
  }));
  /** Upright plate whose edge steps in at some heights, [height, inset]. The first and last outline are equal, so
   *  one triangulation closes both ends and the sides need no other. */
  function plate(region, steps) {
    const {v, f} = S.layers([{region: inset(region, steps[0][1]), z0: steps[0][0], z1: steps[steps.length - 1][0]}]);
    const key = p => p.map(x => Math.round(x * 1e4)).join(), ids = new Map(v.map((p, i) => [key(p), i]));
    const rings = steps.map(([z, d]) => (d ? inset(region, d) : region).map(loop => loop.map(([x, y]) => ids.get(key([x, y, z])) ?? v.push([x, y, z]) - 1)));
    const out = f.filter(([a, b, c]) => v[a][2] === v[b][2] && v[a][2] === v[c][2]);
    rings.slice(1).forEach((ring, k) => ring.forEach((up, l) => up.forEach((_, a) => {
      const down = rings[k][l], b = (a + 1) % up.length;
      out.push([down[a], down[b], up[b]], [down[a], up[b], up[a]]);
    })));
    return {v, f: out};
  }
  /** Round the outward corners by r and fill the inward ones by s, less where an edge is too short. Curves stay as they are. */
  const round = (region, r, s) => region.map(p => p.flatMap(([x, y], k) => {
    const [a, b] = p[(k || p.length) - 1], [c, e] = p[(k + 1) % p.length], l = Math.hypot(x - a, y - b), n = Math.hypot(c - x, e - y);
    const ux = (x - a) / l, uy = (y - b) / l, vx = (c - x) / n, vy = (e - y) / n, turn = Math.atan2(ux * vy - uy * vx, ux * vx + uy * vy);
    const size = turn > 0 ? r : s, half = Math.tan(Math.abs(turn) / 2), t = Math.min(size * half, .48 * l, .48 * n);
    if (Math.abs(turn) < .4 || !size) return [[x, y]];
    const w = Math.sign(turn) * t / half, steps = Math.ceil(Math.abs(turn) / .3), ox = x - ux * t - uy * w, oy = y - uy * t + ux * w;
    return Array.from({length: steps + 1}, (_, i) => { const g = turn * i / steps, co = Math.cos(g) * w, si = Math.sin(g) * w; return [ox + uy * co + ux * si, oy - ux * co + uy * si]; });
  }));


  /** Radius of the regular n-gon around a point that passes through (x,y), the same all along its edges. */
  const ngon = (cx, cy, n = 40) => (x, y) => {
    const a = Math.PI / n, t = (2 * Math.floor(Math.atan2(y - cy, x - cx) / (2 * a)) + 1) * a;
    return ((x - cx) * Math.cos(t) + (y - cy) * Math.sin(t)) / Math.cos(a);
  };
  /** Straight lines through the points [x, value], level before the first and after the last. */
  const curve = (...p) => x => {
    const k = p.findIndex(([a]) => x <= a);
    if (k < 1) return p[k ? p.length - 1 : 0][1];
    const [[a, u], [b, w]] = [p[k - 1], p[k]];
    return u + (w - u) * (x - a) / (b - a);
  };
  const rect = S.rect, closed = region => region.map(l => [...l, l[0]]);
  const two = (x0, y0, x1, y1) => [...rect(x0, y0, x1, y1), ...rect(-x1, y0, -x0, y1)]; // the same on the left and the right
  /** Collects the slabs of one solid and the lines along which their heights bend. */
  const build = () => {
    const slabs = [], creases = [];
    return {
      add: (region, z0, z1, more) => { slabs.push({region, z0, z1, ...more}); },
      bend: (...lines) => { creases.push(...lines); },
      mesh: () => S.stack(slabs, {creases})
    };
  };

  /** The cabinet: base with runners, walls, two dividers, slots for the bars and catches for the lid. */
  function cabinet(q) {
    const {floor: f, zA, zB, y0, y1, back, inner: I, X, post: p} = q, {add, bend, mesh} = build(), d = q.third / 2;
    add(round(rect(-X - 3, y0 - 2, X + 3, y1 + .5), 3, 0), 0, f, {c0: .4});
    add(two(d - p - 2.8, y0 + 1, d + p + 2.8, back + 1), f - .5, q.zD, {c1: .4});
    add(two(I - 2.8, y0 + 1, I + 1, back + 1), f - .5, q.zD, {c1: .4});
    // Bars rest on narrow ridges: the tops of the dividers and of the side walls slope away on both sides.
    for (const [m, half, w, from, to] of [[I + q.wall / 2, .8, q.wall / 2, y0, y1], [d, 1.2, p, y0 + 3.6, back + 1]]) {
      for (const x of [m - half, m + half]) bend([[x, from], [x, to]], [[-x, from], [-x, to]]);
      add(two(m - w, from, m + w, to), f - .5, x => zA - Math.max(0, Math.abs(Math.abs(x) - m) - half));
    }
    for (const [a, b] of q.posts) add(two(I, a, X, b), zA - 2, zB);
    add(rect(-X, back, X, y1), f - .5, zB);
    add(two(d - p, y0 + 3.6, d + p, -q.end - q.clear), zA - 2, zB);
    for (let i = 1; i < q.nx; i++) { const y = (q.cy[i - 1] + q.cy[i]) / 2; add(two(d - p, y - q.rib / 2, d + p, y + q.rib / 2), zA - 2, zB); }
    const under = curve([X, zB - .8 - q.rail], [X + q.rail, zB - .8]); // 45 degrees, so the catches print without support
    for (const [a, b] of q.rails) {
      add(two(X - 1, a, X + q.rail, b), x => under(Math.abs(x)), zB);
      bend([[X, a], [X, b]], [[-X, a], [-X, b]]);
    }
    if (q.click) add(two(38, y1 - 3, 52, y1 - .6), zB - .5, zB + q.click, {c1: q.click});
    return mesh();
  }

  /** One drawer: a front with a knob, a box behind it and a deck with the pegs on walls. */
  function drawer(q, j, gem) {
    const {zD, deck, y0, end, boxFront: bf, boxBack: bb, slim: s} = q, {add, bend, mesh} = build(), x = q.cx[j];
    const [a, b] = q.body[j], [fa, fb] = q.front[j], kx = (fa + fb) / 2, bw = bb + 2.2, set = .6, t = s + set;
    // Upright walls under the deck: both sides, one under the pegs and one more wherever the gap is wide.
    const walls = [[a + set, a + t], [x - 1.5, x + 1.5], [b - t, b - set]];
    for (let k = 2; k; k--) { const u = walls[k - 1][1], w = walls[k][0]; if (w - u > 23) walls.splice(k, 0, [(u + w - s) / 2, (u + w + s) / 2]); }
    const strip = [[[a, bb], [a + t, bb], [a + t, end], [a + 1, end], [a, end - 3]], [[b - t, bb], [b, bb], [b, end - 3], [b - 1, end], [b - t, end]]];
    add(S.union(rect(fa, y0, fb, bf + .1), rect(a, bf, b, bw), strip, walls.slice(1, -1).flatMap(([u, w]) => rect(u, bb, w, end))), zD, zD + 1, {c0: .4});
    // Only this low strip rubs on the dividers. The walls above it stand back a little.
    add(strip, zD + .5, u => zD + 4.5 - Math.max(0, set - Math.min(u - a, b - u)));
    bend([[a + set, bb], [a + set, end]], [[b - set, bb], [b - set, end]]);
    for (const [u, w] of walls) add(rect(u, bb, w, end), zD + .5, deck - 1);
    add(rect(a, bf, b, bw), zD + .5, zD + 2);
    const side = curve([bf + 1.6, deck], [bf + 3.6, zD + 14], [bb - 3.6, zD + 14], [bb - 1.6, deck]); // low in the middle, so fingers reach the gem
    for (const [u, w] of [walls[0], walls[walls.length - 1]]) {
      add(rect(u, bf - .5, w, bw), zD + .5, (_, y) => side(y));
      for (const y of [bf + 1.6, bf + 3.6, bb - 3.6, bb - 1.6]) bend([[u, y], [w, y]]);
    }
    add(rect(a + set, bb, b - set, bw), zD + .5, deck);
    // The deck widens over every wall at 45 degrees and bridges what is left.
    const far = u => Math.min(...walls.map(([v, w]) => Math.max(0, v - u, u - w)));
    add(rect(a + set, bb, b - set, end), u => deck - 2.4 - Math.max(0, 4 - far(u)), deck);
    for (const [u, w] of walls) for (const v of [u - 4, w + 4]) if (v > a && v < b) bend([[v, bb], [v, end]]);
    const r = q.pin / 2, tip = q.zPeg, n = 40;
    for (const cy of q.cy) {
      const y = cy + q.peg, at = ngon(x, y, n), top = curve([r - 1.5, tip], [r - .75, tip - .4], [r - .3, tip - .8], [r, tip - 1.4]), root = curve([r, deck + .6], [r + .6, deck]);
      add(S.disc(x, y, r, n), deck - .5, (u, w) => top(at(u, w)));
      add(S.disc(x, y, r + .6, n), deck - .5, (u, w) => root(at(u, w)));
      bend(...[1.5, .75, .3].flatMap(k => closed(S.disc(x, y, r - k, n))));
    }
    front(q, add, bend, fa, fb, gem);
    // A round knob in the middle of the front, low down, where a pull does not tip the drawer.
    const R = q.knob, zc = zD + R * Math.SQRT1_2, ky = y0 - 5 - R, rho = ngon(kx, ky, n);
    const ball = [0, 15, 30, 45, 60, 75, 90].map(g => [R * Math.sin(g * Math.PI / 180), R * Math.cos(g * Math.PI / 180)]);
    const up = curve(...ball.map(([u, h]) => [u, zc + h])), down = curve(...ball.map(([u, h], k) => [u, k < 4 ? zD : zc - h]));
    const stem = zc + R / 2, near = z => Math.abs(z - stem) < .01 ? stem : z; // both meet on one ring, also after rounding
    add(S.disc(kx, ky, R, n), (u, w) => down(rho(u, w)), (u, w) => near(up(rho(u, w))));
    add(rect(kx - 3.2, ky, kx + 3.2, y0 + 1), zD, stem);
    bend(...ball.slice(1, -1).flatMap(([u]) => closed(S.disc(kx, ky, u, n))));
    return mesh();
  }
  /** A drawer front: a raised frame around a panel, or three openings with two bars in front of the gem. */
  function front(q, add, bend, fa, fb, gem) {
    const {zD, y0, boxFront: bf, head} = q, lo = zD + 9, hi = head - 4, whole = rect(fa, y0, fb, bf), slope = 3, mid = (fa + fb) / 2;
    const holes = gem ? cage(q).map(([u, w]) => [mid + u, mid + w]) : [[fa + 5, fb - 5]], deep = gem ? bf : y0 + 1;
    add(whole, zD + .5, lo);
    add(S.difference(whole, holes.flatMap(([u, w]) => rect(u, y0, w, deep))), zD + .5, head, {c1: .6, rim: whole});
    for (const [u, w] of holes) {
      add(rect(u, y0, w, deep), v => hi - (gem ? Math.max(0, slope - Math.min(v - u, w - v)) : 0), head, {c1: .6, rim: whole});
      if (gem) for (const v of [u + slope, w - slope]) bend([[v, y0], [v, deep]]);
    }
  }
  /** Left and right edges of the three openings in front of and above the gem, from its middle. */
  const cage = q => { const w = (q.gemWide + 1.9 - 2 * 2.6) / 3, s = w + 2.6; return [-s, 0, s].map(x => [x - w / 2, x + w / 2]); };

  /** A side bar with its three mazes and a ring. One corner of the ring is square, which shows how the bar lies. */
  function bar(q, rules, i) {
    const y = q.cy[i], {left, shoulder: k, ringX: X, ring: R, reach} = q, out = -left - .5, n = q.neck / 2, h = q.high, d = q.bevel;
    const plan = round(S.union(rect(left, y - q.B / 2, k, y + q.B / 2), rect(k - 1, y - q.W / 2, out, y + q.W / 2), rect(out - 1, y - n, X, y + n),
      [[[out - 1, y - n - 2.5], [out, y - n - 2.5], [out + 2.5, y - n], [out + 2.5, y + n], [out, y + n + 2.5], [out - 1, y + n + 2.5]]],
      S.disc(X, y, R, 72), rect(X, y, reach, y + R)), 2, .5);
    const mazes = rules.map((rule, j) => S.transform(round(globalThis.CrossedWindow.outline(rule, q.m,
      {pitch: q.pitch, lane: q.lane, soft: 0, sx: q.sx, sy: q.sy}), 0, q.soft), {dx: q.cx[j] - q.peg, dy: y}));
    return plate(tidy(S.difference(plan, S.disc(X, y, q.hole, 60), ...mazes)), [[0, d], [.2, d * .4], [.4, 0], [h - .4, 0], [h - .2, d * .4], [h, d]]);
  }

  /** The lid: a plate with a small window over every peg, a grid over the gem, and lips at the sides that catch under the cabinet's rails. */
  function lid(q) {
    const {zA, zB, top, X, clear: c, shift} = q, {add, bend, mesh} = build(), out = X + q.rail + c, edge = out + 2.3, y0 = q.y0 - .8, y1 = q.y1 + 1.3;
    const open = [...q.cx.flatMap(x => q.cy.flatMap(y => round(rect(x - 7.75, y - q.run / 2 - 5, x + 7.75, y + q.run / 2 + 5), 4, 0))),
      ...cage(q).flatMap(([u, w]) => round(rect(q.gemX + u, q.boxFront + .7, q.gemX + w, q.boxBack), 2, 0))];
    const whole = S.difference(round(rect(-edge, y0, edge, y1), 3, 0), open), dent = q.click ? two(37.4, q.y1 - 3.6, 52.6, q.y1) : [];
    const far = S.distance(dent.length ? dent : whole);
    add(S.difference(whole, dent), zB, top, {c1: 1, rim: whole});
    if (q.click) { add(dent, (x, y) => zB + Math.min(1, far(x, y)), top, {c1: 1, rim: whole}); bend(...closed(S.offset(dent, -1))); }
    // Lips. They are thin where a rail passes when the lid moves forward, and keep clear of the necks of shut bars.
    const last = q.posts.length - 1, toe = curve([X, zB - 1.2 - q.rail], [out, zB - 1.2 + c]);
    q.posts.forEach(([a, b], k) => {
      const [u, w] = q.rails[k], from = k ? a + .3 : y0, to = k < last ? b - .3 : y1;
      add(two(out, from, edge, to), zA, zB + 1);
      if (!k) add(two(X + c, y0, out + 1, u - .8), zA, zB + 1);
      add(two(X + c, u, out + 1, w), zA, x => toe(Math.abs(x)));
      bend([[out, u], [out, w]], [[-out, u], [-out, w]]);
    });
    return mesh();
  }

  /** The gem: eight sides, widest in the middle. */
  function gem(q) {
    const a = q.gemWide / 2, b = q.gemDeep / 2, h = q.gemTall / 35;
    const ring = (x, y, c) => [[x, c - y], [x, y - c], [x - c, y], [c - x, y], [-x, y - c], [-x, c - y], [c - x, -y], [x - c, -y]];
    return G.loft(...[[.55, .54, .48, 0], [1, 1, 1, 16.25], [1, 1, 1, 20], [.85, .82, .82, 28.75], [.67, .63, .63, 35]].map(([u, w, c, z]) => [ring(a * u, b * w, 6.8 * c), z * h]));
  }

  /** How a bar lies: as printed, turned over front to back, turned over end for end, or given half a turn flat. */
  const poses = [[1, 0, false], [1, 0, true], [-1, Math.PI, true], [-1, Math.PI, false]];
  const side = ["Left", "Middle", "Right"], depth = ["Back", "Front"];

  function parts(kit, level, settings = {}) {
    const l = typeof level === "number" ? kit.levels[level] : level, q = frame(kit, settings), out = [], g = l.gem ?? kit.gem;
    q.gemX = q.ny === 3 ? (q.front[g][0] + q.front[g][1]) / 2 : q.cx[g];
    const put = (name, role, index, mesh, dz = 0, [s, rotate, invert] = poses[0], color = colors[role]) => {
      const {lo, hi} = G.bounds(mesh.v), center = lo.map((v, k) => (v + hi[k]) / 2);
      out.push({...G.part(name, mesh, color, [s * center[0], center[1], center[2] + dz], rotate, invert), role, index});
    };
    put("Cabinet", "body", null, cabinet(q));
    q.cx.forEach((_, j) => put(side[j] + " drawer", "drawer", j, drawer(q, j, j === g)));
    kit.bars.forEach((b, i) => put(depth[i] + " bar", "bar", i, bar(q, b.rules, i), q.zA, poses[l.pose[i]], colors.bar[i]));
    put("Lid", "top", null, lid(q));
    const ruby = gem(q); ruby.v = ruby.v.map(([x, y, z]) => [x + q.gemX, y + q.gemY, z + q.zD + 2]);
    put("Gem", "gem", null, ruby);
    return {parts: out, q};
  }
  /** The same solids where they stand with everything shut: {name, role, index, color, v, f}. */
  const placed = set => set.parts.map(p => ({name: p.name, role: p.role, index: p.index, color: p.color, v: G.assemble(p).v, f: p.f}));

  const api = {form: "chest", defaults, frame, parts, placed};
  globalThis.DrawersParts = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
