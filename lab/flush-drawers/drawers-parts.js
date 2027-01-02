// STILL MISSING: the solids below are the older flat form with three side bars. The chest that replaces them:
// - Two side bars (nx 2), three drawers, four stops, gem in the middle drawer. Everything shut is every level's start.
//   A bar goes in from the right (pose 0, 1) or the left (pose 2, 3, start stop 3), so both side walls are alike.
// - Each bar has its own bold colour and a big handle, round with one pointed corner. Point to the back: pose 0 or 2,
//   to the front: pose 1 or 3. That shows all four ways without dots or text.
// - The top is a closed plate with a window over each of the six pegs and a cage over the gem. It slides 9 mm back past
//   a click and then lifts off. Hooks under it lie in the side walls in front of each bar. Beside a shut bar there is only
//   the narrow neck (16 wide), so they can pass. A bar pulled out puts its wide part (34) in their way and locks the top.
//   A drawer moves along the same line as the top and cannot lock it. That would take hooks under the edges of its deck.
// - Clear .5, pin 5.4, lane 7, pitch 9. Peg rows at y 23 and -23, drawers at x -46, 0, 46. Plates of at most 210 mm.
//
// The printable solids of Drawers, in millimetres.
//
// A small cabinet. Three equal lower drawers open towards the player, three
// upper drawers open to the right. Where two cross, a domed peg on the lower
// drawer runs in a maze cut through the upper one. A gem stands in the front of
// one lower drawer. It is a spool: wide base in the drawer, neck in a slot of
// the lid, crown on top. The slot runs to the front edge, so the gem can be
// pulled at once but only comes out when its drawer is fully open.
//
// The lid slides in from the back under leaning edges and two short rails, and
// two bumps click into notches near the front.
//
// World axes: x right, y away from the player, z up. Every slope is 45 degrees
// or steeper, so nothing needs supports. Needs PuzzleSolid and CrossedWindow,
// and works in the browser and in Node.
(() => {
  "use strict";
  if (typeof require === "function" && !globalThis.CrossedWindow) require("./window.js");
  const G = globalThis.PuzzleGeometry, S = globalThis.PuzzleSolid;

  /** Print settings. The third argument of parts() overrides any of them. */
  const defaults = {
    pitch: 9, lane: 7, pin: 5.4, soft: 1.8, // one stop, width of a maze lane, thickness of a peg, radius of the maze corners
    rim: 4, rib: 3, slim: 4,      // upper drawer beside its mazes, wall between two upper drawers, a lower drawer is this much narrower
    clear: .35, lift: .4,         // sliding gap on each side, and above
    floor: 2.4, low: 7, high: 5, cover: 3.4, // heights of cabinet floor, lower drawer, upper drawer and lid
    lap: 3.45, wall: 3.65,        // lid resting on the side walls, wall outside the lid
    gemWide: 32, gemTall: 10, neck: 11, crown: 12, // base width and height, neck across, radius of the crown
    snap: 1, finger: 27,          // bump that clicks (0 for none) and the length of its springy strip
    handle: 9, pull: 7.8,         // how far the handles of lower and upper drawers stick out
    bevel: .35                    // broken edges on the print bed
  };

  /** Every dimension that follows from a kit and the print settings. Plain numbers and lists only. */
  function frame(kit, settings = {}) {
    const q = {...defaults, ...settings, sx: 1, sy: -1, nx: kit.nx, ny: kit.ny, m: kit.m};
    if (kit.home.some(h => h)) throw Error("Drawers need every home stop at 0, where they are shut");
    q.mid = (q.m - 1) / 2; q.run = (q.m - 1) * q.pitch;
    q.W = q.run + q.lane; q.B = q.W + 2 * q.rim; q.D = q.B - q.slim; // one maze, upper drawer, lower drawer
    q.S = q.B + q.rib + 2 * q.clear;                                 // from one drawer to the next
    q.cx = Array.from({length: q.ny}, (_, j) => (j - (q.ny - 1) / 2) * q.S);
    q.cy = Array.from({length: q.nx}, (_, i) => ((q.nx - 1) / 2 - i) * q.S);
    q.zA = q.floor + q.lift + q.low; q.zB = q.zA + q.high + q.lift; q.top = q.zB + q.cover;
    // Left to right. The cabinet is as wide on the right as on the left.
    q.left = q.cx[0] - q.mid * q.pitch - q.W / 2 - q.rim;            // left end of an upper drawer
    q.inner = q.clear - q.left;                                      // inner face of the left wall
    q.edge = q.inner + q.lap; q.groove = q.edge + q.clear; q.X = q.groove + q.wall; // edge of the lid, face beside it, outside
    q.ledge = q.cx[q.ny - 1] + q.D / 2 + q.clear;                    // side blocks start here
    q.neckWide = q.W;                                                // upper drawers are this wide where they leave the cabinet
    q.shoulder = q.groove - q.run - .4;                              // and run against the wall here when fully open
    // Front to back.
    q.end = q.cy[0] + q.B / 2; q.back = q.end + q.clear; q.y1 = q.back + 3.35;
    q.gemDeep = q.run - 4.8;
    q.boxBack = -q.end - 1; q.pocketBack = q.boxBack - 2.2; q.pocketFront = q.pocketBack - q.gemDeep - 2 * q.clear;
    q.y0 = q.pocketFront - 2.6; q.gemY = (q.pocketBack + q.pocketFront) / 2;
    q.boxTall = q.zB - q.floor - q.lift;                             // the front of a lower drawer reaches up to the lid
    q.railEnd = q.pocketBack - 6.1;
    q.click = q.y0 + 4.5;
    return q;
  }

  // ---- Helpers ----------------------------------------------------------------

  const box = (x0, y0, x1, y1, r) => [G.rectangle(x1 - x0, y1 - y0, r).map(([x, y]) => [x + (x0 + x1) / 2, y + (y0 + y1) / 2])];
  const mirror = region => region.map(loop => loop.map(([x, y]) => [-x, y]).reverse());
  const both = region => [region, mirror(region)];
  const slab = (z0, z1, ...regions) => ({z0, z1, region: regions.length > 1 ? S.union(...regions) : regions[0]});
  /** Stack slabs, then move vertices to turn steps into slopes. Every wall has a vertex at every height. */
  function solid(slabs, bend) {
    const {v, f} = S.layers(slabs);
    return {v: bend ? v.map(p => bend(...p)) : v, f};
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
    const {v, f} = S.layers([slab(steps[0][0], steps[steps.length - 1][0], inset(region, steps[0][1]))]);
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

  // ---- Parts ------------------------------------------------------------------

  /** Inner face of the leaning side edge above the walls: notch, hill, then free run to the back. [y, x] from the front. */
  function profile(q) {
    const g = q.groove, c = q.click;
    return q.snap ? [[q.y0 - 1, g], [c - 2.7, g], [c - 1.35, g + 1.35], [c + .6, g + 1.35], [c + 1.95, g],
      [q.y0 + 10.6, g], [q.y0 + 13, g + .8], [q.y1 - 5, g + .8]] : [[q.y0 - 1, g], [q.y1 - 5, g]];
  }

  function tray(q) {
    const {X, y0, y1, zA, zB, clear, rib} = q, g = q.groove, h = q.S / 2, half = (q.S - q.D) / 2 - clear;
    const plan = box(-X, y0, X, y1, 4), porch = -q.back;
    const channels = q.cx.map(c => S.rect(c - q.D / 2 - clear, y0 - 1, c + q.D / 2 + clear, q.back));
    const gapsX = q.cx.slice(1).map(c => c - h), gapsY = q.cy.slice(1).map(c => c + h), open = q.neckWide / 2 + clear;
    const right = S.union(...gapsY.map(y => S.rect(g, y - h + open, X, y + h - open)),
      S.rect(g, q.cy[0] + open, X, y1), S.rect(g, y0, X, q.cy[q.nx - 1] - open));
    const walls = S.intersection(plan, S.union(right, S.rect(-X, y0, -q.inner, y1), S.rect(-X, q.back, X, y1),
      ...both(S.rect(q.ledge, y0, X, porch)), ...gapsX.map(x => S.rect(x - half, y0, x + half, porch)),
      ...gapsY.flatMap(y => [...both(S.rect(q.ledge, y - rib / 2, X - 1, y + rib / 2)), ...gapsX.map(x => S.rect(x - half, y - rib / 2, x + half, y + rib / 2))])));
    const line = profile(q), lean = [[[X + 1, y0 - 1], [X + 1, y1 - 5], ...line.slice().reverse().map(([y, x]) => [x, y])]];
    const face = y => { // x of that inner face at y
      let k = 1;
      while (k < line.length - 1 && line[k][0] < y) k++;
      const [[a, p], [b, r]] = [line[k - 1], line[k]];
      return p + (r - p) * Math.max(0, Math.min(1, (y - a) / (b - a)));
    };
    const lips = S.union(S.intersection(plan, mirror(lean)), S.intersection(plan, lean, S.union(right, S.rect(g - 1, y0, X, porch))),
      ...gapsX.map(x => S.rect(x - 1.5, y0, x + 1.5, q.railEnd)));
    return solid([slab(0, .2, inset(plan, q.bevel)), slab(.2, .4, inset(plan, q.bevel * .4)), slab(.4, q.floor, plan),
      slab(q.floor, zA - 1.2, S.difference(plan, ...channels)), slab(zA - 1.2, zA, S.difference(plan, ...channels, ...q.cy.flatMap((_, i) => [...marks(q, i, 1), ...marks(q, i, -1)]))), slab(zA, zB, walls),
      slab(zB, zB + .6, lips), slab(zB + .6, zB + 1.4, lips), slab(zB + 1.4, q.top, lips)], (x, y, z) => {
      const up = z - zB, side = Math.sign(x);
      if (up < -1e-6) return [x, y, z];
      if (Math.abs(side * x - face(y)) < .003) {
        const to = Math.min(side * x, g + 1.4 - up + .01 * (side * x - g)); // the last term keeps points apart
        // The corners of the notch slide along its flanks, so that its roof leans too and stays wide enough for the bump.
        const along = side * x > g + 1.3 ? Math.min(side * x - to, .99 * 1.35) * Math.sign(y - q.click + .4) : 0;
        return [side * to, y + along, z];
      }
      const rail = gapsX.find(c => Math.abs(x - c) < 1.51);
      if (rail !== undefined && y < q.railEnd + .01 && up > 1.4) return [x + Math.sign(x - rail) * (up - 1.4), y, z];
      return [x, y, z];
    });
  }

  /** Every lower drawer is this one, built at x = 0. */
  function lower(q) {
    const w = q.D / 2, r = q.pin / 2, {y0, low, lift, high} = q, pegs = q.cy.map(y => y + q.mid * q.pitch);
    const grip = [[[-6, y0 + 1], [-6, y0 - 2], [-11, y0 - q.handle + 1.5], [-11, y0 - q.handle], [11, y0 - q.handle], [11, y0 - q.handle + 1.5], [6, y0 - 2], [6, y0 + 1]]];
    const bar = S.rect(-w, y0, w, q.end), plan = round(S.union(bar, grip), 1.5, 1.5);
    const head = S.intersection(plan, S.rect(-w - 1, y0 - q.handle - 1, w + 1, q.boxBack));
    const pocket = box(-q.gemWide / 2 - q.clear, q.pocketFront, q.gemWide / 2 + q.clear, q.pocketBack, 2);
    const discs = pegs.map(y => S.disc(0, y, r, 40)), tip = low + lift + high - .4;
    // A root flare, a straight shaft and a round tip: [height, radius].
    const dome = [[low, r + .4], [low + .6, r], [tip - 1.4, r], [tip - .8, r - .3], [tip - .4, r - .75], [tip, r - 1.5]];
    return solid([slab(0, .2, inset(plan, q.bevel)), slab(.2, .4, inset(plan, q.bevel * .4)), slab(.4, 2.4, plan),
      slab(2.4, low, S.difference(plan, pocket)), slab(low, q.boxTall, S.difference(head, pocket)),
      ...dome.slice(1).map(([z], k) => slab(dome[k][0], z, ...discs))], (x, y, z) => {
      const p = pegs.find(c => Math.hypot(x, y - c) < r + .01), ring = p !== undefined && dome.find(([h]) => Math.abs(h - z) < .001);
      if (!ring) return [x, y, z];
      const s = ring[1] / Math.hypot(x, y - p);
      return [x * s, p + (y - p) * s, z];
    });
  }

  /** One, two or three holes name a side drawer, and their corner tells which side is up. The cabinet has the same dents below. */
  const marks = (q, i, side) => Array.from({length: i + 1}, (_, k) => S.disc(q.ledge + 2.65 + 4 * k, q.cy[i] + side * q.mid * q.pitch, 1.4, 20));

  /** One upper drawer in pose 0. It is the same from above and below apart from its mazes. */
  function upper(q, bar, i) {
    const y = q.cy[i], a = q.X, b = q.X + q.pull, n = q.neckWide / 2;
    const grip = [[[a - 1, y - 6], [a + 1.5, y - 6], [b - 1.5, y - 11], [b, y - 11], [b, y + 11], [b - 1.5, y + 11], [a + 1.5, y + 6], [a - 1, y + 6]]];
    const plan = round(S.union(S.rect(q.left, y - q.B / 2, q.shoulder, y + q.B / 2), S.rect(q.shoulder - 1, y - n, a, y + n), grip), 1.5, .5); // more than .5 would meet the corner of the opening at the last stop
    const mazes = bar.rules.map((rule, j) => S.transform(round(globalThis.CrossedWindow.outline(rule, q.m,
      {pitch: q.pitch, lane: q.lane, soft: 0, sx: q.sx, sy: q.sy}), 0, q.soft), {dx: q.cx[j] - q.sx * q.mid * q.pitch, dy: y}));
    const h = q.high, d = q.bevel;
    return plate(tidy(S.difference(plan, ...mazes, ...marks(q, i, 1))), [[0, d], [.2, d * .4], [.4, 0], [h - .4, 0], [h - .2, d * .4], [h, d]]);
  }

  function lid(q) {
    const {edge: E, y0, y1, cover} = q, h = q.S / 2, half = q.neck / 2 + .6, seat = q.gemY + 1, c = q.click;
    const view = q.cy.map(y => box(-q.inner + 3.85, y - q.W / 2 - .4, q.inner - 3.85, y + q.W / 2 + .4, 3));
    const slots = q.cx.map(x => S.union(S.rect(x - half, y0 - 1, x + half, seat), S.disc(x, seat, half, 48),
      [[[x - half - 2.5, y0 - 1], [x + half + 2.5, y0 - 1], [x, y0 + half + 1.5]]]));
    const gaps = q.cx.slice(1).map(x => x - h), rails = gaps.map(x => S.rect(x - 1.5 - q.clear, y0 - 1, x + 1.5 + q.clear, q.railEnd + q.clear));
    const slits = q.snap ? both(S.union(S.rect(E - 4.2, y0 - 1, E - 3, y0 + q.finger), S.disc(E - 3.6, y0 + q.finger, .6, 16))) : [];
    const blank = [[[-E + 1.5, y0], [E - 1.5, y0], [E, y0 + 1.5], [E, y1], [-E, y1], [-E, y0 + 1.5]]];
    const plan = S.difference(blank, ...view, ...slots, ...rails, ...slits);
    const bump = q.snap ? both([[[E - 1, c - 1 - q.snap], [E, c - 1 - q.snap], [E + q.snap, c - 1], [E + q.snap, c + 1], [E, c + 1 + q.snap], [E - 1, c + 1 + q.snap]]]) : [];
    const low = tidy(S.union(plan, ...bump));
    return solid([slab(0, .2, inset(low, .25)), slab(.2, .4, low), slab(.4, 1.2, low), slab(1.2, 1.4, plan), slab(1.4, cover, plan),
      slab(cover, cover + 1.6, box(-25, y1 - 4.5, 25, y1 - 2, 1))], (x, y, z) => {
      const side = Math.sign(x), gap = gaps.find(a => Math.abs(x - a) < 1.51 + q.clear);
      if (z > 1.39 && z < cover + .01 && gap !== undefined && y < q.railEnd + q.clear + .01) return [x + Math.sign(x - gap) * Math.max(0, z - 1.4), y, z];
      const lean = E + 1.4 - Math.min(z, cover), a = E - 3, d = side * x;
      if (d <= a || lean >= E + q.snap) return [x, y, z];
      return [side * (d > E ? E + (d - E) * (lean - E) / q.snap : a + (d - a) * (Math.min(lean, E) - a) / 3), y, z];
    });
  }

  /** Eight sided spool, standing at the origin. */
  function gem(q) {
    const ring = (x, y, c) => [[x, c - y], [x, y - c], [x - c, y], [c - x, y], [-x, y - c], [-x, c - y], [c - x, -y], [x - c, -y]];
    const even = r => ring(r, r, r * (2 - Math.SQRT2)), a = q.gemWide / 2, b = q.gemDeep / 2, t = q.gemTall, n = q.neck / 2, k = t + q.cover + .8, c = q.crown;
    return G.loft([ring(a - .4, b - .4, 4.9), 0], [ring(a, b, 5), .4], [ring(a, b, 5), t - .4], [ring(a - .4, b - .4, 4.9), t], [even(n), t],
      [even(n), k], [even(c), k + c - n], [even(c), k + c - n + 1], [even(c - 5), k + c - n + 8]);
  }

  // ---- Assembly ---------------------------------------------------------------

  const colors = {tray: "#2b3a4a", lower: "#eeaa3d", upper: "#2f6fc4", lid: "#2b3a4a", gem: "#e01f4f"};

  /** Solids of one level at their assembled pose, everything shut. Sliding parts float in the middle of their play. */
  function parts(kit, level, settings = {}) {
    const l = typeof level === "number" ? kit.levels[level] : level, q = frame(kit, settings), out = [];
    const put = (name, role, index, mesh, [dx, dy, dz], turned = false) => {
      const b = G.bounds(mesh.v), center = b.lo.map((v, k) => (v + b.hi[k]) / 2 + [dx, dy, dz][k]);
      out.push({...G.part(name, mesh, colors[role], center, 0, turned), role, index});
    };
    put("Cabinet", "tray", null, tray(q), [0, 0, 0]);
    const one = lower(q);
    q.cx.forEach((x, j) => put("Lower drawer " + (j + 1), "lower", j, one, [x, 0, q.floor + q.lift / 2]));
    kit.bars.forEach((bar, i) => put("Upper drawer " + (i + 1), "upper", i, upper(q, bar, i), [0, 0, q.zA + q.lift / 2], l.pose[i] === 1));
    put("Lid", "lid", null, lid(q), [0, 0, q.zB + .1]);
    put("Gem", "gem", null, gem(q), [q.cx[l.gem ?? kit.gem], q.gemY, q.floor + q.lift / 2 + 2.4 + .1]);
    return {parts: out, q};
  }

  const api = {defaults, frame, parts};
  globalThis.DrawersParts = api;
  if (typeof module === "object" && module.exports) module.exports = api;
})();
