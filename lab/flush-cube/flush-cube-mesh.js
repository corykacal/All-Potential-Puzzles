// Still missing: clicks at the stops. A few spots of the core, the plates and the heart still hang free in print (README, Unfinished).
//
// The plastic of Flush Cube, in millimetres: a core, three plates, two pegs and a heart in three pieces.
//
// The closed cube is [0,S] on all axes. The turn (x,y,z) -> (z,x,y) carries plate X onto plate Y and that
// onto plate Z. So every part is made in the place of plate X, and flush-cube.js turns it.
//
//   core    [0,W] on all axes. Two leaning teeth on each of three faces hold a plate down. The plate rides
//           on a narrow strip beside each tooth. The tooth near the middle steers, the other one is looser.
//   plate   z from W to S, y from 0 to W, as long as the cube, and a third of the near corner. It slides
//           along x. Its lanes are slits. Cell (i,j) is where the peg stands at stop i of this plate and
//           stop j of the next. The big knob stands where a push meets the least friction.
//   peg     Belongs to the next plate. Its foot sits in the side edge of that plate, and its low head lies
//           on this one and shows the colour of its plate.
//   heart   One white picture round the near corner. Each plate carries one piece of it, on its face, over
//           its front end and on the corner. Pieces X and Y go in straight from above, Z at a slant.
// Needs PuzzleSolid and PuzzleGeometry.
(() => {
  "use strict";
  const {part} = globalThis.PuzzleGeometry, {rect, disc, stroke, union, difference, intersection, offset, stack} = globalThis.PuzzleSolid;
  const root2 = Math.SQRT2, root6 = Math.sqrt(6), range = n => Array.from({length: n}, (_, i) => i), {min, max} = Math;

  /** All sizes. clear is the gap between parts that slide, m the number of stops. */
  function sizes({clear = .35, m = 4} = {}) {
    const q = {clear, m, S: 80, W: 68, travel: 24, edge: 1, slope: .4};
    q.pitch = q.travel / (m - 1);
    q.wide = clear + .15;                 // gap where a jam would spoil the cube: peg in slit, edge beside plate
    q.peg = 4.8; q.slit = q.peg + 2 * q.wide; q.round = .8; q.neck = 4; q.head = 12; q.flat = 2; q.float = clear + .45;
    q.far = (q.W + q.S) / 2;              // where the peg of the next plate stands, along this plate
    q.near = 16;                          // where a peg stands at stop 0, along its own plate
    q.deep = 10; q.seat = .05;            // how deep the foot of a peg sits, and its gap
    q.knob = {x: 20, y: 43, r: 9, high: 5};
    q.side = q.W - q.wide;                // where the side edge of a plate ends
    q.mitre = clear + .1;                 // how far a plate stands back from the slanted planes in the near corner
    // Teeth grow out of the core from p to r. Upright for a, then leaning. The ledge that holds the plate
    // is b high and l wide, the tooth is h high and its tip blunt. loose is extra play sideways.
    q.tooth = {a: 1.2, b: 2.4, l: 1.1, h: 5.5, blunt: 1.2};
    q.teeth = [{p: 3, r: 8, loose: .25}, {p: 46, r: 51, loose: 0}].map(v => ({...v, t: v.r + q.tooth.l + q.tooth.h - q.tooth.b - q.tooth.blunt}));
    q.strip = 4.6; q.back = .4;           // width of a riding strip, and how far the rest of the face stands back
    q.depth = 2.4; q.fit = .1;            // how deep the heart lies and how much smaller it is than its pocket
    return q;
  }

  // ---- The heart, drawn as the eye sees it along the diagonal of the cube --------------------------

  /** Outline around the near corner at (0,0). It crosses the two upper edges where it is widest and
   *  ends blunt on the lower one, so no piece gets a thin splinter at an edge. */
  const outline = (() => {
    const nodes = [[0, 13], [2.5, 17.5], [6, 19.6], [10.5, 19.6], [16.5, 19.6], [20.8, 16.5], [20.8, 20.8 / Math.sqrt(3)], [20.8, 1], [9, -10], [0, -21]], half = [];
    for (let k = 0; k < 9; k += 3) for (let i = 0; i < 16; i++) {
      const t = i / 16, s = 1 - t, w = [s * s * s, 3 * s * s * t, 3 * s * t * t, t * t * t];
      half.push([0, 1].map(c => w.reduce((sum, x, j) => sum + x * nodes[k + j][c], 0)));
    }
    const loop = [...half, [0, -21], ...half.slice(1).reverse().map(([a, b]) => [-a, b])];
    const low = -19.7, rise = 40 / Math.sqrt(3);
    return intersection([loop], [[[0, low], [40, low + rise], [40, 60], [-40, 60], [-40, low + rise]]]).map(l => l.map(p => p.map(v => .95 * v)));
  })();

  /** The piece of plate k in its own frame: face is its shape on the big face, lo and hi bound it on the
   *  front end over y, low is where it begins there and edge where it crosses onto the big face.
   *  up is the axis that points up in the picture. */
  function art(k, up, inset, q) {
    const {S, W, clear, depth, side} = q, u = (up - k + 3) % 3, shape = inset ? offset(outline, -inset) : outline;
    // Move a point of the picture along the diagonal until it lies on the face with normal n.
    const onto = (n, i, j) => shape.map(loop => loop.map(([a, b]) => {
      const p = [0, 0, 0];
      p[u] = 2 * b / root6; p[(u + 1) % 3] = -a / root2 - b / root6; p[(u + 2) % 3] = a / root2 - b / root6;
      return [S + p[i] - p[n], S + p[j] - p[n]];
    }));
    const face = intersection(onto(2, 0, 1), rect(0, 0, S, side)), end = intersection(onto(0, 1, 2), rect(0, W + clear, side, S));
    const edges = end.flatMap(loop => loop.map((p, i) => [p, loop[(i + 1) % loop.length]]));
    const edge = min(...edges.filter(([p]) => p[1] > S - 1e-6).map(([p]) => p[0]));
    // An outline that is cut flat gives an edge with almost no height. Both of its ends count.
    const span = y => {
      const z = edges.flatMap(([[y0, z0], [y1, z1]]) => y < min(y0, y1) - .02 || y > max(y0, y1) + .02 ? []
        : Math.abs(y1 - y0) < .02 ? [z0, z1] : [z0 + (z1 - z0) * max(0, min(1, (y - y0) / (y1 - y0)))]);
      return [min(...z), max(...z)];
    };
    // Under the big face the piece is always as deep as its pocket.
    const at = y => { const [lo, hi] = span(y); return [y > edge - .03 ? min(lo, S - depth) : lo, hi]; };
    const ys = [...new Set(edges.map(([p]) => p[0]))].sort((a, b) => a - b).filter((y, i, all) => !i || y - all[i - 1] > .02 || i === all.length - 1);
    for (let i = ys.length - 1; i; i--) { // one more bend where the lower bound passes the floor of the pocket
      const [a, b] = [span(ys[i - 1])[0], span(ys[i])[0]], z = S - depth;
      if ((a - z) * (b - z) < 0) ys.splice(i, 0, ys[i - 1] + (ys[i] - ys[i - 1]) * (a - z) / (a - b));
    }
    const table = ys.map(at), line = c => (x, y) => {
      let i = 1;
      while (i < ys.length - 1 && y > ys[i]) i++;
      const t = max(0, min(1, (y - ys[i - 1]) / (ys[i] - ys[i - 1])));
      return table[i - 1][c] * (1 - t) + table[i][c] * t;
    };
    return {face, ys, low: ys[0], edge, lo: line(0), hi: line(1)};
  }

  // ---- Parts ---------------------------------------------------------------------------------------

  /** The same teeth and strips three times: along x on top, along y on the right, along z at the back.
   *  In the last millimetre they get narrower and lower, so a sliding plate finds no sharp corner. */
  function core(q) {
    const {W, edge: e, teeth, tooth: {a, b, l, h, blunt}} = q, F = W - q.back, end = v => max(0, v - W + 1);
    return stack([
      {region: [[[e, 0], [F, 0], [F, F], [0, F], [0, e]]], z0: (x, y) => max(0, e - x, e - y), z1: F},
      ...teeth.flatMap(({p, r, t}) => { const s = r + q.strip; return [
        {region: [[[0, p], [W - 1, p], [W, p + .5], [W, r - .5], [W - 1, r], [0, r]]], z0: F - 1, z1: (x, y) => W + min(h, a + y - p)},
        {region: [[[0, r], [W - 1, r], [W, r - .5], [W, t - .5], [W - 1, t], [0, t]]], z0: (x, y) => W + b + max(0, y - r - l) + .4 * end(x), z1: W + h},
        {region: [[[0, r], [W - 1, r], [W, r - .5], [W, s], [0, s]]], z0: F - 1, z1: x => W - .4 * end(x)},
        {region: rect(F - 1, 0, W + b, W), z0: (x, y) => p + max(0, x - W - a) + .5 * end(y), z1: (x, y) => r - .5 * end(y)},
        {region: [[[W + b, 0], [W + h, 0], [W + h, W], [W + b + .4, W], [W + b, W - 1]]], z0: (x, y) => p + x - W - a + .5 * end(y), z1: (x, y) => min(t, r + l + x - W - b) - .5 * end(y)},
        {region: [[[F - 1, 0], [W, 0], [W, W - 1], [W - .4, W], [F - 1, W]]], z0: (x, y) => r - .5 * end(y), z1: s},
        {region: [[[p, F], [p, W + a], [p + h - a, W + h], [t, W + h], [t, W + h - blunt], [r + l, W + b], [r, W + b], [r, W], [s, W], [s, F]]], z0: 0, z1: W, c0: .4, c1: .5}]; }),
    ], {creases: [[[e, -1], [e, F]], [[-1, e], [F, e]], [[0, 0], [e, e]], [[W - 1, -1], [W - 1, W]], [[F - 1, W - 1], [W + h, W - 1]],
      [[W + a, -1], [W + a, W]], [[W + h - blunt, -1], [W + h - blunt, W]], ...teeth.flatMap(({p, r}) => [[[-1, p + h - a], [W, p + h - a]], [[-1, r + l], [W, r + l]]])]});
  }

  /** The slits of one maze. Corners of the walls are rounded, so a peg finds its lane. */
  function slits(lanes, q) {
    const {m, pitch, far, near, slit, round: r} = q, at = (i, j) => [far - i * pitch, near + j * pitch], list = [[at(0, 0), [far + .001, near]]], arms = new Map(), h = slit / 2;
    const lane = (i, j, a, b) => {
      list.push([at(i, j), at(a, b)]);
      for (const [x, y, dx, dy] of [[i, j, i - a, b - j], [a, b, a - i, j - b]]) arms.set(x * m + y, [...arms.get(x * m + y) || [], [dx, dy]]);
    };
    for (const i of range(m)) for (const j of range(m)) {
      if (lanes.u[i * m + j]) lane(i, j, i + 1, j);
      if (lanes.v[i * m + j]) lane(i, j, i, j + 1);
    }
    // Where two lanes meet at a right angle, a quarter round takes the place of the sharp wall corner.
    const rounds = [...arms].flatMap(([c, dirs]) => dirs.filter(d => d[0]).flatMap(([a]) => dirs.filter(d => d[1]).map(([, b]) => {
      const [x, y] = at(c / m | 0, c % m), quarter = range(7).map(k => k * Math.PI / 12);
      return [[[x, y], [x + a * (h + r), y], ...quarter.map(t => [x + a * (h + r - r * Math.sin(t)), y + b * (h + r - r * Math.cos(t))]), [x, y + b * (h + r)]]];
    })));
    return union(stroke(list, slit), ...rounds);
  }

  /** lanes is null for a plain plate, and socket says whether it carries a peg. */
  function plate(lanes, socket, pic, q) {
    const {S, W, clear: g, mitre: c, edge: e, slope, near, far, deep, side, tooth: {a, b, l, h}} = q;
    const low = W + g, base = low + slope, deck = W + 6.6, back = S - q.depth, end = back - q.fit, top = (x, y) => S - max(0, e - x, e - y);
    const whole = [[[e, 0], [S, 0], [S, side], [0, side], [0, e]]], body = lanes ? difference(whole, slits(lanes, q)) : whole;
    const front = rect(end, pic.low, S, side), pocket = difference(intersection(pic.face, body), front);
    const tip = base + c, corner = [[[tip, side], [end, side], [end, end - c], [tip, base]]];
    // Bottom edges that can rub get a slope. The front end and the slanted planes touch nothing.
    const rub = [[[0, 0], [S + 9, 0], [S + 9, S + 9], [tip, S + 9], [tip, side], [0, side]]];
    // The hole for the foot of the peg has eight sides, with one flat side up and one down.
    const r = q.peg / 2 + q.seat, f = r * Math.tan(Math.PI / 8), hole = x => min(r, r + f - Math.abs(x - near)), seat = rect(near - r, W - deep, near + r, side);
    // A groove for every tooth, half a millimetre wider at its mouth. Only the steering side of a tooth and the
    // flat ledge touch. Slanted faces keep a distance that the play of the plate never uses up.
    const grooves = q.teeth.map(v => {
      const play = g + v.loose, slant = 2 * g + .2 + v.loose, P = v.p - play, R = v.r + play, T = v.t + play + .25, X = W + g + .25;
      return {all: [[[-1, P - .5], [0, P - .5], [1, P], [X, P], [X, T], [-1, T]]], open: [[[-1, P - .5], [0, P - .5], [1, P], [X, P], [X, R], [1, R], [0, R + .5], [-1, R + .5]]],
        bar: (x, y) => W + b - g + max(0, y - v.r - l - slant + g), over: (x, y) => W + min(h + g + .3, a + slant + y - v.p),
        bends: [v.r + l + slant - g, v.p + h + g + .3 - a - slant]};
    });
    const taken = [front, ...(socket ? [seat] : [])], open = grooves.map(v => v.open), slabs = [
      {region: difference(body, front, ...open), z0: low, z1: base, c0: slope, rim: [...rub, ...(lanes ? slits(lanes, q) : []), ...open.flat()]},
      {region: difference(body, ...taken, ...grooves.map(v => v.all)), z0: base, z1: deck},
      ...grooves.flatMap(v => [{region: intersection(difference(v.all, v.open), body), z0: base, z1: v.bar}, {region: intersection(v.all, body), z0: v.over, z1: deck}]),
      {region: difference(body, pocket, ...taken), z0: deck, z1: top}, {region: pocket, z0: deck, z1: back},
      {region: front, z0: low, z1: pic.lo}, {region: front, z0: pic.hi, z1: S}, {region: corner, z0: low, z1: x => x - c, c0: slope, rim: rub},
      {region: disc(q.knob.x, q.knob.y, q.knob.r, 72), z0: S - 1, z1: S + q.knob.high, c1: 1.5}];
    if (socket) slabs.push({region: seat, z0: base, z1: x => far - hole(x)}, {region: seat, z0: x => far + hole(x), z1: top});
    return stack(slabs, {creases: [...[tip + slope, deck + c].map(x => [[x, side], [x, base]]), [[e, -1], [e, side]], [[-1, e], [S, e]], [[0, 0], [e, e]],
      ...(socket ? [near - f, near + f].map(x => [[x, W - deep], [x, side]]) : []),
      ...grooves.flatMap(v => v.bends.map(y => [[-1, y], [W + 2, y]])), ...pic.ys.map(y => [[end, y], [S, y]])]});
  }

  /** The white piece of one plate, in the place where it is glued in. */
  function piece(pic, q) {
    const {S, W, clear: g, mitre: c, side} = q, back = S - q.depth, front = rect(back, pic.low, S, side);
    return stack([{region: difference(pic.face, front), z0: back, z1: S}, {region: front, z0: pic.lo, z1: pic.hi},
      {region: [[[back, side], [S, side], [S, S - c], [back, back - c]]], z0: W + g, z1: x => x - c}], {creases: pic.ys.map(y => [[back, y], [S, y]])});
  }

  /** A peg in its place at stop 0. It is thick only near its foot. There it meets the walls and bends least. */
  function peg(q) {
    const {S, W, far, near} = q, thin = (q.peg - q.neck) / 2, full = W + 2.8, face = S + q.float;
    return stack([{region: disc(far, near, q.peg / 2, 48), z0: W - q.deep + .2, z1: full, c0: .5, c1: thin},
      {region: disc(far, near, q.neck / 2, 48), z0: full - 1, z1: face + 1}, {region: disc(far, near, q.head / 2, 72), z0: face, z1: face + q.flat, c1: .8}]);
  }

  /** All nine parts. Plates and heart pieces stand in the place of their X twin, and a peg in the place
   *  it has on the plate whose maze it runs in. */
  function parts(design, {clear = .35, colors, dark, white, up = 2} = {}) {
    const q = sizes({clear, m: design.m}), names = ["X", "Y", "Z"], list = [], mazes = design.pairs.map(([a]) => a), riders = design.pairs.map(([, b]) => b);
    const box = mesh => range(3).map(i => mesh.v.reduce(([a, b], p) => [min(a, p[i]), max(b, p[i])], [1e9, -1e9]));
    const add = (name, mesh, color, over = false) => list.push(part(name, over ? {v: mesh.v.map(([x, y, z]) => [x, -y, -z]), f: mesh.f} : mesh, color, box(mesh).map(([a, b]) => (a + b) / 2), 0, over));
    add("Core", core(q), dark);
    names.forEach((n, k) => {
      const at = mazes.indexOf(k);
      add("Plate " + n, plate(at < 0 ? null : design.lanes[at], riders.includes(k), art(k, up, 0, q), q), colors[k]);
      add("Heart " + n, piece(art(k, up, q.fit, q), q), white, true);
    });
    riders.forEach(k => add("Peg " + names[k], peg(q), colors[k], true));
    return {q, parts: list};
  }

  // ---- Friction ------------------------------------------------------------------------------------

  /** How a plate behaves when it is pushed along x at height y and z of its own frame, stick millimetres out.
   *  guided is the length that is still held by the steering tooth, without its tapered ends.
   *  A push beside the middle of that tooth turns the plate. One end then leans on the upright root of the
   *  tooth, the other on its slanted side, which also lifts the plate against the ledge. A push above the
   *  sliding plane presses the front down on the strip and the rear up against the ledge. With a friction
   *  number u these loads hold back u * (turn * e + 2 * lift) / guided of the push. When that reaches the
   *  whole push, pushing harder no longer helps. limit is the friction number where this happens. */
  function hold(q, stick, y, z) {
    const {p, r} = q.teeth[1], e = Math.abs(y - (p + r) / 2), lift = Math.abs(z - q.W - q.tooth.b / 2), guided = q.W - stick - 2;
    return {guided, e, limit: guided / ((2 + root2) * e + 2 * lift)};
  }

  globalThis.FlushCubeMesh = {sizes, outline, art, core, slits, plate, piece, peg, parts, hold};
  if (typeof module === "object" && module.exports) module.exports = globalThis.FlushCubeMesh;
})();
