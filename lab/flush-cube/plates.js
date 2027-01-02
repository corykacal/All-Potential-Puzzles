// Still missing: the friction sizes. All nine parts build, but how they move is not tested yet. It will replace flush-cube-mesh.js.
//
// The plastic of Flush Cube, in millimetres: a core, three plates, two knobs and a heart in three pieces.
//
// The closed cube is [0,S] on all axes. The turn (x,y,z) -> (z,x,y) carries the x plate onto the y plate
// and that onto the z plate. So every part is made in the x place and flush-cube.js turns it.
//
//   core    [0,W] on all axes. Two leaning teeth on each of three faces keep a plate from lifting off.
//           The plate that comes next keeps it from sliding sideways off the teeth.
//   plate   z from W to S, y from 0 to W, as long as the cube, and a third of the near corner. Its lanes
//           are thin slits. Cell (i,j) is where the knob stands at stop i of this plate and j of the next.
//           Printed as it stands here, outer face up.
//   knob    Belongs to the next plate. The pin sits in the side edge of that plate and comes up through
//           the slit. The head lies on top, so it shows its colour and works as a handle.
//   heart   One white picture round the near corner. Each plate carries one piece of it, on its face,
//           over its front end and on the corner. Pieces x and y go in straight from above, z at a slant.
// Needs PuzzleSolid and PuzzleGeometry.
(() => {
  "use strict";
  const {part} = globalThis.PuzzleGeometry, {rect, disc, stroke, difference, intersection, offset, stack} = globalThis.PuzzleSolid;
  const root2 = Math.SQRT2, root6 = Math.sqrt(6), range = n => Array.from({length: n}, (_, i) => i);

  /** All sizes. clear is the gap between parts that slide, m the number of stops. */
  function sizes({clear = .3, m = 4} = {}) {
    const q = {clear, m, S: 78, W: 66, edge: 1, slit: 5.4, pin: 4.8, knob: 12, proud: 3, deep: 10, seat: .05};
    q.pitch = 30 / (m - 1);               // every level has the same travel
    q.far = (q.W + q.S) / 2;              // where the knob of the next plate stands, along this plate
    q.near = 8.5;                         // where a knob stands at stop 0, along its own plate
    q.mitre = clear / root2;              // how far a mitre face stands back in the near corner
    q.teeth = [[5, 12], [42, 49]];        // where the teeth grow out of the core
    q.high = 4.5; q.blunt = .8;           // how high they are and how much is cut off the sharp tip
    q.hooks = [38.5, q.W + .1];           // how far the hooks reach. The first one ends where the slits begin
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
    return intersection([loop], [[[0, low], [40, low + rise], [40, 60], [-40, 60], [-40, low + rise]]]);
  })();

  /** The piece of plate k in its own frame: face is its shape on the big face, lo and hi bound it on the
   *  front end over y, low is where it begins there and edge where it crosses onto the big face.
   *  up is the axis that points up in the picture. */
  function art(k, up, inset, q) {
    const {S, W, clear, depth} = q, u = (up - k + 3) % 3, shape = inset ? offset(outline, -inset) : outline;
    // Move a point of the picture along the diagonal until it lies on the face with normal n.
    const onto = (n, i, j) => shape.map(loop => loop.map(([a, b]) => {
      const p = [0, 0, 0];
      p[u] = 2 * b / root6; p[(u + 1) % 3] = -a / root2 - b / root6; p[(u + 2) % 3] = a / root2 - b / root6;
      return [S + p[i] - p[n], S + p[j] - p[n]];
    }));
    const face = intersection(onto(2, 0, 1), rect(0, 0, S, W)), end = intersection(onto(0, 1, 2), rect(0, W + clear, W, S));
    const edges = end.flatMap(loop => loop.map((p, i) => [p, loop[(i + 1) % loop.length]]));
    const edge = Math.min(...edges.filter(([p]) => p[1] > S - 1e-6).map(([p]) => p[0]));
    // An outline that is cut flat gives an edge with almost no height. Both of its ends count.
    const span = y => {
      const z = edges.flatMap(([[y0, z0], [y1, z1]]) => y < Math.min(y0, y1) - .02 || y > Math.max(y0, y1) + .02 ? []
        : Math.abs(y1 - y0) < .02 ? [z0, z1] : [z0 + (z1 - z0) * Math.max(0, Math.min(1, (y - y0) / (y1 - y0)))]);
      return [Math.min(...z), Math.max(...z)];
    };
    // Under the big face the piece is always as deep as its pocket.
    const at = y => { const [lo, hi] = span(y); return [y > edge - .03 ? Math.min(lo, S - depth) : lo, hi]; };
    const ys = [...new Set(edges.map(([p]) => p[0]))].sort((a, b) => a - b).filter((y, i, all) => !i || y - all[i - 1] > .02 || i === all.length - 1);
    for (let i = ys.length - 1; i; i--) { // one more bend where the lower bound passes the floor of the pocket
      const [a, b] = [span(ys[i - 1])[0], span(ys[i])[0]], z = S - depth;
      if ((a - z) * (b - z) < 0) ys.splice(i, 0, ys[i - 1] + (ys[i] - ys[i - 1]) * (a - z) / (a - b));
    }
    const table = ys.map(at), line = c => (x, y) => {
      let i = 1;
      while (i < ys.length - 1 && y > ys[i]) i++;
      const t = Math.max(0, Math.min(1, (y - ys[i - 1]) / (ys[i] - ys[i - 1])));
      return table[i - 1][c] * (1 - t) + table[i][c] * t;
    };
    return {face, ys, low: ys[0], edge, lo: line(0), hi: line(1)};
  }

  // ---- Parts ---------------------------------------------------------------------------------------

  function core(q) {
    const {W, edge: e, high: h, blunt: b} = q;
    return stack([
      {region: [[[e, 0], [W, 0], [W, W], [0, W], [0, e]]], z0: (x, y) => Math.max(0, e - x, e - y), z1: W},
      ...q.teeth.flatMap(([p, r]) => [
        {region: rect(0, p, W, r + h - b), z0: (x, y) => W + Math.max(0, y - r), z1: (x, y) => W + Math.min(h, y - p)},      // for the x plate
        {region: rect(W, 0, W + h, W), z0: (x, y) => p + x - W, z1: (x, y) => Math.min(r + x - W, r + h - b)},               // for the y plate
        {region: [[[p, W], [r, W], [r + h - b, W + h - b], [r + h - b, W + h], [p + h, W + h]]], z0: 0, z1: W}]),            // for the z plate
    ], {creases: [[[e, -1], [e, W + 1]], [[-1, e], [W + 1, e]], [[0, 0], [e, e]], [[W + h - b, -1], [W + h - b, W + 1]],
      ...q.teeth.flatMap(([p, r]) => [[[-1, r], [W + 1, r]], [[-1, p + h], [W + 1, p + h]]])]});
  }

  /** The lanes of one maze as lines. */
  function lines(lanes, q) {
    const {m, pitch, far, near} = q, at = (i, j) => [far - i * pitch, near + j * pitch], list = [[at(0, 0), [far + .001, near]]];
    for (const i of range(m)) for (const j of range(m)) {
      if (lanes.u[i * m + j]) list.push([at(i, j), at(i + 1, j)]);
      if (lanes.v[i * m + j]) list.push([at(i, j), at(i, j + 1)]);
    }
    return list;
  }

  /** lanes is null for a plain plate, and socket says whether it carries a knob. */
  function plate(lanes, socket, pic, q) {
    const {S, W, clear: g, mitre: c, edge: e, high: h, near, deep} = q, mid = q.far, back = S - q.depth, end = back - q.fit;
    const whole = [[[e, 0], [S, 0], [S, W], [0, W], [0, e]]], body = lanes ? difference(whole, stroke(lines(lanes, q), q.slit)) : whole;
    const top = (x, y) => S - Math.max(0, e - x, e - y), front = rect(end, pic.low, S, W), pocket = difference(intersection(pic.face, body), front);
    // The hole for the pin has eight sides, with one flat side up and one down.
    const r = q.pin / 2 + q.seat, t = r * Math.tan(Math.PI / 8), hole = x => Math.min(r, r + t - Math.abs(x - near)), seat = rect(near - r, W - deep, near + r, W);
    const bends = [near - t, near + t].map(x => [[x, W - deep], [x, W]]);
    const grooves = q.teeth.map(([p, s], i) => {
      const p0 = p - g * root2, s0 = s + g * root2;
      return {p0, s0, all: intersection(rect(-1, p0 + g, W + .1, s0 + h + g), body), hook: intersection(rect(-1, s0 + g, q.hooks[i], s0 + h + g), body)};
    });
    const taken = [front, ...(socket ? [seat] : [])], slabs = [
      {region: difference(body, pocket, ...taken), z0: mid, z1: top},
      {region: pocket, z0: mid, z1: back},
      {region: difference(body, ...taken, ...grooves.map(v => v.all)), z0: W + g, z1: mid},
      ...grooves.flatMap(v => [{region: v.hook, z0: W + g, z1: (x, y) => W + y - v.s0}, {region: v.all, z0: (x, y) => W + Math.min(h + g, y - v.p0), z1: mid}]),
      {region: front, z0: W + g, z1: pic.lo}, {region: front, z0: pic.hi, z1: S},
      {region: [[[W + g + c, W], [end, W], [end, end - c], [W + g + c, W + g]]], z0: W + g, z1: x => x - c}];
    if (socket) slabs.push({region: seat, z0: W + g, z1: x => mid - hole(x)}, {region: seat, z0: x => mid + hole(x), z1: top});
    return stack(slabs, {creases: [[[e, -1], [e, W]], [[-1, e], [S, e]], [[0, 0], [e, e]], ...(socket ? bends : []),
      ...grooves.map(v => [[-1, v.p0 + h + g], [W + .1, v.p0 + h + g]]), ...pic.ys.map(y => [[end, y], [S, y]])]});
  }

  /** The white piece of one plate, in the place where it is glued in. */
  function piece(pic, q) {
    const {S, W, clear: g, mitre: c} = q, back = S - q.depth, front = rect(back, pic.low, S, W);
    return stack([{region: difference(pic.face, front), z0: back, z1: S}, {region: front, z0: pic.lo, z1: pic.hi},
      {region: [[[back, W], [S, W], [S, S - c], [back, back - c]]], z0: W + g, z1: x => x - c}], {creases: pic.ys.map(y => [[back, y], [S, y]])});
  }

  function knob(q) {
    const {S, W, far, near, clear: g} = q, low = W - q.deep + .2, face = S + g;
    return stack([{region: disc(far, near, q.pin / 2, 48), z0: low, z1: face}, {region: disc(far, near, q.knob / 2, 72), z0: face, z1: face + q.proud, c1: .8}]);
  }

  /** All nine parts. Plates and heart pieces stand in the place of their x twin, and a knob in the
   *  place it has on the x plate. */
  function parts(design, {clear = .3, colors, dark, white, up = 2} = {}) {
    const q = sizes({clear, m: design.m}), names = ["X", "Y", "Z"], list = [], mazes = design.pairs.map(([a]) => a), riders = design.pairs.map(([, b]) => b);
    const box = mesh => range(3).map(i => mesh.v.reduce(([a, b], p) => [Math.min(a, p[i]), Math.max(b, p[i])], [1e9, -1e9]));
    const add = (name, mesh, color, over = false) => list.push(part(name, over ? {v: mesh.v.map(([x, y, z]) => [x, -y, -z]), f: mesh.f} : mesh, color, box(mesh).map(([a, b]) => (a + b) / 2), 0, over));
    add("Core", core(q), dark);
    names.forEach((n, k) => {
      const at = mazes.indexOf(k);
      add("Plate " + n, plate(at < 0 ? null : design.lanes[at], riders.includes(k), art(k, up, 0, q), q), colors[k]);
      add("Heart " + n, piece(art(k, up, q.fit, q), q), white, true);
    });
    riders.forEach(k => add("Knob " + names[k], knob(q), colors[k], true));
    return {q, parts: list};
  }

  globalThis.FlushCubePlates = {sizes, outline, art, core, plate, piece, knob, parts};
  if (typeof module === "object" && module.exports) module.exports = globalThis.FlushCubePlates;
})();
