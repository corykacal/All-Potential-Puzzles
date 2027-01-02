// The plastic of Flush Cube: one inner block, three covers, three bars and three pegs.
//
// The cube is [0,S] on all axes and looks the same from x, y and z: the turn
// (x,y,z) -> (z,x,y) carries every x part onto its y twin. So only the x parts
// are made here, standing where they belong, and flush-cube.js turns the copies.
//
//   inner block  [0,W] on all axes
//   x bar        a flat plate, y from F to W, z from W to W+T, as long as the cube
//   x cover      the roof over that plate, its outer guide, and a third of the far corner
//   x peg        sits in the x bar, points to +y and runs in the maze of the z bar
//
// The maze of the x bar is cut right through. The peg of the y bar comes up
// through it. Cell (u,v) belongs to x bar stop u and y bar stop v.
// Needs PuzzleSolid and PuzzleGeometry.
(() => {
  "use strict";
  const S = globalThis.PuzzleSolid, {part} = globalThis.PuzzleGeometry;

  /** All sizes in millimetres. clear is the gap on each side of a bar. */
  function sizes({clear = .3, m = 6} = {}) {
    const q = {clear, m, pitch: 7.5, lane: 6.1, peg: 4.9, W: 54, T: 9, F: 3.2, roof: 3.5, edge: .8, glue: .1};
    q.S = q.W + q.T + q.roof;
    q.far = q.W + q.T / 2;          // where the peg of the next bar stands, along this bar
    q.near = 8.75;                  // where a peg stands at stop 0, along its own bar
    q.deep = 10;                    // how far a peg sits in its bar
    q.click = .5;                   // how far the spring gives way between two stops
    q.reach = 2 * clear + q.click;  // how far its tooth stands out
    q.tongues = [[8, 18], [36, 46]];
    q.window = {x0: 16, x1: 62.2, y0: 5.2, y1: 49.8};
    return q;
  }

  /** Slabs of one outline with boxes cut out. A box is {region, z0, z1}. more goes to every slab. */
  function carve(region, z0, z1, boxes, more = {}) {
    const levels = [...new Set([z0, z1, ...boxes.flatMap(b => [b.z0, b.z1])])].filter(z => z >= z0 && z <= z1).sort((a, b) => a - b);
    return levels.slice(1).map((top, k) => {
      const low = levels[k], cut = boxes.filter(b => b.z0 <= low && b.z1 >= top).map(b => b.region);
      return {region: cut.length ? S.difference(region, ...cut) : region, z0: low, z1: top, rim: more.rim,
        c0: low === z0 ? more.c0 || 0 : 0, c1: top === z1 ? more.c1 || 0 : 0};
    });
  }

  /** The opening of one maze. Pegs are square, so the lanes have square ends. At stop 0 the wall
   *  comes up to the peg, which is the hard stop that leaves the faces flat. */
  function maze(rule, q) {
    const {m, pitch, lane} = q, h = lane / 2, at = k => [q.far - (k / m | 0) * pitch, q.near + k % m * pitch], list = [];
    for (let k = 0; k < m * m; k++) if (rule[k]) {
      const right = k + m < m * m && rule[k + m], up = k % m < m - 1 && rule[k + 1], full = right && up && rule[k + m + 1];
      const [x, y] = at(k), x1 = x - pitch, y1 = y + pitch;
      list.push(S.rect(x - h, y - h, x + h, y + h));
      if (right) list.push(S.rect(x1 - h, y - h, x + h, y + h));
      if (up) list.push(S.rect(x - h, y - h, x + h, y1 + h));
      if (full) list.push(S.rect(x1 - h, y - h, x + h, y1 + h));
    }
    const open = S.offset(S.offset(S.union(...list), 1.2), -1.2); // rounds the corners of the walls
    return S.intersection(open, S.rect(0, q.near - q.peg / 2 - .15, q.far + q.peg / 2 + .15, q.W));
  }

  function block(q) {
    const {W, F, edge: e} = q, deep = 3.7, a = F - 1.85, b = F - .05, corner = [[[e, 0], [W, 0], [W, W], [0, W], [0, e]]];
    const boxes = q.tongues.flatMap(([t0, t1]) => {
      const s0 = t0 - .2, s1 = t1 + .2;
      return [{region: S.rect(s0, a, s1, b), z0: W - deep, z1: W},        // for the x cover, in the top
        {region: S.rect(W - deep, s0, W + 1, s1), z0: a, z1: b},          // for the y cover, in the right side
        {region: S.rect(a, W - deep, b, W + 1), z0: s0, z1: s1}];         // for the z cover, in the back
    });
    return S.stack(carve(corner, 0, W, boxes, {c0: e, rim: S.rect(0, 0, 3 * W, 3 * W)}));
  }

  /** Printed with its outer face down, so y runs backwards and height counts from that face. */
  function cover(q) {
    const {S: top, W, F, T, roof, edge: e, glue: g, window: w} = q, flip = r => r.map(l => l.map(([x, y]) => [x, top - y]).reverse());
    const rim = flip(S.rect(0, 0, top, top)), base = {z0: 0, c0: e, rim};
    const plate = S.difference(S.union(S.rect(0, 0, top, W - g), S.rect(W + g, 0, top, W)), S.rect(w.x0, w.y0, w.x1, w.y1));
    // Notches for the spring of the bar, one for each stop.
    const d = q.reach + .1, half = .75, notch = Array.from({length: 6}, (_, u) => {
      const x = 3 + u * q.pitch;
      return [[[x - half - d - .3, F + .3], [x - half, F - d], [x + half, F - d], [x + half + d + .3, F + .3]]];
    });
    const guide = S.difference(S.rect(0, 0, top, F), ...notch);
    const tongue = q.tongues.map(([a, b]) => S.rect(a, F - 1.7, b, F - .2));
    // The far corner of the cube is shared by three covers that meet in mitres.
    const end = top - e / 2 - g / 2, flat = top - W - 1.7, slope = (x, y) => Math.min(flat, top - x - g, y - g); // y is flipped here
    const third = S.rect(W + g, W, end, end), line = [[top, 0], [top - flat - g, flat + g]];
    const rest = [[W - 1, flat + g], [top - flat - g, flat + g], [top - flat - g, top - W + 1]];
    return S.stack([
      {...base, region: flip(plate), z1: roof},
      {...base, region: flip(guide), z1: roof + T - .05},
      ...tongue.map(r => ({region: flip(r), z0: roof, z1: roof + T + 3.5})),
      {...base, region: flip(third), z1: slope},
    ], {creases: [line, rest, [[top - g - roof, -1], [top - g - roof, top - W + 1]]]}); // the last one is where the slope passes the roof
  }

  function bar(rule, q) {
    const {S: long, W, T, F, clear: c, peg} = q, y0 = F + c, y1 = W - c, high = T - 2 * c, mid = high / 2, s = .05;
    // A spring along the outer edge, with a tooth that drops into the notches of the cover.
    const r = q.reach, tooth = [[[3 - .6 - r, y0 + .2], [3 - .6, y0 - r], [3 + .6, y0 - r], [3 + .6 + r, y0 + .2]]];
    const slit = S.rect(-1, y0 + 1.25, 16, y0 + 2.35);
    const region = S.union(S.difference(S.rect(0, y0, long, y1), maze(rule, q), slit), tooth);
    const seat = {region: S.rect(q.near - peg / 2 - s, y1 - q.deep, q.near + peg / 2 + s, y1 + 1), z0: mid - peg / 2 - s, z1: mid + peg / 2 + s};
    return S.stack(carve(region, 0, high, [seat], {c0: .6, c1: .6, rim: S.rect(0, -200, long, 300)}));
  }

  /** Printed lying down, which makes it strong. */
  function peg(q) {
    const long = q.S - .6 - (q.W - q.clear - q.deep) - .1;
    return S.stack([{region: S.rect(0, 0, q.peg, long), z0: 0, z1: q.peg, c0: .6, c1: .6}]);
  }

  /** All ten parts, every one in the place of its x twin and with all bars at stop 0. */
  function parts(rules, m, {clear = .3, colors, dark} = {}) {
    const q = sizes({clear, m}), {W, S: top, T} = q, names = ["X", "Y", "Z"], roof = cover(q), pin = peg(q);
    const size = mesh => [0, 1, 2].map(i => mesh.v.reduce((a, p) => Math.max(a, p[i]), -1e9) - mesh.v.reduce((a, p) => Math.min(a, p[i]), 1e9));
    const pinLong = size(pin)[1], coverHigh = size(roof)[2], coverWide = size(roof)[1], tooth = q.reach;
    return {q, parts: [
      part("Block", block(q), dark, [W / 2, W / 2, W / 2]),
      ...names.map(n => part("Cover " + n, roof, dark, [top / 2, coverWide / 2, top - coverHigh / 2], 0, true)),
      ...names.map((n, k) => part("Bar " + n, bar(rules[k], q), colors[k], [top / 2, (q.F + clear - tooth + W - clear) / 2, W + T / 2])),
      ...names.map((n, k) => part("Peg " + n, pin, colors[k], [q.near, top - .6 - pinLong / 2, W + T / 2])),
    ]};
  }

  globalThis.FlushCubeMesh = {sizes, maze, block, cover, bar, peg, parts};
  if (typeof module === "object" && module.exports) module.exports = globalThis.FlushCubeMesh;
})();
