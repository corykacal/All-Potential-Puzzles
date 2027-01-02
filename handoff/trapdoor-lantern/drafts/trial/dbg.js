/* node trial.js OUTDIR [--clearance MM]
   A one-floor Gemfall lantern to print before the full one. Every working face is cut from the real parts by exact CSG, so the
   trial follows each change of the body. OUTDIR gets
     plate.stl   all six parts on one bed, ready to slice           print/   the same parts one by one, in bed pose
     stl/        the assembled pose, three motion files for shared/check.py and a scene for shared/render.mjs

   Real:       every face inside the real parts that a cutting region below keeps.
   Trial only: two T-shaped keys that hold the piece of ring (the full ring is a closed hoop and needs none), a lip that stops the
               marble in the channel, a low wall at the end of the floor, and the engraved dots.
   Frame as in ../cad: z = 0 is the floor the wheel stands on, the bar stands at bearing 0. */
"use strict";
const fs = require("fs"), path = require("path"), CAD = "/home/user/work/lantern/final/cad";
const { kit } = require(path.join(CAD, "build.js")), S = require(path.join(CAD, "solids.js")), { D, bearing, stl, rad } = S, { floorAt } = require(path.join(CAD, "housing.js"));

// One floor, one bar. The bar blocks the wheel at its lowest and highest stop and lets it pass in the middle. The marble starts at
// bearing 270, leaves at 330, and the ring latch sits between the two at 300. Only wheel 3 and bar 0 are used; the top of bar 0
// is moved down onto its foot, so its teeth are written for the top floor too.
const BOARD = { sites: [0, 2, 4], solid: [0, 0, 0, 1 << 5], teeth: [[5, 0, 0], [0, 0, 0], [0, 0, 0], [5, 0, 0]], pocket: [4, 4, 4, 4], exit: 5, top: 4 };
const LATCH = -60, START = bearing(BOARD.pocket[3]) - 360, EXIT = bearing(BOARD.exit) - 360;

// sizes that exist only in the trial
const T = {
  armH: 5.5,                       // how much of the roof is kept, measured from its underside
  hubR: 9.6, floorR: 20.5, holeWall: 1.3, deck: 1.4, // floor around the socket; it grows out of the hub at 45 degrees
  postW: 1.8, postIn: 1.8,       // walls around the bar slot
  rimIn: 33.6, rimOut: 38.8, rimTo: [-24, 42.5], latchW: 5, latchIn: 1.8,
  keyAt: [-18.3, 37], neckW: 3.2, headW: 6.4, neckD: 1.5, headD: 1.8, keyFit: 0.3,
  channelW: 0.8, channelH: 2, lipH: 3, lipR: 41.5,
  dotR: 0.9, dotD: 0.7,
};

// THE ONE PLACE WHERE THE CLEARANCE ENTERS. `clearance` is the gap per side between a bar's foot and its slot (D.endFit). If the body
// takes a clearance setting, it gets this number. If it does not, the same step is added here to the five gaps that move or go
// together, and put back afterwards. One dot is the drawn size, and every further 0.05 mm adds a dot.
const DRAWN = 0.3, CHOICES = [0.3, 0.35, 0.4], FITS = ["endFit", "stopFit", "hexFit", "ringFit", "snapFit"];
async function build(clearance) {
  if (/clearance/.test(kit.toString())) return kit(BOARD, { clearance });
  const old = FITS.map(k => D[k]), low = D.slotLow, pad = D.padTop, d = clearance - DRAWN;
  FITS.forEach((k, i) => { D[k] = old[i] + d; }); D.slotLow -= d; D.padTop -= d;
  try { return await kit(BOARD); } finally { FITS.forEach((k, i) => { D[k] = old[i]; }); D.slotLow = low; D.padTop = pad; }
}

async function trial({ clearance = DRAWN } = {}) {
  const dots = 1 + Math.round((clearance - DRAWN) / 0.05); if (!CHOICES.some(c => Math.abs(c - clearance) < 1e-6)) throw new Error("choose a clearance from " + CHOICES.join(", "));
  const real = await build(clearance), { K, P, F } = real, { M, rect, circle, ex, cyl, poly, band, many, lathe, soft } = K;
  const all = 400, zslab = (a, b) => ex(rect(-all, all, -all, all), a, b), turn = (m, a) => m.rotate([0, 0, a]);
  const drop = 3 * D.pitch, bot = -D.baseH, roofZ = D.roofZ - drop, armTop = roofZ + T.armH;
  const side = (pts, y0, y1) => ex(poly(pts), y0, y1).rotate([90, 0, 0]).translate([0, y0 + y1, 0]); // drawn in x and z, thick along y
  const front = (pts, x0, x1) => ex(poly(pts), x0, x1).rotate([90, 0, 90]);                            // drawn in y and z, thick along x

  // ---- base: hub with the hexagon socket, the post with the bar slot, the post with one latch pocket, the marble's channel
  const slotW = D.footW / 2 + clearance, pw = slotW + T.postW, px = D.barIn - 0.3 - T.postIn, r1 = D.ringIn - 0.3 - (clearance - DRAWN), lw = T.latchW, lx = r1 - D.latchBite - 0.35 - T.latchIn;
  const cone = (r, a0, a1) => lathe([[0, bot], [T.hubR, bot], [T.hubR, -T.deck - (r - T.hubR)], [r, -T.deck], [r, 0], [0, 0]]).intersect(ex(band(0.01, 60, a0, a1), bot - 1, 5));
  const e = D.exitHole + T.holeWall, holeEdge = D.exitR + e, grow = (y, s) => front([[0, bot], [s * y, bot], [s * 60, bot + 60 - y], [s * 60, 1], [0, 1]], 20, 60);
  const rim = (a0, a1) => ex(band(T.rimIn, T.rimOut, a0, a1), bot - 1, 1);
  const keep = many([
    cyl(T.hubR, bot, 0), cone(T.floorR, START - 27, EXIT), cone(holeEdge, EXIT - 36, EXIT + 34),
    ex(rect(px, 60, -pw, pw), bot, 1), rim(0, T.rimTo[1]).intersect(grow(pw, 1)), rim(T.rimTo[0], 0).intersect(grow(pw, -1)),
    side([[px + 1, 0], [holeEdge - 4, 0], [holeEdge - 4, -4], [px + 1, -4 - (px + 5 - holeEdge)]], -3, 3),
    turn(ex(rect(lx, 60, -lw, lw), bot, 1), LATCH), turn(side([[lx + 1, 0], [holeEdge - 5, 0], [holeEdge - 5, -4], [lx + 1, -4 - (lx + 6 - holeEdge)]], -1.3, 1.3), LATCH),
    turn(ex(rect(2, 60, -D.doorHalf - T.channelW, D.doorHalf + T.channelW), bot, D.floorIn + T.channelH).intersect(cyl(D.baseR, bot, 0)), EXIT),
    turn(ex(rect(lx, lx + 5, lw - 1, 11), bot, D.floorOut + 1), LATCH),
  ]);
  let base = P.base.intersect(keep);
  // trial only: the lip, the low wall, and the slots for the ring keys
  const sill = M.hull([turn(ex(rect(T.lipR, T.lipR + 2, -D.doorHalf - 0.5, D.doorHalf + 0.5), bot, D.floorOut + T.lipH), EXIT)]);
  const wall = turn(ex(rect(T.hubR - 0.5, T.floorR - 1.6, -0.8, 0.8), -1, D.cheekEnd - 0.6), START - 26);
  const key = (g, z0, z1) => { const n = T.neckW / 2 + g, h = T.headW / 2 + g, x = D.ringIn + 0.2, a = r1 - T.neckD + g, b = a - T.headD - 2 * g; return ex(rect(a - 0.01, x + (g ? 1 : 0), -n, n).add(rect(b, a, -h, h)), z0, z1); };
  base = base.add(sill).add(wall).subtract(many(T.keyAt.map(a => turn(key(T.keyFit + clearance - DRAWN, -D.ringH - 0.3, 1), a))));

  // ---- ring: one click tongue, one latch, and two keys in place of the rest of the hoop
  const ringCut = ex(band(20, 60, LATCH - (4.5 + 0.8), T.rimTo[1]), -D.ringH - 1, 1), ringOf = m => m.intersect(ringCut).add(many(T.keyAt.map(a => turn(key(0, -D.ringH, 0), a))));

  // ---- wheel: hub, click leaves, the marble hole with its basket, and the one raised part of the rim
  const at = START, hubCut = ex(circle(D.bore + D.hubT + 1.6).add(turn(rect(-T.hubR - 7.8, 6, -7.2, 7.2), at)), -1, D.pitch + 1);
  const holeCut = turn(ex(circle(D.holeR + D.basketT + 1, D.pocketR, 0), -1, D.pitch + 1), at), block = ex(band(0.01, 60, -60 - D.contact - 1, -60 + D.contact + 1), D.pitch - D.discT - 0.01, D.pitch + 1);
  const wheelCut = many([hubCut, holeCut, block]), wheelOf = m => m.intersect(wheelCut);

  // ---- bar: its foot and grooves, with the thumb pad and teeth of the top floor moved down onto them
  const join = 0.6, bar = P.bar0.intersect(zslab(-all, join)).add(P.bar0.translate([0, 0, -drop]).intersect(zslab(join, armTop + D.headUp)));

  // ---- arm: a slice of the roof with the hexagon hole and the upper bar guide. Keeps the order of assembly and the upper stop
  const gw = D.toothW / 2 + clearance + T.postW, arm = P.roof.translate([0, 0, -drop]).intersect(many([cyl(T.hubR, 0, armTop), ex(rect(0, D.gapR, -4.5, 4.5), 0, armTop), ex(rect(D.gapR - T.postW, D.barOut + 0.35 + T.postW, -gw, gw), 0, armTop)]));

  // ---- core: both ends of the real one, the middle taken out
  const lift = armTop - D.roofTop, coreOf = m => m.intersect(zslab(-all, armTop - 3)).add(m.translate([0, 0, lift]).intersect(zslab(armTop - 3, all)));

  const dot = (m, place) => { for (let k = 0; k < dots; k++) m = m.subtract(place(k)); return m; }, pit = (x, y, z) => cyl(T.dotR, z - T.dotD, z + 1).translate([x, y, 0]), ringDot = (r, a, z) => pit(r * Math.cos(rad(a)), r * Math.sin(rad(a)), z);
  const handleDot = k => turn(ex(circle(T.dotR), -D.handleUp - 1, -D.handleUp + T.dotD).rotate([90, 0, 0]).translate([D.handleEye + D.handleBar / 2, 0, armTop + 4 + 2.8 * k]), S.coreAt(BOARD));
  const whole = (m, name) => { const c = m.decompose().sort((p, q) => q.volume() - p.volume()); for (const q of c.slice(1)) if (q.volume() > 30) console.log(`${name}: a loose piece of ${q.volume().toFixed(0)} mm3 at ${JSON.stringify(q.boundingBox())}`); return c[0]; }; // cutting leaves crumbs
  const A = { base: dot(base, k => ringDot(35.6, 16 + 4.5 * k, 0)), wheel: dot(wheelOf(P.wheel3), k => ringDot(28.4, -62 + 6 * k, D.pitch)), bar: dot(bar, k => pit((D.barIn + D.barOut) / 2, 2.8 * (k - (dots - 1) / 2), armTop + D.headUp)),
    ring: dot(ringOf(P.ring), k => ringDot(41.2, 33.6 + 3.8 * k, 0)), arm: dot(arm, k => pit(13.5 + 2.8 * k, 0, armTop)), core: dot(coreOf(P.core), handleDot) };
  for (const n in A) A[n] = whole(A[n], n);
  const X = { wheel_flex: wheelOf(F.wheel3_flex), ring_flex: ringOf(F.ring_flex), core_flex: coreOf(F.core_flex) };
  const gem = M.sphere(D.gemR, 96).translate([D.pocketR, 0, D.gemR + 0.02]).rotate([0, 0, START]);
  const down = m => { const b = m.boundingBox(); return m.translate([0, 0, -b.min[2]]); };
  const B = { base: down(A.base), wheel: down(A.wheel.rotate([180, 0, 0])), bar: down(A.bar.rotate([0, 90, 0])), ring: down(A.ring), arm: down(A.arm.rotate([180, 0, 0])), core: down(A.core.rotate([0, 0, -S.coreAt(BOARD)]).rotate([90, 0, 0]).rotate([0, 0, 90])) };
  // one bed: three parts behind, three flat ones in front
  const spot = {}; let x = 0, y = 0; const put = (n, x0, y0) => { const b = B[n].boundingBox(); spot[n] = [x0 - b.min[0], y0 - b.min[1], 0]; return [x0 + b.max[0] - b.min[0] + 6, y0 + b.max[1] - b.min[1] + 6]; };
  for (const n of ["base", "ring", "wheel"]) { const q = put(n, x, 0); x = q[0]; y = Math.max(y, q[1]); }
  const c = put("core", 0, y); put("arm", c[0], y); put("bar", 0, c[1]);
  return { K, A, X, B, gem, real, clearance, dots, plate: many(Object.keys(B).map(n => B[n].translate(spot[n]))) };
}

// ---- motion files for shared/check.py
function plans() {
  const names = ["base", "wheel", "bar", "ring", "arm", "core", "gem"], flat = D.pocketR, slope = Math.atan((D.floorIn - D.floorOut) / (D.gemRestR - D.exitR));
  const seat = r => floorAt(r) + D.gemR / Math.cos(slope) + 0.05, over = seat(D.pocketR), lipTop = D.floorOut + T.lipH, rest = T.lipR - 0.1 - Math.sqrt(D.gemR ** 2 - (seat(T.lipR - 6) - lipTop) ** 2);
  const gem = (turn, r = flat, z = D.gemR + 0.02) => { const a = rad(START + turn); return { rz: turn, t: [(r - flat) * Math.cos(a), (r - flat) * Math.sin(a), z - D.gemR - 0.02] }; };
  const pose = (w, b, g) => ({ wheel: { rz: w }, bar: { t: [0, 0, D.step * b] }, gem: g });
  const states = [["blocked", pose(0, 0, gem(0))], ["free", pose(0, 1, gem(0))], ["blocked above", pose(0, 2, gem(0))], ["dropped", pose(60, 1, gem(60, D.pocketR, over))], ["won", pose(60, 1, gem(60, rest, seat(rest)))]].map(([label, poses]) => ({ label, poses }));
  const files = flex => Object.fromEntries(names.map(n => [n, n + (flex && /wheel|ring|core/.test(n) ? "_flex" : "") + ".stl"])), P = Object.fromEntries(states.map(s => [s.label, s.poses])), edit = (from, more) => ({ ...P[from], ...more });
  const touch = [["wheel", "base"], ["wheel", "arm"], ["wheel", "core"], ["bar", "ring"], ...names.slice(0, -1).map(n => ["gem", n])];
  const block = (label, from, more, by) => ({ label, from, to: edit(from, more), by }), lift = (b, z) => ({ bar: { t: [0, 0, D.step * b + z] } });
  const out = [Math.cos(rad(-9)), Math.sin(rad(-9))];
  return {
    rest: { parts: files(false), states, allow_contact: touch, must_collide: [
      block("bar click, lowest stop, up", "blocked", lift(0, 1.5), ["bar", "ring"]), block("bar click, middle, up", "free", lift(1, 1.5), ["bar", "ring"]), block("bar click, middle, down", "free", lift(1, -1.5), ["bar", "ring"]), block("bar click, highest stop, down", "blocked above", lift(2, -1.5), ["bar", "ring"]),
      block("wheel click, one way", "won", { wheel: { rz: 90 } }, ["wheel", "core"]), block("wheel click, other way", "won", { wheel: { rz: 30 } }, ["wheel", "core"]),
      block("core is caught", "won", { core: { t: [0, 0, 3] }, wheel: { rz: 60 } }, ["core", "base"]), block("ring is latched", "won", { ring: { t: [0, 0, 3] } }, ["ring", "base"]), block("keys hold the ring", "won", { ring: { t: [3 * out[0], 3 * out[1], 0] } }, ["ring", "base"]) ] },
    moves: { parts: files(true), states, allow_contact: touch, sweeps: [
      { label: "bar up one click", from: "blocked", to: "free" }, { label: "bar up two clicks", from: "free", to: "blocked above" }, { label: "turn the floor", from: "free", to: pose(60, 1, gem(60)) },
      { label: "marble drops", from: pose(60, 1, gem(60)), to: "dropped" }, { label: "marble rolls to the lip", from: "dropped", to: "won" }, { label: "empty floor, full turn", from: "won", to: pose(420, 1, P.won.gem) } ], must_collide: [
      block("lowest stop blocks the floor", "blocked", { wheel: { rz: 30 } }, ["wheel", "bar"]), block("highest stop blocks the floor", "blocked above", { wheel: { rz: 30 } }, ["wheel", "bar"]),
      block("floor blocks the bar, up", "won", lift(1, D.step / 2), ["bar", "wheel"]), block("floor blocks the bar, down", "won", lift(1, -D.step / 2), ["bar", "wheel"]),
      block("bottom stop", "blocked", lift(0, -3), ["bar", "base"]), block("top stop", "blocked above", lift(2, 3), ["bar", "arm"]),
      block("marble is held beside the hole", "free", { gem: gem(0, flat, D.gemR - 4) }, ["gem", "base"]), block("marble stops at the low wall", "free", { wheel: { rz: -30 }, gem: gem(-30) }, ["gem", "base"]) ] },
    build: { parts: files(true), states: [states[0]], allow_contact: touch, assembly: [["wheel", [0, 0, -1], 90], ["bar", [-1, 0, 0], 40], ["ring", [0, 0, -1], 70], ["arm", [0, 0, -1], 70], ["core", [0, 0, -1], 120], ["gem", [0, 0, -1], 60]].map(([part, direction, distance]) => ({ part, direction, distance })) },
  };
}

// colours follow the ones of the full lantern
function scene() {
  const src = fs.readFileSync(path.join(CAD, "scene.js"), "utf8"), paint = n => (new RegExp(`\\b${n}: *"(#[0-9a-f]{6})"`, "i").exec(src) || [0, "#8fa0ad"])[1], R = plans().rest.states, P = k => R[k].poses;
  const parts = Object.fromEntries(Object.entries({ base: "base", wheel: "wheel", bar: "bar", ring: "ring", arm: "roof", core: "core", gem: "gem" }).map(([n, k]) => [n, { color: paint(k), roughness: n === "gem" ? 0.25 : 0.62, metalness: 0, clearcoat: 0 }]));
  const camera = { azimuth: 58, elevation: 27 }, apart = { wheel: { t: [0, 0, 24] }, bar: { t: [30, 0, 8] }, ring: { t: [14, -6, 12] }, arm: { t: [0, 0, 56] }, core: { t: [0, 0, 118] }, gem: { t: [0, 0, 74] } };
  return { dir: ".", motion: "rest.json", parts, size: [1000, 1000], samples: 64, exposure: 1.12, background: ["#f6f3ea", "#d7dde2"], shots: [{ name: "start", state: P(0), camera }, { name: "won", state: P(4), camera }, { name: "parts", state: apart, size: [1000, 1400], camera: { azimuth: 58, elevation: 20 } }] };
}
module.exports = { trial, plans, BOARD, T, CHOICES };

if (require.main === module) (async () => {
  const args = process.argv.slice(2), i = args.indexOf("--clearance"), clearance = i < 0 ? undefined : +args.splice(i, 2)[1], out = args[0];
  if (!out) { console.error("node trial.js OUTDIR [--clearance " + CHOICES.join("|") + "]"); process.exit(2); }
  const { A, X, B, gem, plate, dots, clearance: c } = await trial({ clearance }), save = (d, n, m) => fs.writeFileSync(path.join(out, d, n + ".stl"), stl(m)), size = m => { const b = m.boundingBox(); return b.max.map((v, k) => (v - b.min[k]).toFixed(1)).join(" x "); };
  for (const d of ["stl", "print"]) fs.mkdirSync(path.join(out, d), { recursive: true });
  for (const [n, m] of [...Object.entries(A), ...Object.entries(X), ["gem", gem]]) save("stl", n, m);
  for (const [n, m] of Object.entries(B)) { save("print", n, m); console.log(n.padEnd(6), (m.volume() / 1000).toFixed(2).padStart(6), "cm3", size(m)); }
  save(".", "plate", plate); console.log(`plate  ${(plate.volume() / 1000).toFixed(2).padStart(6)} cm3 ${size(plate)}, clearance ${c} mm, ${dots} dot${dots > 1 ? "s" : ""}`);
  const files = plans(); for (const n in files) fs.writeFileSync(path.join(out, "stl", n + ".json"), JSON.stringify(files[n]));
  fs.writeFileSync(path.join(out, "stl", "scene.json"), JSON.stringify(scene()));
})();
