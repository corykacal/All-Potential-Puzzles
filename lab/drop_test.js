// Drop test: can the start of a puzzle be put together from loose, grey, nameless parts?
//
//   node lab/drop_test.js FOLDER [seed] [--level N --size N --set name=value]
//     --shuffle 7        another heap of the same parts
//     --out FILE.png     draw the heap. The answer goes to FILE.txt next to it
//     --board "..A/o.A>" for Landslide: this box, one row after the other, in place of a search
//
// By computing. Every part is put back in all 24 square ways, in its own place and in the place
// of every other part of about the same size. A wrong way is
//   stopped  plastic is in the way
//   forced   less than .35 mm is in the way, so a firm push may do it
//   harmless it goes in, and the known solution still runs without a touch
//   FAILURE  it goes in, and the known solution runs into plastic
// Then come mistakes that only the rule can judge, such as a maze turned over. The puzzle's own
// solver says whether that is another level, or FAILURE: a puzzle that cannot be solved, and
// nothing tells the player. See judges below.
//
// By looking. One picture shows all parts in one grey, each lying as it can come to rest: on a
// face of its hull, with its centre of mass above that face. Faces that fill more of the view
// from the centre of mass come up more often. (Exact odds: Baktash and others, "Putting Rigid
// Bodies to Rest", https://hbaktash.github.io/files/rolling_dragons_paper.pdf)
//
// What this cannot tell: whether a part goes in at an angle between the 24, whether the way in
// is free for a wrong part that fits once it is there, and what a person sees. Print it for that.
// Still missing: a first run on real puzzles.
"use strict";
const fs = require("node:fs");
const {load, rigOf, motion, arguments: read} = require("./engine/load.js");
const {picture, move} = require("./engine/look.js");
const C = globalThis.PuzzleCheck, range = n => Array.from({length: n}, (_, i) => i);

// ---- Small geometry ---------------------------------------------------------
const sub = (a, b) => a.map((x, i) => x - b[i]), dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
const unit = a => { const l = Math.hypot(...a); return a.map(x => x / l); };
const turn = (m, p) => m.map(r => dot(r, p));
const box = v => {
  const lo = [1 / 0, 1 / 0, 1 / 0], hi = [-1 / 0, -1 / 0, -1 / 0];
  for (const p of v) for (let i = 0; i < 3; i++) { if (p[i] < lo[i]) lo[i] = p[i]; if (p[i] > hi[i]) hi[i] = p[i]; }
  return {lo, hi, size: sub(hi, lo), mid: lo.map((x, i) => (x + hi[i]) / 2)};
};
/** The 24 ways to turn a box on to itself. The first one leaves it alone. */
const turns = [];
for (const p of [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]) for (let s = 0; s < 8; s++) {
  const m = range(3).map(i => range(3).map(j => p[i] === j ? (s >> i & 1 ? -1 : 1) : 0));
  if (dot(m[0], cross(m[1], m[2])) === 1) turns.push(m);
}
/** What a turn is called at the table. */
function called(m) {
  if (m[2][2] === 1) return ["as it is", "a quarter turn left", "half a turn", "a quarter turn right"][m[0][0] === 1 ? 0 : m[1][0] === 1 ? 1 : m[0][0] === -1 ? 2 : 3];
  if (m[2][2] === -1) return "upside down" + (m[0][0] === 1 ? ", over front to back" : m[1][1] === 1 ? ", over end for end" : ", and a quarter turn");
  return "on its side";
}
function mass({v, f}) { // volume and centre of mass
  let volume = 0; const c = [0, 0, 0];
  for (const t of f) { const [a, b, d] = t.map(i => v[i]), w = dot(a, cross(b, d)) / 6; volume += w; for (let i = 0; i < 3; i++) c[i] += w * (a[i] + b[i] + d[i]) / 4; }
  return {volume, c: c.map(x => x / volume)};
}
/** True when every corner of v, turned by m and then shifted by t, lies on a corner of w. */
function same(v, m, t, w, tol = .06) {
  if (v.length !== w.length) return false;
  const cell = .5, key = p => p.map(x => Math.round(x / cell)).join(), map = new Map();
  for (const p of w) { const k = key(p); (map.get(k) || map.set(k, []).get(k)).push(p); }
  const steps = [0, -1, 1];
  return v.every(p => {
    const q = turn(m, p).map((x, i) => x + t[i]), c = q.map(x => Math.round(x / cell));
    for (const a of steps) for (const b of steps) for (const d of steps)
      if ((map.get([c[0] + a, c[1] + b, c[2] + d].join()) || []).some(r => Math.hypot(...sub(r, q)) < tol)) return true;
    return false;
  });
}

// ---- How a part lies --------------------------------------------------------
/** The faces of the hull as {n, d, points}, flat ones joined. A hair of fixed noise keeps it simple. */
function hull(points) {
  const dice = PuzzleLab.random(5), seen = new Set(), v = [];
  for (const p of points) { const k = p.map(x => x.toFixed(2)).join(); if (!seen.has(k)) { seen.add(k); v.push(p.map(x => x + (dice(2001) - 1000) * 1e-7)); } }
  const far = (list, f) => list.reduce((a, b) => f(b) > f(a) ? b : a), all = [...v.keys()];
  const a = far(all, i => -v[i][0]), b = far(all, i => Math.hypot(...sub(v[i], v[a])));
  const c = far(all, i => Math.hypot(...cross(sub(v[i], v[a]), sub(v[b], v[a])))), n0 = cross(sub(v[b], v[a]), sub(v[c], v[a]));
  const d = far(all, i => Math.abs(dot(n0, sub(v[i], v[a])))), inner = range(3).map(k => (v[a][k] + v[b][k] + v[c][k] + v[d][k]) / 4);
  const face = (i, j, k) => {
    let n = cross(sub(v[j], v[i]), sub(v[k], v[i])), t = [i, j, k];
    if (dot(n, sub(inner, v[i])) > 0) { n = n.map(x => -x); t = [i, k, j]; }
    return {t, n, d: dot(n, v[i])};
  };
  let faces = [face(a, b, c), face(a, b, d), face(a, c, d), face(b, c, d)];
  for (const i of all) {
    const lit = faces.filter(f => dot(f.n, v[i]) > f.d + 1e-12); if (!lit.length) continue;
    const edge = new Set(lit.flatMap(({t}) => range(3).map(k => t[k] + "," + t[(k + 1) % 3]))), gone = new Set(lit);
    faces = faces.filter(f => !gone.has(f));
    for (const e of edge) { const [p, q] = e.split(",").map(Number); if (!edge.has(q + "," + p)) faces.push(face(p, q, i)); }
  }
  const flat = [];
  for (const f of faces) {
    const l = Math.hypot(...f.n); if (l < 1e-5) continue;
    const n = f.n.map(x => x / l), d = f.d / l;
    const g = flat.find(g => dot(g.n, n) > .99995 && Math.abs(g.d - d) < .1);
    if (!g) flat.push({n, d, tri: [f.t.map(i => v[i])], area: l}); else { g.tri.push(f.t.map(i => v[i])); if (l > g.area) Object.assign(g, {n, d, area: l}); }
  }
  return flat;
}
/** Every way a part can rest on a table: {down, share}. share is the face's part of the view. */
function rests(part) {
  const {c} = mass(part), out = [];
  for (const {n, d, tri} of hull(part.v)) {
    const foot = c.map((x, i) => x + (d - dot(n, c)) * n[i]);
    // Inside the face, and not within half a millimetre of its rim.
    const inside = tri.some(([p, q, r]) => [[p, q], [q, r], [r, p]].every(([a, b]) => dot(cross(sub(b, a), sub(foot, a)), n) > -1e-3 * Math.hypot(...sub(b, a))));
    const width = Math.min(...range(12).map(k => { // room around the foot in twelve directions
      const u = unit(Math.abs(n[2]) < .9 ? cross(n, [0, 0, 1]) : cross(n, [1, 0, 0])), w = cross(n, u), g = u.map((x, i) => x * Math.cos(k * Math.PI / 6) + w[i] * Math.sin(k * Math.PI / 6));
      return Math.max(...tri.flat().map(p => dot(sub(p, foot), g)));
    }));
    if (!inside || width < .5) continue;
    let share = 0;
    for (const t of tri) {
      const [p, q, r] = t.map(x => unit(sub(x, c)));
      share += 2 * Math.atan2(Math.abs(dot(p, cross(q, r))), 1 + dot(p, q) + dot(q, r) + dot(r, p));
    }
    out.push({down: n, share: share / (4 * Math.PI)});
  }
  return out.sort((a, b) => b.share - a.share);
}

// ---- Which parts are alike --------------------------------------------------
/** Groups of parts with one shape, after any of the 24 turns. Mirror images stay apart. */
function groups(solids) {
  const list = [];
  for (const p of solids) {
    const b = box(p.v), g = list.find(({p: q}) => {
      const a = box(q.v);
      return turns.some(m => { const s = turn(m, b.size).map(Math.abs); return s.every((x, i) => Math.abs(x - a.size[i]) < .1) && same(p.v, m, sub(a.mid, turn(m, b.mid)), q.v); });
    });
    if (g) g.names.push(p.name); else list.push({p, names: [p.name]});
  }
  return list.map(g => g.names);
}

// ---- Putting parts in wrong -------------------------------------------------
const star = (a, b) => a.endsWith("*") ? b.startsWith(a.slice(0, -1)) : a === b;
const tight = (press, a, b) => Object.keys(press || {}).some(k => { const [p, q] = k.split("|"); return star(p, a) && star(q, b) || star(p, b) && star(q, a); });

/** Runs the known solution with the given solids. Returns the first touch, or null. */
function replay(solids, rig, before) {
  let s = rig.start, now = {...rig.pose(s)};
  for (const id of rig.solution) {
    const m = rig.moves(s).find(m => m.id === id); if (!m) throw Error("The solution names a move that does not exist: " + id);
    for (const leg of m.path) {
      const names = Object.keys(leg), last = now; now = {...now, ...leg};
      for (const p of solids.filter(p => names.includes(p.name) && leg[p.name] && last[p.name] !== false)) {
        let list; try { list = C.path(p, [last[p.name] || {}, leg[p.name]], 2); } catch { list = [leg[p.name]]; }
        for (const q of solids) if (q !== p && now[q.name] !== false && !tight(rig.press, p.name, q.name) && !before.has(p.name + "|" + q.name)) {
          const along = names.includes(q.name); // parts that move together are compared at the end of the leg
          const hit = C.sweep(q, p, (along ? [leg[p.name]] : list).map(x => [now[q.name] || null, x]), {tol: .1});
          if (hit) return id + ": " + p.name + " meets " + q.name;
        }
      }
    }
    now = {...now, ...rig.pose(m.to)}; s = m.to;
  }
  return null;
}

/** Every wrong way that is more than air: [{what, verdict, why}]. */
function wrongs(solids, rig) {
  const pose = rig.pose(rig.start) || {}, here = solids.filter(p => pose[p.name] !== false).map(p => move(p, pose[p.name]));
  const out = [], b = new Map(here.map(p => [p.name, box(p.v)])), fixed = here.reduce((a, p) => b.get(p.name).size.reduce((x, y) => x * y) > b.get(a.name).size.reduce((x, y) => x * y) ? p : a);
  const middle = b.get(fixed.name).mid, alike = groups(here), before = new Set();
  for (const p of here) for (const q of here) if (p !== q && C.overlap(p, q, null, {tol: .1})) before.add(p.name + "|" + q.name);
  // A part that touches nothing at the start lies on the table. It has no place to be wrong in.
  const loose = new Set(here.filter(p => here.every(q => p === q || sub(b.get(p.name).lo, b.get(q.name).hi).some(x => x > 2) || sub(b.get(q.name).lo, b.get(p.name).hi).some(x => x > 2))).map(p => p.name));
  const put = (p, m, c) => ({...p, v: p.v.map(x => turn(m, sub(x, b.get(p.name).mid)).map((y, i) => y + c[i]))});
  const stop = (p, others, tol) => others.find(q => q.name !== p.name && !tight(rig.press, p.name, q.name) && C.overlap(p, q, null, {tol}));
  const judge = (what, changed) => {
    const names = changed.map(p => p.name), rest = here.filter(p => !names.includes(p.name)), all = [...rest, ...changed];
    for (const p of changed) { const hit = stop(p, all, .35); if (hit) { out.push({what, verdict: "stopped", why: "by " + hit.name}); return; } }
    for (const p of changed) { const hit = stop(p, all, .1); if (hit) { out.push({what, verdict: "forced", why: "only a little of " + hit.name + " is in the way"}); return; } }
    // The rig moves parts from where they were made, so take the start pose out again.
    const home = all.map(p => { const k = pose[p.name]; if (!k || !Object.keys(k).length) return p; const o = solids.find(s => s.name === p.name), {m, t} = motion(k); return {...o, v: p.v.map(x => { const y = sub(x, t); return range(3).map(i => m[i] * y[0] + m[3 + i] * y[1] + m[6 + i] * y[2]); })}; });
    const hit = replay(home, rig, before);
    out.push(hit ? {what, verdict: "FAILURE", why: "it goes in, and then the solution stops at " + hit} : {what, verdict: "harmless", why: "the solution still runs"});
  };
  for (const p of here) if (!loose.has(p.name) && p !== fixed) {
    const a = b.get(p.name), done = [];
    for (const m of turns.slice(1)) {
      if (turn(m, a.size).some((x, i) => Math.abs(Math.abs(x) - a.size[i]) > .8)) continue;
      // Turned on the spot, and carried round to the other side of the box.
      const across = turn(m, sub(a.mid, middle)).map((x, i) => x + middle[i]); across[2] = a.mid[2];
      for (const [c, where] of [[a.mid, ""], [across, ", on the other side"]]) {
        if (done.some(d => d.m === m && Math.hypot(...sub(d.c, c)) < .3)) continue;
        done.push({m, c});
        if (here.some(q => alike.find(g => g.includes(p.name)).includes(q.name) && same(p.v, m, sub(c, turn(m, a.mid)), q.v))) continue; // nobody can tell
        judge(p.name + " " + called(m) + where, [put(p, m, c)]);
      }
    }
  }
  // Two different parts that trade places.
  here.forEach((p, i) => here.slice(i + 1).forEach(q => {
    if (p === fixed || q === fixed || loose.has(p.name) || loose.has(q.name) || alike.some(g => g.includes(p.name) && g.includes(q.name))) return;
    const ways = (p, q) => turns.filter(m => turn(m, b.get(p.name).size).every((x, i) => Math.abs(Math.abs(x) - b.get(q.name).size[i]) < .8)).map(m => put(p, m, b.get(q.name).mid));
    const clear = (x, tol) => !stop(x, here.filter(r => r !== p && r !== q), tol), A = ways(p, q), B = ways(q, p);
    if (!A.length || !B.length) return;
    const x = A.find(x => clear(x, .35)) || A[0], y = B.find(y => clear(y, .35)) || B[0];
    judge(p.name + " and " + q.name + " trade places", [x, y]);
  }));
  return {alike, loose: [...loose], list: out};
}

// ---- Mistakes that the rule has to judge ------------------------------------
// Each judge gets the generated puzzle and lists wrong starts as {what, depth}. depth is the
// length of the shortest solution after the mistake, null when there is none, and "stopped"
// when the parts cannot stand like that at all.
const judges = {
  drawers(result) {
    const R = globalThis.CrossedRules, {kit: seed, pose, gem, start} = result.layout, kit = require("./flush-drawers/kits-drawers.json").find(k => k.seed === seed), out = [];
    const ways = ["as printed", "turned over front to back", "turned over end for end", "half a turn flat"];
    const ask = (what, k, l) => {
      // A bar that goes in from the left is shut at its other end, so its own shut stop may change.
      const shut = l.pose.map(p => p > 1 ? k.m - 1 : 0), d = R.design(k, {...l, start: [...(kit.levels[0].start ? shut : kit.home.slice(0, k.nx)), ...kit.home.slice(k.nx)]}), g = R.space(d);
      const s = g.ok[R.code(g, d.start)] ? R.solve(d) : 0;
      out.push({what, depth: s ? s.path ? s.path.length : null : "stopped"});
    };
    const l = {pose, gem, start};
    const bar = result.parts.filter(p => / bar$/.test(p.name)).map(p => p.name), box = result.parts.filter(p => / drawer$/.test(p.name)).map(p => p.name);
    pose.forEach((p, i) => { for (let w = 0; w < 4; w++) if (w !== p) ask(bar[i] + " " + ways[w] + " instead of " + ways[p], kit, {...l, pose: pose.map((x, j) => j === i ? w : x)}); });
    for (let i = 0; i < kit.nx; i++) for (let j = i + 1; j < kit.nx; j++) {
      const swap = a => a.map((x, k) => a[k === i ? j : k === j ? i : k]);
      ask(bar[i] + " and " + bar[j] + " trade places", {...kit, bars: swap(kit.bars)}, {...l, pose: swap(pose)});
    }
    for (let g = 0; g < kit.ny; g++) if (g !== gem) ask("The gem in the " + box[g].toLowerCase(), kit, {...l, gem: g});
    return out;
  },
  landslide(result) {
    const R = globalThis.Landslide, board = result.layout.board || R.parse(result.layout.rows.map((r, y) => r)), out = [], {w, h} = board;
    const ask = (what, d) => {
      let g; try { g = R.graph(d); } catch { return out.push({what, depth: "stopped"}); }
      const word = R.solve(d, g); out.push({what, depth: word === null ? null : word.length});
    };
    board.bars.forEach((p, i) => { for (const e of [-1, 1]) for (const k of ["x", "y"]) {
      const q = {...p, [k]: p[k] + e}, [dx, dy] = p.axis === "x" ? [p.n, 1] : [1, p.n];
      if (q.x >= 0 && q.y >= 0 && q.x + dx <= w && q.y + dy <= h) ask("Bar " + (i + 1) + " one cell " + (k === "x" ? e < 0 ? "left" : "right" : e < 0 ? "back" : "front"), {...board, bars: board.bars.map((b, j) => j === i ? q : b)});
    } });
    // The whole picture laid in turned or as in a mirror. The box itself stays.
    const all = {"The picture read upside down": (x, y) => [w - 1 - x, h - 1 - y], "The picture read in a mirror": (x, y) => [w - 1 - x, y], "The picture read back to front": (x, y) => [x, h - 1 - y],
      "The picture read a quarter turn left": (x, y) => [y, w - 1 - x], "The picture read a quarter turn right": (x, y) => [h - 1 - y, x]};
    for (const [what, f] of Object.entries(all)) ask(what, {...board, coin: f(...board.coin), bars: board.bars.map(p => {
      const a = f(p.x, p.y), b = p.axis === "x" ? f(p.x + p.n - 1, p.y) : f(p.x, p.y + p.n - 1);
      return {axis: a[1] === b[1] ? "x" : "y", x: Math.min(a[0], b[0]), y: Math.min(a[1], b[1]), n: p.n};
    })});
    return out;
  },
  loom(result) {
    const R = globalThis.LoomRules, {map, rods} = result.layout, out = [], places = 7;
    const ask = (what, l) => { const p = R.solve(R.weave(l)); out.push({what, depth: p && p.length}); };
    const back = map.slice().reverse().map(r => [...r].reverse().join("")), card = result.parts.find(p => p.name === "Card"), frame = C.world(result.parts.find(p => p.name === "Frame"));
    // Push the turned card into the empty frame and see whether the plastic stops it.
    const solid = C.world(card), c = box(solid.v).mid, way = {rotate: Math.PI, pivot: c}, hit = C.sweep(frame, solid, range(40).map(k => ({...way, dx: -2 * k})), {tol: .1});
    if (hit) out.push({what: "The card back to front", depth: "stopped"}); else ask("The card back to front", {map: back, rods});
    for (let set = 1; set < 1 << places; set++) {
      const at = range(places).filter(k => set >> k & 1), other = at.map(k => k - at[0]);
      if (at.length === rods.length && at[0] === 0 && String(other) !== String(rods)) ask("Rods in holes " + at.map(k => k + 1).join(", "), {map, rods: other});
    }
    return out;
  }
};
// Mistakes whose known solution no longer runs, where the judge has asked for any solution at all.
const covered = {drawers: / bar (half|upside|and \w+ bar)/, loom: /^Card half a turn/};

// ---- The heap ---------------------------------------------------------------
/** All parts in one grey, each in a random pose in which it can rest, in rows on a table. */
function heap(solids, seed) {
  const dice = PuzzleLab.random(seed), grey = "#9aa0a6", list = solids.slice();
  for (let i = list.length - 1; i > 0; i--) { const j = dice(i + 1); [list[i], list[j]] = [list[j], list[i]]; }
  const lying = list.map(p => {
    const all = rests(p); if (!all.length) throw Error(p.name + " cannot lie on a table");
    let r = dice(1e6) / 1e6 * all.reduce((n, a) => n + a.share, 0), k = 0; while (k < all.length - 1 && (r -= all[k].share) > 0) k++;
    const down = all[k].down, z = down.map(x => -x), u = unit(Math.abs(z[0]) < .7 ? cross(z, [1, 0, 0]) : cross(z, [0, 1, 0])), w = cross(z, u), a = dice(360) * Math.PI / 180;
    const m = [u.map((x, i) => x * Math.cos(a) - w[i] * Math.sin(a)), u.map((x, i) => x * Math.sin(a) + w[i] * Math.cos(a)), z], v = p.v.map(x => turn(m, x));
    return {name: p.name, v, f: p.f, color: grey, rest: k + 1, of: all.length, flip: box(v)};
  });
  const wide = 1.35 * Math.sqrt(lying.reduce((n, p) => n + (p.flip.size[0] + 8) * (p.flip.size[1] + 8), 0));
  let x = 0, y = 0, deep = 0, row = 1, place = 0;
  const parts = [], answer = [];
  for (const p of lying) {
    const {lo, size} = p.flip;
    if (x && x + size[0] > wide) { x = 0; y -= deep + 8; deep = 0; row++; place = 0; }
    parts.push({name: "", color: grey, f: p.f, v: p.v.map(q => [q[0] - lo[0] + x, q[1] - lo[1] + y - size[1], q[2] - lo[2]])});
    answer.push("row " + row + ", number " + ++place + ": " + p.name + ", way " + p.rest + " of " + p.of + " to lie");
    x += size[0] + 8; deep = Math.max(deep, size[1]);
  }
  return {parts, answer};
}

// ---- All of it --------------------------------------------------------------
/** Landslide boxes come from a long search. This opens one that is given by its picture. */
function boxOf(folder, rows) {
  if (!globalThis.LandslideMesh) { require("./landslide/landslide-mesh.js"); require("./landslide/landslide.js"); }
  const R = globalThis.Landslide, board = R.parse(rows), rigFor = require("./landslide/landslide.js"), count = {x: 0, y: 0};
  const names = board.bars.map(p => (p.axis === "x" ? "Blue " : "Green ") + ++count[p.axis]), word = R.solve(board);
  if (!word) throw Error("This box has no solution");
  return {id: "landslide", result: {layout: {rows, board}, parts: globalThis.LandslideMesh.parts({board, pitch: 33.5, clearance: .35, names}), rig: rigFor(board, names, 33.5, .35, word), startText: "", winText: ""}};
}
function test({id, result}, judge = judges[id]) {
  const rig = rigOf(result); if (!rig) throw Error("This puzzle has no rig");
  const solids = result.parts.map(C.world), found = wrongs(solids, rig);
  const rule = (judge ? judge(result) : []).map(({what, depth}) => depth === "stopped" ? {what, verdict: "stopped", why: "by another part"}
    : depth === null ? {what, verdict: "FAILURE", why: "it goes in and has no solution"} : {what, verdict: "other", why: "another level, " + depth + " moves"});
  const list = found.list.filter(x => !(judge && x.verdict === "FAILURE" && covered[id]?.test(x.what)));
  return {...found, list, rule, judged: !!judge, failures: [...list, ...rule].filter(x => x.verdict === "FAILURE")};
}
module.exports = {test, judges, heap, rests, groups, wrongs, replay, turns, boxOf, mass};

if (require.main === module) {
  const {folder, seed, level, size, set, opt} = read(process.argv.slice(2));
  const puzzle = opt.board ? boxOf(folder, opt.board.split("/")) : load(folder, {seed, level, size, set});
  const solids = puzzle.result.parts.map(C.world);
  if (opt.out) {
    const {parts, answer} = heap(solids, +(opt.shuffle ?? 1));
    fs.writeFileSync(opt.out, picture([{parts}], {tilt: 52, yaw: 0, width: +(opt.width || 1300)}));
    fs.writeFileSync(opt.out.replace(/\.png$/, "") + ".txt", answer.join("\n") + "\n\nStart: " + puzzle.result.startText + "\nWin: " + puzzle.result.winText + "\n");
    console.log("The heap is drawn. Look at it before you read the answer.");
  }
  if (!+opt.look) {
    const r = test(puzzle), all = [...r.list, ...r.rule];
    console.log("Alike: " + (r.alike.filter(g => g.length > 1).map(g => g.join(" = ")).join("; ") || "no two parts"));
    console.log("On the table at the start: " + (r.loose.join(", ") || "nothing"));
    for (const v of ["FAILURE", "forced", "harmless", "other", "stopped"]) { const list = all.filter(x => x.verdict === v); console.log("\n" + v + " " + list.length); for (const x of +opt.all || v !== "stopped" ? list : []) console.log("  " + x.what + ": " + x.why); }
    if (!r.judged) console.log("\nNo judge knows the rule of this puzzle, so only the plastic was asked.");
    process.exitCode = r.failures.length ? 1 : 0;
  }
}
