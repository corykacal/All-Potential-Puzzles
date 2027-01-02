/* The lantern on its table: drawing, dragging and animation. Lengths in mm, lantern frame as in the CAD (z up). */
const $ = id => document.getElementById(id), { D } = MESH, mod = G.mod, rad = a => a * Math.PI / 180;
const LEVELS = ["Easy", "Medium", "Hard", "Expert"], STOP = .25, NEAR = .1; // a tooth meets a block a quarter click past a free stop
const calm = matchMedia("(prefers-reduced-motion: reduce)"), dark = matchMedia("(prefers-color-scheme: dark)");
const COLOR = { wheel: 0xffc226, hang: 0xe8960f, bar: 0x2f62dc, house: 0x394e61, core: 0x5b7389, gem: 0xe5302a, flash: 0xff4a12, table: 0xe9e6dc };
const partName = p => p < 4 ? "Wheel " + (p + 1) : "Bar " + (p - 3);
const key = L => [L.level, L.seed, ...L.solid, ...L.pocket, L.exit, L.teeth.flat().join("")].join("-");
const puzzles = LEVELS.map((_, lv) => LAYOUTS.filter(L => L.level === lv));

let L, S, val, stop, hist, moves, last, won, lv = 0, at = 0, solved = {}, hintFor = null;   // S = [wheels, bars, floor]; val/stop = shown/settled position
let busy = null, drag = null, orbit = null, selected = -1, hover = -1, dirty = true, tweens = [], minShown = false;

/* ---------- saved state ---------- */
const KEY = "gemfall-lantern-1";
const pack = () => L ? { id: key(L), lv, at, S: [...S], hist: hist.slice(-400), moves, last, won, solved, cam: { az: cam.az, el: cam.el, zoom: cam.zoom } } : {};
const save = () => { try { localStorage.setItem(KEY, JSON.stringify(pack())); } catch { } };
const stored = () => { try { return JSON.parse(localStorage.getItem(KEY)) || {}; } catch { return {}; } };
const good = s => Array.isArray(s) && s.length === 8 && s.every(Number.isInteger) && s[7] >= 0 && s[7] <= 4 && s.every((v, p) => p > 6 || (v >= 0 && v < (p < 4 ? 6 : 3))) && [0, 1, 2, 3].every(p => !G.clashes(L, s, p).length);

/* ---------- scene ---------- */
let renderer, scene, camera, lantern, sun, table, wheels = [], bars = [], hits = [], gem, housing, blocks = [];
const cam = { az: 0, el: 16, zoom: 1, dist: 600, mid: 54 };
const mats = {};
function creased(pos, idx, limit = .86) { // flat across edges, smooth along curves
  const n = idx.length, fn = new Float32Array(n), P = new Float32Array(n * 3), Q = new Float32Array(n * 3), at = Array.from({ length: pos.length / 3 }, () => []), a = new THREE.Vector3(), b = new THREE.Vector3(), c = new THREE.Vector3();
  for (let t = 0; t < n; t += 3) { a.fromArray(pos, idx[t] * 3); b.fromArray(pos, idx[t + 1] * 3).sub(a); c.fromArray(pos, idx[t + 2] * 3).sub(a); b.cross(c); fn.set([b.x, b.y, b.z], t); for (let k = 0; k < 3; k++) at[idx[t + k]].push(t); }
  const len = t => Math.hypot(fn[t], fn[t + 1], fn[t + 2]) || 1;
  for (let t = 0; t < n; t += 3) for (let k = 0; k < 3; k++) { const v = idx[t + k]; let x = 0, y = 0, z = 0; for (const u of at[v]) if ((fn[t] * fn[u] + fn[t + 1] * fn[u + 1] + fn[t + 2] * fn[u + 2]) / (len(t) * len(u)) > limit) { x += fn[u]; y += fn[u + 1]; z += fn[u + 2]; } const l = Math.hypot(x, y, z) || 1, o = (t + k) * 3; P.set(pos.subarray(v * 3, v * 3 + 3), o); Q[o] = x / l; Q[o + 1] = y / l; Q[o + 2] = z / l; }
  const g = new THREE.BufferGeometry(); g.setAttribute("position", new THREE.BufferAttribute(P, 3)); g.setAttribute("normal", new THREE.BufferAttribute(Q, 3)); return g;
}
const cad = {};
function part(name) {
  if (cad[name]) return cad[name]; const m = MESH.parts[name], raw = s => Uint8Array.from(atob(s), c => c.charCodeAt(0)).buffer;
  return cad[name] = creased(Float32Array.from(new Int16Array(raw(m.v)), x => x / 200), m.wide ? new Uint32Array(raw(m.i)) : new Uint16Array(raw(m.i)));
}
const mesh = (g, m, shade = true) => { const o = new THREE.Mesh(g, m); o.castShadow = o.receiveShadow = shade; return o; };
// Rim outline exactly as the CAD draws it: a block ends where a tooth's side would meet it, 45 degrees off centre.
function rimShape(solid) {
  const on = k => (solid >> mod(k, 6)) & 1, pts = [], put = (r, a) => pts.push(new THREE.Vector2(r * Math.cos(rad(a)), r * Math.sin(rad(a)))), edge = r => D.contact - Math.asin(D.toothW / 2 / r) * 180 / Math.PI;
  const arc = (r, a, b, flute) => { const n = Math.max(2, Math.ceil((b - a) / 1.2)); for (let i = 0; i <= n; i++) { const t = a + (b - a) * i / n, d = Math.abs(mod(t, 6) - 3); put(r - (flute && d < 1.9 ? .55 * (1 - (d / 1.9) ** 2) : 0), t); } };
  for (let k = 0; k < 6; k++) {
    if (on(k)) { const a = on(k - 1) ? -30 : -edge(D.rimR), b = on(k + 1) ? 30 : edge(D.rimR); arc(D.rimR, 60 * k + a, 60 * k + b - (on(k + 1) ? .01 : 0), true); }
    else { const a = on(k - 1) ? edge(D.gapR) - 60 : -30, b = on(k + 1) ? 60 - edge(D.gapR) : 30; arc(D.gapR, 60 * k + a, 60 * k + b - (on(k + 1) ? 0 : .01)); }
  }
  return new THREE.Shape(pts);
}
function slotPath(at) { const p = new THREE.Path(), pts = [], a0 = rad(60 * at + 30); for (const s of [-1, 1]) for (let i = 0; i <= 24; i++) { const t = -Math.PI / 2 + Math.PI * i / 24 + (s > 0 ? Math.PI / 2 : -Math.PI / 2); const x = D.pocketR + D.holeR * Math.cos(t), y = s * D.holeQ + D.holeR * Math.sin(t); pts.push(new THREE.Vector2(x * Math.cos(a0) - y * Math.sin(a0), x * Math.sin(a0) + y * Math.cos(a0))); } p.setFromPoints(pts); return p; }
function smooth(g) { const q = g.index ? g.toNonIndexed() : g, p = q.attributes.position, seen = new Map(), pos = [], idx = new Uint32Array(p.count); for (let i = 0; i < p.count; i++) { const k = [p.getX(i), p.getY(i), p.getZ(i)].map(v => Math.round(v * 500)).join(); if (!seen.has(k)) { seen.set(k, pos.length / 3); pos.push(p.getX(i), p.getY(i), p.getZ(i)); } idx[i] = seen.get(k); } return creased(new Float32Array(pos), idx); }
const extrude = (shape, h, e = .6) => smooth(new THREE.ExtrudeGeometry(shape, { depth: h - 2 * e, bevelEnabled: true, bevelThickness: e, bevelSize: e, bevelOffset: -e, bevelSegments: 2, curveSegments: 12 }).translate(0, 0, e));

function setup() {
  renderer = new THREE.WebGLRenderer({ canvas: $("view"), antialias: true });
  renderer.shadowMap.enabled = true; renderer.shadowMap.type = THREE.PCFShadowMap; renderer.shadowMap.autoUpdate = true;
  scene = new THREE.Scene(); camera = new THREE.PerspectiveCamera(26, 1, 50, 6000);
  for (const k in COLOR) mats[k] = new THREE.MeshLambertMaterial({ color: COLOR[k] });
  // one tile texture for the table, drawn here
  const c = document.createElement("canvas"); c.width = c.height = 128; const x = c.getContext("2d"); x.fillStyle = "#fff"; x.fillRect(0, 0, 128, 128); x.fillStyle = "#f1f1f1"; x.fillRect(0, 0, 128, 2); x.fillRect(0, 0, 2, 128);
  const tile = new THREE.CanvasTexture(c); tile.wrapS = tile.wrapT = THREE.RepeatWrapping; tile.repeat.set(100, 100); tile.colorSpace = THREE.SRGBColorSpace; tile.anisotropy = 8; mats.table.map = tile;
  table = mesh(new THREE.PlaneGeometry(4000, 4000), mats.table); table.castShadow = false; table.rotation.x = -Math.PI / 2; table.position.y = -D.baseH; scene.add(table);
  scene.add(new THREE.HemisphereLight(0xffffff, 0xcfc8bb, 2.0)); sun = new THREE.DirectionalLight(0xfff6e8, 1.9); sun.castShadow = true; sun.shadow.mapSize.set(2048, 2048); sun.shadow.radius = 5; sun.shadow.normalBias = .6; sun.shadow.bias = -.0005;
  Object.assign(sun.shadow.camera, { left: -150, right: 150, top: 150, bottom: -150, near: 50, far: 900 }); scene.add(sun, sun.target);
  lantern = new THREE.Group(); lantern.rotation.x = -Math.PI / 2; scene.add(lantern); theme();
}
function theme() { const t = new THREE.Color(dark.matches ? 0x8fa0ad : 0xf0ede4); mats.table.color.set(t); const bg = t.clone().multiplyScalar(1); scene.background = bg; scene.fog = new THREE.Fog(bg, 750, 1900); dirty = true; }

function build() {
  lantern.clear(); wheels = []; bars = []; hits = []; blocks = [];
  const top = mod(L.pocket[0] + L.start.w[0], 6), turn = (g, m, e) => { const o = mesh(g, m); o.rotation.z = rad(60 * (e - e % 2)); return o; };
  housing = [turn(part("base" + L.exit % 2), mats.house, L.exit), turn(part("roof" + top % 2), mats.house, top), mesh(part("ring"), mats.house), mesh(part("core"), mats.core)];
  lantern.add(...housing);
  for (let i = 0; i < 4; i++) {
    const g = new THREE.Group(), m = mats.wheel.clone(), s = rimShape(L.solid[i]), low = D.pitch - D.discT; s.holes.push(slotPath(L.pocket[i]));
    const disc = mesh(extrude(s, D.discT), m), u = mats.hang.clone(), under = mesh(part("under"), u); disc.position.z = low; under.rotation.z = rad(60 * L.pocket[i]); g.add(disc, under);
    const hit = new THREE.Mesh(new THREE.CylinderGeometry(D.rimR, D.rimR, D.pitch, 32).rotateX(Math.PI / 2).translate(0, 0, D.pitch / 2), new THREE.MeshBasicMaterial({ visible: false })); hit.userData.p = i; g.add(hit); hits.push(hit);
    g.position.z = (3 - i) * D.pitch; g.userData.m = m; g.userData.u = u; wheels.push(g); lantern.add(g);
  }
  for (let j = 0; j < 3; j++) {
    const a = new THREE.Group(), g = new THREE.Group(), m = mats.bar.clone(), teeth = {}; a.rotation.z = rad(60 * L.sites[j]); g.add(mesh(part("bar"), m));
    const w = D.toothW / 2, h = D.toothH / 2, r = .9, sh = new THREE.Shape(); sh.moveTo(-w + r, -h); sh.lineTo(w - r, -h); sh.quadraticCurveTo(w, -h, w, -h + r); sh.lineTo(w, h - r); sh.quadraticCurveTo(w, h, w - r, h); sh.lineTo(-w + r, h); sh.quadraticCurveTo(-w, h, -w, h - r); sh.lineTo(-w, -h + r); sh.quadraticCurveTo(-w, -h, -w + r, -h);
    const tooth = extrude(sh, D.barOut - .05 - D.toothTip, .6).rotateZ(Math.PI / 2).rotateY(Math.PI / 2).translate(D.toothTip, 0, 0);
    for (let i = 0; i < 4; i++) for (let b = 0; b < 3; b++) if ((L.teeth[i][j] >> b) & 1) { const t = mesh(tooth, m); t.position.z = (3 - i) * D.pitch + D.discMid - b * D.step; g.add(t); teeth[i + "," + b] = t; }
    const hit = new THREE.Mesh(new THREE.BoxGeometry(16, 17, D.headTop - D.footLow + 4).translate(38, 0, (D.headTop + D.footLow) / 2), new THREE.MeshBasicMaterial({ visible: false })); hit.userData.p = 4 + j; g.add(hit); hits.push(hit);
    Object.assign(g.userData, { m, teeth }); a.add(g); bars.push(g); lantern.add(a);
  }
  gem = mesh(new THREE.SphereGeometry(D.gemR, 40, 28), mats.gem); lantern.add(gem);
  // start looking between marble and door, so both ends of the trip are in view
  const a = 60 * top + 30; let d = mod(60 * (L.exit - top) + 180, 360) - 180; cam.az = a + Math.max(-14, Math.min(14, d / 2)); cam.el = 12;
  for (let p = 0; p < 7; p++) show(p); restGem(); dirty = true;
}
function show(p) { if (p < 4) wheels[p].rotation.z = rad(60 * val[p]); else bars[p - 4].position.z = D.step * val[p]; if (p === S[7] && busy !== "fall") restGem(); dirty = true; }
const gemAt = (r, bearing, z) => { gem.position.set(r * Math.cos(rad(bearing)), r * Math.sin(rad(bearing)), z); dirty = true; };
function restGem() { const f = S[7]; if (f < 4) gemAt(D.pocketR, 60 * (L.pocket[f] + val[f]) + 30, (3 - f) * D.pitch + D.gemR); else gemAt(D.gemRestR, 60 * L.exit + 30, D.floorOut + D.gemR + .3); }

/* ---------- camera ---------- */
function place() {
  const el = rad(cam.el), az = rad(cam.az), d = cam.dist / cam.zoom; camera.position.set(d * Math.cos(el) * Math.cos(az), cam.mid + d * Math.sin(el), -d * Math.cos(el) * Math.sin(az)); camera.lookAt(0, cam.mid, 0);
  const s = az + rad(-38); sun.position.set(330 * Math.cos(s), 400, -330 * Math.sin(s)); sun.target.position.set(0, 40, 0); // light always from the viewer's upper left
}
function resize() {
  const b = $("stage").getBoundingClientRect(); if (!b.width || !b.height) return; renderer.setPixelRatio(Math.min(devicePixelRatio || 1, 2)); renderer.setSize(b.width, b.height, false); camera.aspect = b.width / b.height; camera.updateProjectionMatrix();
  const t = Math.tan(rad(camera.fov / 2)); cam.dist = Math.max(98 / t, 62 / t / camera.aspect) + 40; dirty = true;
}
function face(bearing, off = 0) { const d = mod(bearing - cam.az + 180, 360) - 180; if (Math.abs(d) <= 50) return; const a = cam.az, to = a + d - Math.sign(d) * (off || 25); tween(450, t => { cam.az = a + (to - a) * t; }); }

/* ---------- animation ---------- */
const ease = t => t * t * (3 - 2 * t);
function tween(ms, step, done, curve = ease) { if (calm.matches) ms = 0; const T = { t0: 0, ms, step, done, curve }; tweens.push(T); dirty = true; return T; }
function frame(now) {
  for (const T of [...tweens]) { T.t0 ||= now; const t = T.ms ? Math.min(1, (now - T.t0) / T.ms) : 1; T.step(T.curve(t), t); dirty = true; if (t >= 1) { tweens = tweens.filter(x => x !== T); T.done?.(); } }
  if (dirty) { dirty = false; place(); renderer.render(scene, camera); }
  requestAnimationFrame(frame);
}

/* ---------- what stops what ---------- */
function limits(p) { // free run of part p from its settled stop; lo/hi are where it touches
  const out = {}; for (const dir of [-1, 1]) { const s = [...S]; let b = Infinity, by = [];
    for (let k = 1; k <= 6; k++) { s[p] += dir; if (p > 3 && (s[p] < 0 || s[p] > 2)) { b = k - 1; break; } by = G.clashes(L, s, p); if (by.length) { b = k - 1 + STOP; break; } }
    out[dir] = { to: stop[p] + dir * b, by }; } return out; }
let flashing = null;
function flash(by) { // tint the tooth and the rim block that meet; also faintly through whatever hides them
  unflash(); const add = []; const solid = new THREE.MeshLambertMaterial({ color: COLOR.flash, emissive: COLOR.flash, emissiveIntensity: .25, transparent: true, polygonOffset: true, polygonOffsetFactor: -2, polygonOffsetUnits: -2 }), ghost = new THREE.MeshBasicMaterial({ color: COLOR.flash, transparent: true, depthTest: false, depthWrite: false });
  const put = (parent, g, like) => { for (const m of [solid, ghost]) { const o = new THREE.Mesh(g, m); if (like) o.position.copy(like.position); o.renderOrder = m === ghost ? 5 : 2; parent.add(o); add.push(o); } };
  for (const { i, j, tooth, site } of by) { const t = bars[j].userData.teeth[i + "," + tooth]; put(bars[j], t.geometry, t);
    const s = new THREE.Shape(), e = D.contact - Math.asin(D.toothW / 2 / D.rimR) * 180 / Math.PI; for (let k = 0; k <= 24; k++) { const a = rad(60 * site - e + 2 * e * k / 24); s[k ? "lineTo" : "moveTo"]((D.rimR + .05) * Math.cos(a), (D.rimR + .05) * Math.sin(a)); } for (let k = 24; k >= 0; k--) { const a = rad(60 * site - 32.4 + 64.8 * k / 24); s.lineTo(25 * Math.cos(a), 25 * Math.sin(a)); }
    const g = new THREE.ExtrudeGeometry(s, { depth: D.discT + .1, bevelEnabled: false }).translate(0, 0, D.pitch - D.discT - .05); put(wheels[i], g); }
  const fade = v => { solid.opacity = v; ghost.opacity = .28 * v; };
  flashing = { add, mats: [solid, ghost] }; fade(1); const mine = flashing;
  const done = () => { if (flashing !== mine) return; if (drag && run?.hit) { fade(.8); mine.held = true; } else unflash(); }; // stays lit while the player keeps pushing
  if (calm.matches) setTimeout(done, 900);
  else tween(900, (_, t) => fade(t < .55 ? .75 + .25 * Math.cos(t / .55 * 2 * Math.PI) : 1 - (t - .55) / .45), done);
}
function unflash() { if (!flashing) return; for (const o of flashing.add) o.parent?.remove(o); flashing.mats.forEach(m => m.dispose()); flashing = null; dirty = true; }
function blocked(p, by) {
  const c = by[0], n = p < 4 ? [...new Set(by.map(b => "bar " + (b.j + 1)))] : [...new Set(by.map(b => "wheel " + (b.i + 1)))], list = n.length > 1 ? n.slice(0, -1).join(", ") + " and " + n.at(-1) : n[0];
  if (!c) return; say(p < 4 ? `${partName(p)} is stopped by a tooth on ${list}.` : `${partName(p)} is stopped by the rim of ${list}.`); flash(by);
}

/* ---------- moving ---------- */
let run = null; // one grab or key press: {p, before, nodes, dirs, lim}
function begin(p) { run = { p, before: { S: [...S], moves, last }, nodes: [S.join()], dirs: [], lim: limits(p), hit: 0 }; clearHint(); }
function count() { for (const d of run.dirs) { const k = run.p * 4 + d; if (last !== k) { moves++; last = k; } } run.dirs = []; }
function end() { if (!run) return; const was = run.before; count(); if (was.S.join() !== S.join()) hist.push(was); run = null; ui(); save(); }
// Carry part p towards `to`. Passes every stop on the way; returns false when the marble falls and holds the part there.
function advance(p, to) {
  const lim = run.lim, lo = lim[-1].to, hi = lim[1].to; let t = Math.max(lo, Math.min(hi, to));
  const over = to < lo - .02 ? -1 : to > hi + .02 ? 1 : 0;
  while (Math.abs(t - stop[p]) >= 1 - NEAR) { const dir = Math.sign(t - stop[p]); stop[p] += dir; S[p] = p < 4 ? mod(S[p] + dir, 6) : S[p] + dir; const f = S[7]; S[7] = G.fall(L, S, f);
    const now = S.join(), n = run.nodes; if (n.length > 1 && n.at(-2) === now) { n.pop(); run.dirs.pop(); } else { n.push(now); run.dirs.push(dir); }
    if (S[7] !== f) { val[p] = stop[p]; for (let q = 0; q < 4; q++) wheels[q].rotation.z = rad(60 * val[q]); show(p); drop(f); return false; } }
  val[p] = t; show(p);
  if (over && run.hit !== over) { run.hit = over; if (lim[over].by.length) blocked(p, lim[over].by); else say(`${partName(p)} is at the end of its slot.`); }
  if (!over) { run.hit = 0; if (flashing?.held) unflash(); }
  return true;
}
function settle(p, then) { const a = val[p], b = Math.round(a); busy = busy || "settle"; tween(60 + 140 * Math.abs(b - a), t => { if (busy === "settle") advance(p, a + (b - a) * t); }, () => { if (busy === "settle") busy = null; if (busy !== "fall") end(); then?.(); }); }
// Free fall, 21 mm in about a fifth of a second, with one small bounce.
function drop(from) {
  busy = "fall"; const to = S[7], out = to === 4, z0 = (3 - from) * D.pitch + D.gemR, a = 60 * (L.pocket[from] + val[from]) + 30, z1 = out ? D.floorIn + D.gemR : (3 - to) * D.pitch + D.gemR, T = 210 * Math.sqrt((z0 - z1) / 21);
  if (out) { count(); won = true; face(60 * L.exit + 30, 30); } say(out ? "It is through the base!" : to - from > 1 ? `The marble drops ${to - from} floors, to wheel ${to + 1}.` : `The marble drops to wheel ${to + 1}.`);
  const land = () => { if (!out) return tween(170, (_, t) => gemAt(D.pocketR, a, z1 + 1.8 * 4 * t * (1 - t)), landed, t => t);
    const r0 = D.pocketR, r1 = D.gemRestR, zEnd = D.floorOut + D.gemR + .3; tween(1000, (_, t) => { const k = t < .7 ? (t / .7) ** 2 : 1 - .05 * Math.sin((t - .7) / .3 * 2 * Math.PI) * (1 - t) / .3; gemAt(r0 + (r1 - r0) * k, a, z1 + (zEnd - z1) * Math.min(1, k)); }, landed, t => t); };
  const landed = () => { busy = null; if (out) { run && end(); win(); return; } if (drag) { drag.x0 = drag.x; drag.y0 = drag.y; drag.from = val[drag.p]; if (run) run.lim = limits(run.p); } else if (run?.more?.()) { /* a key or hint carries on past the fall */ } else if (run) end(); restGem(); };
  tween(T, (_, t) => gemAt(D.pocketR, a, z0 - (z0 - z1) * t * t), land, t => t);
}
function win() { solved[key(L)] = Math.min(moves, solved[key(L)] || 1e9); minShown = true; if (drag) { drag = null; } restGem(); ui(); save(); say(moves <= L.min ? `The marble is out, in ${moves} moves. That is the minimum!` : `The marble is out, in ${moves} moves. The minimum is ${L.min}.`); $("next").focus({ preventScroll: true }); }
function press(p, dir, n = 1, then) { // keyboard and hints
  if (busy || drag || won) return; begin(p); const lim = run.lim[dir], a = val[p], want = a + dir * n, free = Math.abs(lim.to - a) >= n - 1e-6 || lim.to * dir >= want * dir; busy = "key";
  if (!free) { const b = lim.to, by = lim.by; if (by.length) blocked(p, by); else say(`${partName(p)} is at the end of its slot.`); tween(260, (_, t) => { val[p] = a + (b - a) * Math.sin(Math.PI * t); show(p); }, () => { val[p] = a; show(p); busy = null; run = null; }); return; }
  let held = false; const go = () => { held = false; const from = val[p]; tween(110 + 90 * Math.abs(want - from), t => { if (!held && busy === "key") held = !advance(p, from + (want - from) * t); }, () => { if (!held) { busy = null; end(); } }); }; run.more = () => stop[p] !== want && !won && (busy = "key", go(), true); go();
}

/* ---------- pointer ---------- */
const ray = new THREE.Raycaster(), touches = new Map(); let pinch = null;
function pick(e) { const b = $("view").getBoundingClientRect(); ray.setFromCamera(new THREE.Vector2((e.clientX - b.left) / b.width * 2 - 1, 1 - (e.clientY - b.top) / b.height * 2), camera); scene.updateMatrixWorld();
  const h = ray.intersectObjects([...hits, ...housing.slice(0, 2)], false)[0]; return h && h.object.userData.p !== undefined ? { p: h.object.userData.p, point: h.point } : null; }
function pxPerMm(point) { const r = new THREE.Vector3().setFromMatrixColumn(camera.matrixWorld, 0), a = point.clone().project(camera), b = point.clone().addScaledVector(r, 10).project(camera); return Math.abs(b.x - a.x) * $("view").clientWidth / 20; }
function down(e) {
  touches.set(e.pointerId, e); if (touches.size === 2) { if (drag) up({ pointerId: drag.id }); orbit = null; const [a, b] = [...touches.values()]; pinch = { d: Math.hypot(a.clientX - b.clientX, a.clientY - b.clientY), z: cam.zoom }; return; }
  if (touches.size > 2 || (e.button && e.button !== 0)) return; try { $("view").setPointerCapture(e.pointerId); } catch { }
  const h = won ? null : pick(e); if (document.activeElement?.closest?.("#parts")) document.activeElement.blur(); select(-1);
  if (h) { if (busy) return; const front = h.point.x * camera.position.x + h.point.z * camera.position.z >= 0 ? 1 : -1, s = pxPerMm(h.point); begin(h.p); drag = { id: e.pointerId, p: h.p, x0: e.clientX, y0: e.clientY, x: e.clientX, y: e.clientY, from: val[h.p], per: h.p < 4 ? front / (s * D.rimR * Math.PI / 3) : 1 / (s * Math.max(.35, Math.cos(rad(cam.el))) * D.step) }; glow(); }
  else orbit = { id: e.pointerId, x: e.clientX, y: e.clientY };
  $("view").style.cursor = drag ? "grabbing" : "move";
}
function moveTo(e) {
  if (touches.has(e.pointerId)) touches.set(e.pointerId, e);
  if (pinch && touches.size >= 2) { const [a, b] = [...touches.values()]; zoom(pinch.z * Math.hypot(a.clientX - b.clientX, a.clientY - b.clientY) / pinch.d); return; }
  if (drag && e.pointerId === drag.id) { drag.x = e.clientX; drag.y = e.clientY; if (!busy) advance(drag.p, drag.from + (drag.p < 4 ? drag.x - drag.x0 : drag.y0 - drag.y) * drag.per); return; }
  if (orbit && e.pointerId === orbit.id) { cam.az -= (e.clientX - orbit.x) * .45; cam.el = Math.max(2, Math.min(72, cam.el + (e.clientY - orbit.y) * .35)); orbit.x = e.clientX; orbit.y = e.clientY; dirty = true; return; }
  if (e.pointerType === "mouse" && !touches.size) { const h = won ? null : pick(e), p = h ? h.p : -1; if (p !== hover) { hover = p; glow(); } $("view").style.cursor = p < 0 ? "grab" : p < 4 ? "ew-resize" : "ns-resize"; }
}
function up(e) {
  touches.delete(e.pointerId); if (touches.size < 2) pinch = null; if (orbit?.id === e.pointerId) { orbit = null; save(); }
  if (drag?.id === e.pointerId) { const p = drag.p; drag = null; if (flashing?.held) unflash(); if (!busy && run) settle(p); glow(); } $("view").style.cursor = "grab";
}
const zoom = z => { cam.zoom = Math.max(.75, Math.min(2.6, z)); dirty = true; };

/* ---------- selection and keys ---------- */
function glow() { const on = [drag ? drag.p : -1, selected, hintFor?.p ?? -1]; for (let p = 0; p < 7; p++) { const u = (p < 4 ? wheels[p] : bars[p - 4]).userData, k = on.includes(p) ? .32 : hover === p && !drag ? .12 : 0; for (const m of [u.m, u.u]) if (m) { m.emissive.set(p < 4 ? 0xff9a00 : 0x3f8cff); m.emissiveIntensity = k * (p < 4 ? .9 : 1.6); } } dirty = true; }
function chip(t) { $("chip").hidden = !t; $("chip").textContent = t || ""; }
function select(p) { selected = p; if (!hintFor) chip(p < 0 ? "" : p < 4 ? `${partName(p)}: left and right arrows turn it` : `${partName(p)}: up and down arrows slide it`); if (p > 3) face(60 * L.sites[p - 4], 32); glow(); }
function sliders() {
  $("parts").replaceChildren(...Array.from({ length: 7 }, (_, p) => { const d = document.createElement("div"); d.tabIndex = 0; d.setAttribute("role", "slider"); d.setAttribute("aria-label", p < 4 ? `${partName(p)}${p === 0 ? ", top" : p === 3 ? ", bottom" : ""}` : partName(p)); d.setAttribute("aria-valuemin", 1); d.setAttribute("aria-valuemax", p < 4 ? 6 : 3); d.setAttribute("aria-orientation", p < 4 ? "horizontal" : "vertical");
    d.onfocus = () => select(p); d.onblur = () => { if (selected === p) select(-1); };
    d.onkeydown = e => { const dir = { ArrowRight: 1, ArrowUp: 1, ArrowLeft: -1, ArrowDown: -1 }[e.key]; if (!dir || e.ctrlKey || e.metaKey || e.altKey) return; e.preventDefault(); press(p, dir); }; return d; })); }
function aria() { [...$("parts").children].forEach((d, p) => { d.setAttribute("aria-valuenow", S[p] + 1); d.setAttribute("aria-valuetext", p < 4 ? `position ${S[p] + 1} of 6${S[7] === p ? ", holds the marble" : ""}` : ["low", "middle", "high"][S[p]]); }); }

/* ---------- hint ---------- */
// The same wheel position can be reached the other way round: take the short way if it is free and ends the same.
function shorter(h) { if (h.p > 3 || h.k < 4 || h.k > 5) return h; const go = (d, k) => { const s = [...S]; while (k--) { s[h.p] = mod(s[h.p] + d, 6); if (G.clashes(L, s, h.p).length) return ""; s[7] = G.fall(L, s, s[7]); } return s.join(); }; return go(-h.dir, 6 - h.k) === go(h.dir, h.k) ? { p: h.p, dir: -h.dir, k: 6 - h.k } : h; }
function clearHint() { if (hintFor) { hintFor = null; chip(""); $("hint").textContent = "Hint"; glow(); } }
function hint() {
  if (busy || drag || won) return; if (hintFor) { const h = hintFor; clearHint(); press(h.p, h.dir, h.k); return; }
  const r = G.solve(L, S); if (!r) { say("There is no way out from here. Use Undo."); return; }
  const h = shorter(r.moves[0]), n = h.k === 1 ? "one click" : h.k + " clicks"; hintFor = h; const t = h.p < 4 ? `Turn wheel ${h.p + 1} to the ${h.dir > 0 ? "right" : "left"}, ${n}` : `Slide bar ${h.p - 3} ${h.dir > 0 ? "up" : "down"}, ${n}`;
  chip((h.p < 4 ? (h.dir > 0 ? "\u2192 " : "\u2190 ") : (h.dir > 0 ? "\u2191 " : "\u2193 ")) + t); say(`${t}. Then ${r.dist - 1} more ${r.dist === 2 ? "move" : "moves"}.`); $("hint").textContent = "Do it"; if (h.p > 3) face(60 * L.sites[h.p - 4], 32); glow();
}

/* ---------- window ---------- */
const say = t => { $("say").textContent = t; };
function ui() { $("count").textContent = `Moves ${moves}` + (won && minShown ? ` (minimum ${L.min})` : ""); $("undo").disabled = !hist.length; $("restart").disabled = !hist.length; $("hint").disabled = won; $("next").hidden = !won; aria(); names(); }
function names() { const P = $("puzzle"); puzzles[lv].forEach((q, k) => { const t = `${k + 1}${solved[key(q)] ? " \u2713" : ""}`; if (P.options[k] && P.options[k].textContent !== t) P.options[k].textContent = t; }); }
function halt() { tweens = []; busy = drag = run = orbit = null; unflash(); clearHint(); }
function put(s) { S = [...s]; val = S.slice(0, 7); stop = [...val]; }
const opening = () => "Drag a wheel to turn it. Drag a bar to slide it.";
function load(level, index, data) {
  halt(); lv = level; at = index; L = puzzles[lv][at]; put([...L.start.w, ...L.start.b, 0]); hist = []; moves = 0; last = null; won = false;
  const P = $("puzzle"); P.replaceChildren(...puzzles[lv].map((_, k) => new Option(k + 1, k))); P.value = at; $("level").value = lv; build();
  if (data && data.id === key(L) && good(data.S)) { put(data.S); hist = Array.isArray(data.hist) ? data.hist.filter(h => h && good(h.S)) : []; moves = data.moves | 0; last = data.last ?? null; won = S[7] === 4; minShown = won; if (data.cam && [data.cam.az, data.cam.el, data.cam.zoom].every(Number.isFinite)) Object.assign(cam, data.cam); for (let p = 0; p < 7; p++) show(p); restGem(); }
  say(won ? `The marble is out, in ${moves} moves. The minimum is ${L.min}.` : opening()); ui(); glow(); save();
}
function undo() { halt(); const h = hist.pop(); if (!h) return; put(h.S); moves = h.moves; last = h.last; won = false; for (let p = 0; p < 7; p++) show(p); restGem(); say("One move back."); ui(); save(); glow(); }
function start(data) {
  data = data && data.id ? data : stored(); if (data.solved && typeof data.solved === "object") solved = data.solved;
  LEVELS.forEach((n, k) => puzzles[k].length && $("level").add(new Option(n, k))); sliders();
  try { setup(); } catch (e) { $("nogl").hidden = false; $("view").hidden = true; for (const b of document.querySelectorAll("#panel button, #panel select")) b.disabled = b.id !== "help"; say("The lantern cannot be drawn here."); dialog(); return; }
  const l = puzzles[data.lv] ? data.lv : puzzles.findIndex(p => p.length), a = puzzles[l]?.[data.at] ? data.at : 0; resize(); load(l, a, data);
  const V = $("view"); V.addEventListener("pointerdown", down); V.addEventListener("pointermove", moveTo); V.addEventListener("pointerup", up); V.addEventListener("pointercancel", up); V.addEventListener("pointerleave", () => { if (hover >= 0 && !drag) { hover = -1; glow(); } });
  V.addEventListener("wheel", e => { e.preventDefault(); zoom(cam.zoom * Math.exp(-e.deltaY * .0012)); }, { passive: false });
  $("level").onchange = e => load(+e.target.value, 0); $("puzzle").onchange = e => load(lv, +e.target.value);
  $("undo").onclick = undo; $("restart").onclick = () => { const c = { ...cam }; load(lv, at); Object.assign(cam, { az: c.az, el: c.el, zoom: c.zoom }); save(); }; $("hint").onclick = hint;
  $("next").onclick = () => { let l = lv, a = at + 1; if (!puzzles[l][a]) { a = 0; do l = (l + 1) % 4; while (!puzzles[l].length); } load(l, a); $("hint").focus({ preventScroll: true }); };
  dialog(); new ResizeObserver(resize).observe($("stage")); dark.addEventListener("change", theme); V.addEventListener("webglcontextrestored", () => { dirty = true; });
  requestAnimationFrame(frame);
}
function dialog() { $("help").onclick = () => $("how").showModal(); $("close").onclick = () => $("how").close(); $("how").addEventListener("click", e => { if (e.target === $("how")) $("how").close(); }); }
// read-only window for the test script
globalThis.__gemfall = { get state() { return { S: [...S], val: [...val], moves, won, busy, lv, at, az: cam.az, el: cam.el, tweens: tweens.length, flash: !!flashing, L }; }, where(p) { place(); camera.updateMatrixWorld(); scene.updateMatrixWorld(); const r = $("view").getBoundingClientRect(), f = Math.atan2(-camera.position.z, camera.position.x);
  for (const h of p < 4 ? [.5, .35, .65, .8] : [45, 30, 60, 15, 75]) for (const o of p < 4 ? [0, 15, -15, 30, -30, 45, -45] : [0]) { const a = f + rad(o), v = p < 4 ? lantern.localToWorld(new THREE.Vector3(D.rimR * Math.cos(a), D.rimR * Math.sin(a), (3 - p + h) * D.pitch)) : bars[p - 4].localToWorld(new THREE.Vector3(46, 0, h)); v.project(camera); const e = { clientX: r.left + (v.x + 1) / 2 * r.width, clientY: r.top + (1 - v.y) / 2 * r.height }; if (pick(e)?.p === p) return [e.clientX, e.clientY]; } return null; }, solve: () => G.solve(L, S) };
const hot = window.claude?.hot; hot?.snapshot?.(() => pack());
if (hot?.ready) hot.ready(start); else start(hot?.data ?? {});
