// Lantern variant B. W wheels, each with one cyclic groove maze (R rows x N columns); B bars, each with one pin per wheel.
// State = (wheel turns w_i mod N, bar rows b_j, row 0 = top). Pin of bar j in wheel i sits at column (angle_j - w_i) mod N, row b_j.
// A turn needs the sideways groove open at EVERY bar; a slide needs the vertical groove open in EVERY wheel.
"use strict";
const rng = s => () => { s = s + 0x6D2B79F5 | 0; let t = Math.imul(s ^ s >>> 15, 1 | s); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; };
const mod = (a, n) => ((a % n) + n) % n;

// g = {W,B,N,R,ang,H,V}; H[i][r*N+c]: (r,c)-(r,c+1); V[i][r*N+c]: (r,c)-(r+1,c)
function compile(g) {
  const { W, B, N, R, ang, H, V } = g, nb = R ** B, S = N ** W * nb;
  const rows = Array.from({ length: nb }, (_, q) => Array.from({ length: B }, (_, j) => Math.floor(q / R ** j) % R));
  // turn[i][w*nb+q]=1 if wheel i can go w -> w+1 with bars q ; slide[j][i][w*R+b]=1 if bar j can go b -> b+1 past wheel i
  const turn = [], slide = [];
  for (let i = 0; i < W; i++) {
    const t = new Uint8Array(N * nb);
    for (let w = 0; w < N; w++) for (let q = 0; q < nb; q++) {
      let ok = 1;
      for (let j = 0; j < B && ok; j++) ok = H[i][rows[q][j] * N + mod(ang[j] - w - 1, N)];
      t[w * nb + q] = ok;
    }
    turn.push(t);
  }
  for (let j = 0; j < B; j++) slide.push(Array.from({ length: W }, (_, i) => {
    const t = new Uint8Array(N * R);
    for (let w = 0; w < N; w++) for (let b = 0; b < R - 1; b++) t[w * R + b] = V[i][b * N + mod(ang[j] - w, N)];
    return t;
  }));
  return { W, B, N, R, nb, S, turn, slide, rows };
}
// Step part p (0..W-1 wheels, then bars) in direction d; returns new state or -1.
function stepper(m) {
  const { W, N, R, nb, turn, slide } = m, pw = Array.from({ length: W }, (_, i) => nb * N ** i), pb = Array.from({ length: m.B }, (_, j) => R ** j);
  return (s, p, d) => {
    const q = s % nb;
    if (p < W) {
      const w = Math.floor(s / pw[p]) % N, w2 = (w + d + N) % N;
      return turn[p][(d > 0 ? w : w2) * nb + q] ? s + (w2 - w) * pw[p] : -1;
    }
    const j = p - W, b = Math.floor(q / pb[j]) % R, lo = d > 0 ? b : b - 1;
    if (lo < 0 || lo >= R - 1) return -1;
    for (let i = 0; i < W; i++) if (!slide[j][i][(Math.floor(s / pw[i]) % N) * R + lo]) return -1;
    return s + d * pb[j];
  };
}
// BFS from sources. macro=true: one move = one part, any distance in one direction.
function bfs(m, src, macro, isGoal, want) {
  const st = stepper(m), dist = new Int32Array(m.S).fill(-1), par = want ? new Int32Array(m.S).fill(-1) : null, q = [];
  for (const s of src) { dist[s] = 0; q.push(s); }
  let hit = -1;
  for (let h = 0; h < q.length; h++) {
    const s = q[h];
    if (isGoal && isGoal(s)) { hit = s; if (!want || want === "stop") break; if (want === "path") break; }
    for (let p = 0; p < m.W + m.B; p++) for (let d = -1; d < 2; d += 2) {
      let t = st(s, p, d), k = 0;
      while (t >= 0 && t !== s && k++ < m.N) {
        if (dist[t] < 0) { dist[t] = dist[s] + 1; if (par) par[t] = s; q.push(t); }
        if (!macro) break;
        t = st(t, p, d);
      }
    }
  }
  let path = null;
  if (par && hit >= 0) { path = [hit]; while (par[path[0]] >= 0) path.unshift(par[path[0]]); }
  return { dist, order: q, hit, d: hit < 0 ? -1 : dist[hit], path };
}
const isUp = m => s => s % m.nb === 0, isDown = m => s => s % m.nb === m.nb - 1;
// Headline: fewest hand moves from ANY all-pegs-up state to ANY all-pegs-down state in the assembled component (the one holding wheels=0, all up).
function quick(g, macro = true) {
  const m = compile(g);
  for (let i = 0; i < g.W; i++) for (let j = 0; j < g.B; j++) if (!cellOpen(g, i, 0, mod(g.ang[j], g.N))) return { d: -1, n: 0, m };
  const c = bfs(m, [0], false), ups = c.order.filter(isUp(m));
  const r = bfs(m, ups, macro, isDown(m));
  return { d: r.d, n: c.order.length, m, ups, comp: c, far: r };
}
function cellOpen(g, i, r, c) {
  const { N, R } = g, H = g.H[i], V = g.V[i];
  return !!(H[r * N + c] || H[r * N + mod(c - 1, N)] || (r < R - 1 && V[r * N + c]) || (r && V[(r - 1) * N + c]));
}
const decode = (m, s) => ({ w: Array.from({ length: m.W }, (_, i) => Math.floor(s / (m.nb * m.N ** i)) % m.N), b: m.rows[s % m.nb].slice() });

// Delete one wheel (all its grooves open) or one bar and re-measure from the same starts.
function without(g, kind, k) {
  const h = { ...g, H: g.H.slice(), V: g.V.slice(), ang: g.ang.slice() };
  if (kind === "wheel") { h.H.splice(k, 1); h.V.splice(k, 1); h.W--; } else { h.ang.splice(k, 1); h.B--; }
  return h;
}
function removal(g, ups, macro = true) {
  const m = compile(g), out = { wheels: [], bars: [] };
  for (const [kind, n] of [["wheel", g.W], ["bar", g.B]]) for (let k = 0; k < n; k++) {
    const h = without(g, kind, k), mh = compile(h), src = new Set();
    for (const s of ups) { const w = decode(m, s).w; if (kind === "wheel") w.splice(k, 1); src.add(w.reduce((a, x, i) => a + x * mh.nb * mh.N ** i, 0)); }
    out[kind + "s"].push(bfs(mh, [...src], macro, isDown(mh)).d);
  }
  return out;
}

function analyse(g) {
  const q = quick(g), { m, ups, comp } = q; if (q.d < 0) return null;
  const st = stepper(m), P = g.W + g.B, hand = bfs(m, ups, true, isDown(m), "path"), click = bfs(m, ups, false, isDown(m), "path");
  // branching, dead ends, dependency of each part's freedom on every other part
  let choices = 0, dead = 0; const inC = new Uint8Array(m.S); for (const s of comp.order) inC[s] = 1;
  const free = (s, p) => (st(s, p, 1) >= 0 ? 1 : 0) | (st(s, p, -1) >= 0 ? 2 : 0);
  for (const s of comp.order) { let c = 0; for (let p = 0; p < P; p++) { const f = free(s, p); c += (f & 1) + (f >> 1); } choices += c; if (c === 1) dead++; }
  const unit = p => p < g.W ? m.nb * g.N ** p : g.R ** (p - g.W), rad = p => p < g.W ? g.N : g.R;
  const dep = Array.from({ length: P }, (_, p) => Array.from({ length: P }, (_, x) => {
    if (x === p) return 0; const seen = new Map();          // does p's freedom change when only x changes (inside the component)?
    for (const s of comp.order) { const key = s - (Math.floor(s / unit(x)) % rad(x)) * unit(x), f = free(s, p), o = seen.get(key); if (o === undefined) seen.set(key, f); else if (o !== f) return 1; }
    return 0;
  }));
  // can the game be split into two halves that never constrain each other?
  const grp = [...Array(P).keys()]; for (let a = 0; a < P; a++) for (let b = 0; b < P; b++) if (dep[a][b]) { const x = grp[a], y = grp[b]; grp.forEach((v, i) => { if (v === x) grp[i] = y; }); }
  // serial play: once a peg is down it never comes up again. And one-wheel-at-a-time projection sizes.
  const moves = hand.path.slice(1).map((t, k) => { const a = decode(m, hand.path[k]), b = decode(m, t); for (let i = 0; i < g.W; i++) if (a.w[i] !== b.w[i]) { let d = mod(b.w[i] - a.w[i], g.N); let n = 0, s = hand.path[k]; while (s !== t && s >= 0) { s = st(s, i, 1); n++; if (n > g.N) { s = -1; break; } } return { part: "W" + i, by: s === t ? d : d - g.N }; } for (let j = 0; j < g.B; j++) if (a.b[j] !== b.b[j]) return { part: "B" + j, by: b.b[j] - a.b[j] }; });
  const serial = (() => { const d = new Int32Array(m.S).fill(-1), q = [...ups]; q.forEach(s => d[s] = 0);
    for (let h = 0; h < q.length; h++) { const s = q[h]; if (isDown(m)(s)) return d[s]; for (let p = 0; p < P; p++) for (const e of [-1, 1]) { if (p >= g.W && e < 0 && m.rows[s % m.nb][p - g.W] === g.R - 1) continue; let t = st(s, p, e), k = 0; while (t >= 0 && k++ < g.N) { if (d[t] < 0) { d[t] = d[s] + 1; q.push(t); } t = st(t, p, e); } } } return -1; })();
  let prod = 1; for (let p = 0; p < P; p++) prod *= new Set(Array.from(comp.order, s => Math.floor(s / unit(p)) % rad(p))).size;
  const handAll = bfs(m, ups, true); let ecc = 0; for (const s of comp.order) ecc = Math.max(ecc, handAll.dist[s]);
  const handFree = comp.order.reduce((a, s) => { let c = 0; for (let p = 0; p < P; p++) { const f = free(s, p); c += (f & 1) + (f >> 1); } return a + c; }, 0);
  const pathChoices = hand.path.slice(0, -1).map(s => { let c = 0; for (let p = 0; p < P; p++) { const f = free(s, p); c += (f & 1) + (f >> 1); } return c; });
  const dirs = {}; let rev = 0; for (const mv of moves) { const s = Math.sign(mv.by); if (dirs[mv.part] && dirs[mv.part] !== s) rev++; dirs[mv.part] = s; }
  // how many all-up / all-down poses exist physically, and how many lie in the assembled component
  let upAll = 0, downAll = 0, upIn = ups.length, downIn = 0;
  for (let w = 0; w < m.S / m.nb; w++) { const ww = decode(m, w * m.nb).w; const fit = r => ww.every((x, i) => g.ang.every(a => cellOpen(g, i, r, mod(a - x, g.N)))); if (fit(0)) upAll++; if (fit(g.R - 1)) downAll++; if (inC[w * m.nb + m.nb - 1]) downIn++; }
  return { hand: hand.d, clicks: click.d, component: comp.order.length, states: m.S, startPoses: upIn, winPoses: downIn, allUpPosesAnyComponent: upAll, allDownPosesAnyComponent: downAll,
    meanBranching: +(choices / comp.order.length).toFixed(2), deadEnds: dead, pathChoices, meanPathChoices: +(pathChoices.reduce((a, b) => a + b, 0) / pathChoices.length).toFixed(2),
    removalHand: removal(g, ups), dependency: dep, independentGroups: new Set(grp).size, productFill: +(comp.order.length / prod).toFixed(4),
    serialHand: serial, barUps: moves.filter(x => x.part[0] === "B" && x.by < 0).length, pegsReRaisedFromDown: hand.path.slice(1).reduce((a, t, k) => a + m.rows[hand.path[k] % m.nb].filter((b, j) => b === g.R - 1 && m.rows[t % m.nb][j] < b).length, 0),
    reversals: rev, farthestHand: ecc, moves: moves.map(x => x.part + (x.by > 0 ? "+" : "") + x.by), start: decode(m, hand.path[0]), end: decode(m, hand.hit) };
}
// Erase grooves no pin can ever reach; they only mislead.
function prune(g) {
  const q = quick(g), m = q.m, seen = Array.from({ length: g.W }, () => new Uint8Array(g.N * g.R));
  for (const s of q.comp.order) { const { w, b } = decode(m, s); for (let i = 0; i < g.W; i++) for (let j = 0; j < g.B; j++) seen[i][b[j] * g.N + mod(g.ang[j] - w[i], g.N)] = 1; }
  const H = g.H.map((h, i) => h.map((x, e) => { const r = Math.floor(e / g.N), c = e % g.N; return x && seen[i][e] && seen[i][r * g.N + mod(c + 1, g.N)] ? 1 : 0; }));
  const V = g.V.map((v, i) => v.map((x, e) => x && seen[i][e] && seen[i][e + g.N] ? 1 : 0));
  return { ...g, H, V };
}
const edges = g => g.H.concat(g.V).reduce((a, h) => a + h.reduce((x, y) => x + y, 0), 0);

// Feel term: long sweeps (clicks per hand move) and real choices (mean free directions over the component).
function sweep({ m, ups, d, comp }) {
  const k = bfs(m, ups, false, isDown(m)).d, st = stepper(m); let c = 0;
  for (const s of comp.order) for (let p = 0; p < m.W + m.B; p++) c += (st(s, p, 1) >= 0) + (st(s, p, -1) >= 0);
  return 3 * Math.min(k / d, 2.5) + 1.5 * Math.min(c / comp.order.length, 4);
}
// Annealed search. target = desired hand moves (Infinity: as deep as possible).
function anneal(size, seed, { target = Infinity, iters = 4000, density = 0.6, feel = 0 } = {}) {
  const { W, B, N, R } = size, rnd = rng(seed), ang = size.ang || Array.from({ length: B }, (_, j) => Math.round(j * N / B));
  const mk = () => Array.from({ length: W }, () => Array.from({ length: N * R }, () => rnd() < density ? 1 : 0));
  const g = { W, B, N, R, ang, H: mk(), V: mk().map(v => v.map((x, e) => e < N * (R - 1) ? x : 0)) };
  const val = () => { const q = quick(g); if (q.d < 0) { let low = 0; if (q.n) for (const s of q.comp.order) { const b = q.m.rows[s % q.m.nb]; low = Math.max(low, b.reduce((a, x) => a + x, 0)); } return -30 + low + Math.min(q.n, 200) / 100; } return (target < 1e9 ? -Math.abs(q.d - target) : q.d) + Math.min(2, Math.log10(q.n) * 0.6) - Math.max(0, q.ups.length - 1) * 0.05 + (feel && Math.abs(q.d - target) < 3 ? feel * sweep(q) : 0); };
  let cur = val(), best = cur, bg = null; const copy = () => ({ ...g, H: g.H.map(x => x.slice()), V: g.V.map(x => x.slice()) });
  bg = copy();
  for (let k = 0; k < iters; k++) {
    const T = 1.5 * (1 - k / iters) + 0.05, n = 1 + Math.floor(rnd() * 3), und = [];
    for (let z = 0; z < n; z++) { const i = Math.floor(rnd() * W), A = rnd() < 0.5 ? g.H[i] : g.V[i], e = Math.floor(rnd() * N * (A === g.V[i] ? R - 1 : R)); A[e] ^= 1; und.push([A, e]); }
    const v = val();
    if (v >= cur || rnd() < Math.exp((v - cur) / T)) { cur = v; if (v > best) { best = v; bg = copy(); } } else for (const [A, e] of und.reverse()) A[e] ^= 1;
  }
  return quick(bg).d < 0 ? null : prune(bg);
}
const toJSON = (g, extra = {}) => ({ variant: "lantern-b", wheels: g.W, bars: g.B, columns: g.N, rows: g.R, barAngles: g.ang,
  convention: "state w[i] in 0..N-1, b[j] in 0..R-1 (0 = top, peg fully up). pin column = (barAngles[j]-w[i]) mod N, row = b[j]. edge = [[c,r],[c2,r2]]",
  start: { allBars: 0 }, win: { allBars: g.R - 1 },
  mazes: g.H.map((h, i) => ({ edges: [...h.flatMap((x, e) => x ? [[[e % g.N, Math.floor(e / g.N)], [(e + 1) % g.N, Math.floor(e / g.N)]]] : []), ...g.V[i].flatMap((x, e) => x ? [[[e % g.N, Math.floor(e / g.N)], [e % g.N, Math.floor(e / g.N) + 1]]] : [])] })), ...extra });
const fromJSON = j => { const g = { W: j.wheels, B: j.bars, N: j.columns, R: j.rows, ang: j.barAngles, H: [], V: [] }; for (const z of j.mazes) { const H = Array(g.N * g.R).fill(0), V = H.slice(); for (const [[c, r], [c2, r2]] of z.edges) (r === r2 ? H : V)[r * g.N + c] = 1; g.H.push(H); g.V.push(V); } return g; };
module.exports = { rng, compile, stepper, bfs, quick, analyse, removal, anneal, prune, edges, toJSON, fromJSON, decode, cellOpen, mod, isUp, isDown };

// One kit size for every level: 2 wheels, 3 front bars two columns (60 degrees) apart, 12 columns, 4 rows.
const KIT = { W: 2, B: 3, N: 12, R: 4, ang: [0, 2, 4] };
const LEVELS = [{ name: "Easy", target: 7 }, { name: "Medium", target: 16 }, { name: "Hard", target: 30 }, { name: "Expert", target: 50 }];
// A board is kept only if it hits the level's hand-move count exactly, every wheel and bar is needed, and it does not split.
function passes(a, l) {
  if (!a || a.hand !== LEVELS[l].target || a.independentGroups !== 1) return false;
  if (![...a.removalHand.wheels, ...a.removalHand.bars].every(d => d >= 0 && d <= Math.min(a.hand - 2, 0.85 * a.hand))) return false;
  return l === 0 ? a.serialHand === a.hand && a.farthestHand <= 24 : l === 1 ? a.pegsReRaisedFromDown + a.barUps >= 2 : a.pegsReRaisedFromDown >= 1;
}
function generate(seed, l, { keep = 2, tries = 12, iters = 2500 } = {}) {
  let best = null, n = 0, t = 0;
  for (; t < tries && n < keep; t++) {
    const g = anneal(KIT, (seed * 1000003 + l * 7919 + t * 104729) | 0, { target: LEVELS[l].target, feel: 1, iters });
    const a = g && analyse(g); if (!passes(a, l)) continue;
    n++; const s = 3 * Math.min(a.clicks / a.hand, 2.5) + 1.5 * a.meanBranching + a.pegsReRaisedFromDown * 0.3 - 5 * a.deadEnds / a.component;
    if (!best || s > best.s) best = { g, a, s };
  }
  return best && { board: best.g, stats: best.a, seed, level: LEVELS[l].name, tries: t };
}
Object.assign(module.exports, { KIT, LEVELS, passes, generate });
