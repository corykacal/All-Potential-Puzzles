// Exact check of turning the box like a wheel: between two neighbouring stops both sides may pull, in any mix, and the other bars may be left half-way.
// Half cells are enough: a bar that is not on a cell touches the same cells wherever it is in between.
"use strict";
const {L, engine, rack, packs, rests, order} = require("./engine.js");
function wheel(E, turn, rounds = 2) {
  const {w, h, nx, ny, slot} = E, n = nx + ny, len = [], lane = [], size = [], wt = [];
  for (let i = 0; i < nx; i++) { len.push(E.xn[i]); lane.push(E.row[i]); } for (let j = 0; j < ny; j++) { len.push(E.yn[j]); lane.push(E.col[j]); }
  let total = 1; for (let i = n - 1; i >= 0; i--) { size[i] = 2 * ((i < nx ? w : h) - len[i]) + 1; wt[i] = total; total *= size[i]; }
  const a = new Int32Array(n), C = new Int32Array(h), D = new Int32Array(w), bits = new Uint8Array((total >> 3) + 1), mate = i => i > 0 && i !== nx && lane[i-1] === lane[i], mark = (T, i) => { const k = len[i] + (a[i] & 1), s = a[i] >> 1, b = 1 << lane[i]; for (let u = s; u < s + k; u++) T[u] |= b; };
  let X = -9, Y = -9; const span = 2 * w - 1, IN = span * (2 * h - 1);                        // the coin in half cells
  const open = v => { for (let i = n - 1; i >= 0; i--) { const q = Math.floor(v / size[i]); a[i] = v - q * size[i]; v = q; } C.fill(0); D.fill(0); for (let i = 0; i < nx; i++) mark(D, i); for (let j = nx; j < n; j++) mark(C, j); };
  const openCoin = v => { const c = Math.floor(v / total); open(v - c * total); X = c % span; Y = c / span | 0; };
  // C: columns that uprights touch in a row. D: rows that across bars touch in a column. The coin blocks as a bar of one cell in its own lane, and crosswise where it is.
  const coinC = (r, c) => X >= 0 && (Y & 1 ? (r === Y >> 1 || r === (Y >> 1) + 1) && c === X >> 1 : false), coinD = (c, r) => X >= 0 && (X & 1 ? (c === X >> 1 || c === (X >> 1) + 1) && r === Y >> 1 : false);
  const can = (i, up) => { const x = a[i], across = i < nx, T = across ? C : D, l = lane[i], far = 2 * ((across ? w : h) - len[i]);
    if (X >= 0 && (across ? Y === 2 * l : X === 2 * l)) { const at = across ? X : Y; if (up ? x + 2 * len[i] === at : at + 2 === x) return false; }
    if (up) { if (x === far || i + 1 < n && mate(i + 1) && a[i+1] === x + 2 * len[i]) return false; const c = (x >> 1) + len[i]; return x & 1 || !(T[l] >> c & 1) && !(across ? coinC(l, c) : coinD(l, c)); }
    if (!x || mate(i) && a[i-1] + 2 * len[i-1] === x) return false; const c = (x >> 1) - 1; return x & 1 || !(T[l] >> c & 1) && !(across ? coinC(l, c) : coinD(l, c)); };
  const roll = t => { if (t < 2) { if (Y & 1) return 0; const r = Y >> 1, d = t ? 1 : -1; if (t && X === span - 1) return r === slot ? 2 : 0; if (!t && !X) return 0; for (let i = 0; i < nx; i++) if (lane[i] === r && (t ? a[i] === X + 2 : a[i] + 2 * len[i] === X)) return 0; return X & 1 || !(C[r] >> (X >> 1) + d & 1) ? 1 : 0; }
    if (X & 1) return 0; const c = X >> 1, d = t > 2 ? 1 : -1; if (t > 2 ? Y === 2 * h - 2 : !Y) return 0; for (let j = nx; j < n; j++) if (lane[j] === c && (t > 2 ? a[j] === Y + 2 : a[j] + 2 * len[j] === Y)) return 0; return Y & 1 || !(D[c] >> (Y >> 1) + d & 1) ? 1 : 0; };
  // Everything at rest on side t, the bars of the other direction anywhere.
  const first = t => { const out = [], mine = t < 2 ? [0, nx] : [nx, n], other = t < 2 ? [nx, n] : [0, nx], T = t < 2 ? C : D, up = t & 1;
    const fill = (i, v) => { if (i === other[1]) return settle(up ? mine[1] - 1 : mine[0], v); for (let x = i > other[0] && mate(i) ? a[i-1] + 2 * len[i-1] : 0; x < size[i]; x++) { a[i] = x; const save = T.slice(); mark(T, i); fill(i + 1, v + x * wt[i]); T.set(save); } };
    const settle = (i, v) => { if (i < mine[0] || i >= mine[1]) { out.push(v); return; } let lo = 0, hi = size[i] - 1; if (up) { if (i + 1 < mine[1] && mate(i + 1)) hi = a[i+1] - 2 * len[i]; } else if (i > mine[0] && mate(i)) lo = a[i-1] + 2 * len[i-1];
      for (let x = lo + (lo & 1); x <= hi; x += 2) { const c = x >> 1, m = T[lane[i]]; if (m & (1 << len[i]) - 1 << c) continue; if (up ? x < hi && !(m >> c + len[i] & 1) : x > lo && !(m >> c - 1 & 1)) continue; a[i] = x; settle(up ? i - 1 : i + 1, v + x * wt[i]); } };
    C.fill(0); D.fill(0); fill(other[0], 0); return out; };
  let stack = new Int32Array(1 << 16), most = 0;
  const phase = (now, s, t) => { const all = [], rest = []; let top = 0; const add = v => { if (bits[v >> 3] >> (v & 7) & 1) return; bits[v >> 3] |= 1 << (v & 7); all.push(v); if (top === stack.length) { const b = new Int32Array(2 * top); b.set(stack); stack = b; } stack[top++] = v; };
    X = Y = -9; for (const v of now) add(v);
    while (top) { const v = stack[--top]; open(v); let still = true; for (const u of [s, t]) for (let i = u < 2 ? 0 : nx, e = u < 2 ? nx : n; i < e; i++) if (can(i, u & 1)) { add(v + (u & 1 ? wt[i] : -wt[i])); if (u === t) still = false; } if (still) rest.push(v); }
    for (const v of all) bits[v >> 3] = 0; most = Math.max(most, all.length); return rest; };
  /** The same with the coin inside. null when the coin can come out on the way. */
  const phaseCoin = (now, s, t) => { const all = new Set(now), todo = [...now], rest = []; while (todo.length) { const v = todo.pop(), add = u => { if (!all.has(u)) { all.add(u); todo.push(u); } }; openCoin(v); let still = true;
      for (const u of [s, t]) { for (let i = u < 2 ? 0 : nx, e = u < 2 ? nx : n; i < e; i++) if (can(i, u & 1)) { add(v + (u & 1 ? wt[i] : -wt[i])); if (u === t) still = false; } const g = roll(u); if (g === 2) return null; if (g) { add(v + (u < 2 ? 1 : span) * (u & 1 ? 1 : -1) * total); if (u === t) still = false; } } if (still) rest.push(v); } return rest; };
  /** Coin through the slot with the left side down. */
  const drop = now => { const out = new Set(); for (const v of now) { open(v); X = span + 1; Y = 2 * slot; if (C[slot] >> w - 1 & 1) return null; for (let i = 0; i < nx; i++) if (lane[i] === slot && a[i] + 2 * len[i] > 2 * w - 2) return null; X = span - 1; while (roll(0) === 1) X--; out.add(v + (Y * span + X) * total); } return [...out]; };
  let now = first(turn[1]); const sizes = [now.length]; for (let k = 2; k <= 4 * rounds; k++) { now = phase(now, turn[k + 3 & 3], turn[k & 3]); sizes.push(now.length); }
  const mem = new Map([["L", drop(now)]]), ring = s => "LRBF".indexOf(s);
  /** How many starts a word can give, 1 is safe, 0 when the coin cannot go in or can come out. */
  const after = word => { if (mem.has(word)) return mem.get(word); const was = after(word.slice(0, -1)), k = word.length, r = was && phaseCoin(was, ring(word[k - 2]), ring(word[k - 1])); mem.set(word, r); return r; };
  const show = v => { openCoin(v); return {coin: [X / 2, Y / 2], bars: Array.from(a, x => x / 2)}; };
  return {sizes, get most() { return most; }, starts: word => { const r = after(word); return r ? r.length : 0; }, one: word => show(after(word)[0])};
}
module.exports = {wheel};
if (require.main === module) {
  const [file, W0, spec] = process.argv.slice(2), W = +W0, E = engine(W, W, W - 1), [x, y] = spec.split("/"), X = packs(W, W, [...x].map(Number)), Y = packs(W, W, [...y].map(Number)), words = ["LB", "LF", "LBL", "LBR", "LBRF", "LBLF", "LBLB", "LBRFL", "LBLFR", "LBLBL", "LBRFLB"];
  for (const {id, marks} of JSON.parse(require("fs").readFileSync(file)).list) { let i = 0, j = 0; X[id / Y.length | 0].forEach((l, r) => l.forEach(n => { E.row[i] = r; E.xn[i] = n; i++; })); Y[id % Y.length].forEach((l, c) => l.forEach(n => { E.col[j] = c; E.yn[j] = n; j++; })); E.nx = i; E.ny = j; const t0 = Date.now(), r = wheel(E, order.cw), g = words.map(s => s + " " + r.starts(s) + (marks[s] ? "*" : "")); console.log(id, r.sizes.join(" "), "|", g.join(", "), "|", r.most, (Date.now() - t0) + " ms"); }
}
