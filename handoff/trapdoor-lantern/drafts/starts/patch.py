p='starts.js';s=open(p).read()
a=s.index("\n// How new start a is to somebody"); b=s.index("\n// A graded list of starts.")
s=s[:a]+'''
// How new start a is to somebody who has just solved start b, from 0 to 1. The smaller of two numbers:
//   ground: moves until a's marble can first be in a state that the solution shown for b passes, over a's hand moves;
//   order:  unlike() of the two solutions shown, which compares the order of parts and falls.
// survey() works it out for all pairs of starts: fresh[b][a]. With strict = true, ground counts every state on any shortest solution of b.
function survey(B, strict = false) { const n = B.n, sol = B.pos.map((_, a) => solve(B, a)), fresh = sol.map(() => new Float32Array(n)); for (let b = 0; b < n; b++) { if (B.start[b] === OUT) continue; const D = meet(B, strict ? onAnyShortest(B, b) : sol[b].states); for (let a = 0; a < n; a++) fresh[b][a] = B.start[a] === OUT ? 0 : D[B.start[a]] < 0 ? 1 : Math.min(1, D[B.start[a]] / B.hands[a]); }
  for (let b = 0; b < n; b++) for (let a = 0; a < b; a++) { const u = unlike(sol[a].word, sol[b].word); if (u < fresh[b][a]) fresh[b][a] = u; if (u < fresh[a][b]) fresh[a][b] = u; } return { sol, fresh }; }
// Newness of each card in a list, against all cards before it. The first card counts 1. The sum is what the list is worth, in whole puzzles.
const newness = (S, list) => list.map((a, k) => list.slice(0, k).reduce((m, b) => Math.min(m, S.fresh[b][a]), 1));
'''+s[b:]
s=s.replace("fresh: .2, price: .02","fresh: .1, price: .02")
s=s.replace("\nconst api = {",'''
// One shortest way, marble out, from position a to b: moves [part, signed clicks].
function route(B, a, b) { const D = spread(B, b), r = []; while (a !== b) { let best = null; for (const [p, d, stops] of B.slides[a]) stops.forEach((c, k) => { if (D[c] === D[a] - 1 && (!best || k + 1 < Math.abs(best[0][1]))) best = [[p, d * (k + 1)], c]; }); r.push(best[0]); a = best[1]; } return r; }

// Longest run of ever harder starts in which each start is the place where a shortest solution of the one before ended, or lies at most
// `set` moves from there, every differing part touched once. Ties go to the run whose endings are most common among shortest solutions.
// The first start is the assembled position or at most `first` such moves from it. Gives [{at, share}], share = part of the shortest
// solutions of the start before that end where the next start is set from.
function chain(B, set = 0, first = 4) { const memo = new Map(), near = new Map(), around = (a, m) => { const k = a + ":" + m; if (!near.has(k)) { const D = spread(B, a); near.set(k, B.pos.map((_, b) => b).filter(b => D[b] <= m && D[b] === changed(B, a, b) && B.start[b] !== OUT)); } return near.get(k); };
  const run = a => { if (memo.has(a)) return memo.get(a); let best = { n: 1, p: 1, next: null, share: 1 }; for (const [e, share] of ends(B, a)) for (const b of around(e, set)) { if (B.hands[b] <= B.hands[a]) continue; const r = run(b), p = r.p * share; if (r.n + 1 > best.n || (r.n + 1 === best.n && p > best.p + 1e-12)) best = { n: r.n + 1, p, next: b, share }; } memo.set(a, best); return best; };
  let top = null, at = 0; for (const a of around(0, first)) { const r = run(a); if (!top || r.n > top.n || (r.n === top.n && r.p > top.p + 1e-12)) { top = r; at = a; } }
  const out = [{ at, share: 1 }]; for (let r = top; r.next !== null; r = run(r.next)) out.push({ at: r.next, share: r.share }); return out; }
// Playing on for ever from the assembled position, each time by the shortest solution shown: the starts met before one comes back.
function playOn(B, S, a = 0) { const r = []; while (!r.includes(a)) { r.push(a); a = S.sol[a].end; } return r; }

// ---------- the card: the lantern seen from the door side and from above, floors drawn apart so that every hole shows
function card(B, a, { from = null, title = "", note = "" } = {}) {
  const L = B.layout, p = B.pos[a], R = 74, Q = .36, X = 130, hue = { body: "#3d4b5c", floor: "#f2bd2e", edge: "#b98a12", bar: "#2f55d4", red: "#d8332f", ink: "#26303b" }, dir = d => [Math.sin(d * Math.PI / 180), Math.cos(d * Math.PI / 180) * Q], r1 = v => +v.toFixed(1);
  const at = (d, r, y) => { const [u, v] = dir(d); return [r1(X + r * u), r1(y + r * v)]; }, fy = i => 148 + 62 * i, roofY = 82, baseY = fy(3) + 50, o = [], ell = (x, y, r, fill, more = "") => `<ellipse cx="${x}" cy="${y}" rx="${r1(r)}" ry="${r1(r * Q)}" fill="${fill}" ${more}/>`;
  const way = from === null || from === a ? [] : route(B, from, a), moved = q => way.filter(m => m[0] === q).reduce((t, m) => t + m[1], 0), place = g => 60 * mod(g - L.exit, N), side = j => 60 * (L.sites[j] - L.exit) - 30;
  const post = (j, y0, y1) => { const [x, y] = at(side(j), R + 9, 0); return `<rect x="${x - 5}" y="${r1(y + y0)}" width="10" height="${r1(y1 - y0)}" rx="1.5" fill="${hue.bar}"/>`; }, back = j => Math.cos(side(j) * Math.PI / 180) < 0;
  o.push(`<path d="M${X - R - 16} ${baseY}v26a${R + 16} ${r1((R + 16) * Q)} 0 0 0 ${2 * R + 32} 0v-26z" fill="#2c3744"/>`, ell(X, baseY, R + 16, hue.body)); // base
  { const [hx, hy] = at(0, 38, baseY), y = baseY + (R + 16) * Q; o.push(ell(hx, hy, 19, "#151b22"), `<path d="M${X - 17} ${r1(y + 25)}v-22l8-8h18l8 8v22z" fill="${hue.red}"/><path d="M${X - 9} ${r1(y + 20)}v-11l4-4h10l4 4v11z" fill="#151b22"/>`); } // the door marks the front
  for (let j = 0; j < J; j++) if (back(j)) o.push(post(j, roofY, baseY));
  for (let i = K - 1; i >= 0; i--) { const y = fy(i), d = place(L.pocket[i] + p[i]), [hx, hy] = at(d, 39, y), t = moved(i); o.push(`<path d="M${X - R} ${y}v7a${R} ${r1(R * Q)} 0 0 0 ${2 * R} 0v-7z" fill="${hue.edge}"/>`, ell(X, y, R, hue.floor), ell(hx, hy, 19.5, "#151b22"));
    const [u, v] = at(d, R, y), [u1, v1] = at(d - 5, R, y), [u2, v2] = at(d + 5, R, y), [w1, w2] = at(d, R - 11, y); o.push(`<path d="M${u1} ${v1}L${w1} ${w2}L${u2} ${v2}L${u} ${v}z" fill="#151b22"/>`); // rim tick in front of the hole
    if (t) { const s = t > 0 ? 1 : -1, x0 = X + s * (R + 31); for (let k = 0; k < Math.abs(t); k++) { const x = x0 + s * 8 * k; o.push(`<path d="M${x - s * 3} ${y - 2}l${s * 6} 7l${-s * 6} 7" fill="none" stroke="${hue.ink}" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/>`); } } }
  for (let j = 0; j < J; j++) if (!back(j)) o.push(post(j, roofY, baseY));
  { const d = place(L.top === undefined ? L.pocket[0] : L.top), [hx, hy] = at(d, 39, roofY), h = [0, 1, 2], head = j => { const [x, y] = at(side(j), R + 9, roofY), b = p[K + j], t = moved(K + j); let s = ""; for (let k = 0; k <= b; k++) s += `<rect x="${x - 6}" y="${r1(y - 9 - 10 * k)}" width="12" height="9" rx="1.5" fill="${hue.bar}"/>`;
      for (let k = 0; k < Math.abs(t); k++) { const e = t > 0 ? -1 : 1, y0 = y - 18 - 10 * b - 8 * k; s += `<path d="M${x - 5} ${r1(y0 - 2 * e)}l5 ${4 * e}l5 ${-4 * e}" fill="none" stroke="${hue.ink}" stroke-width="3" stroke-linecap="round" stroke-linejoin="round"/>`; } return s; };
    o.push(`<path d="M${X - R - 16} ${roofY}v9a${R + 16} ${r1((R + 16) * Q)} 0 0 0 ${2 * R + 32} 0v-9z" fill="#2c3744"/>`, ell(X, roofY, R + 16, hue.body), h.filter(back).map(head).join(""), ell(hx, hy, 19, "#151b22"), `<circle cx="${hx}" cy="${r1(hy - 6)}" r="12.5" fill="${hue.red}"/><circle cx="${r1(hx - 4)}" cy="${r1(hy - 10)}" r="3.2" fill="#fff" opacity=".7"/>`, h.filter(j => !back(j)).map(head).join("")); }
  const esc = t => String(t).replace(/[&<>"]/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" }[c]));
  return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 260 ${r1(baseY + 104)}" role="img" aria-label="Start card"><rect x="1" y="1" width="258" height="${r1(baseY + 102)}" rx="14" fill="#fbf8f1" stroke="#d9d2c3"/>${o.join("")}<text x="18" y="${r1(baseY + 90)}" font-family="sans-serif" font-size="13" font-weight="700" fill="${hue.ink}">${esc(title)}</text><text x="242" y="${r1(baseY + 90)}" text-anchor="end" font-family="sans-serif" font-size="13" fill="${hue.ink}">${esc(note)}</text></svg>\n`; }

const api = {''')
s=s.replace("survey, deck, key","survey, newness, deck, route, chain, playOn, card, key")
open(p,'w').write(s)
