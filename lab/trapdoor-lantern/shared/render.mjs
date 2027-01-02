#!/usr/bin/env node
// render.mjs - studio renders of STL parts with headless Chrome + three.js (software GL). See README.md.
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import http from 'node:http';
import { spawn, execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.resolve(HERE, '..');
let live = false;            // once Chrome runs, errors must unwind so it gets closed
const die = (m) => { if (live) throw new Error(m); console.error('ERROR ' + m); process.exit(2); };
const argv = process.argv.slice(2), opt = {}, pos = [];
for (let i = 0; i < argv.length; i++) {
  if (!argv[i].startsWith('--')) pos.push(argv[i]);
  else opt[argv[i].slice(2)] = argv[i + 1] && !argv[i + 1].startsWith('--') ? argv[++i] : true;
}
if (!pos[0]) die('usage: node render.mjs scene.json|STL_FOLDER [--out DIR] [--only shotname] [--samples N] [--size WxH] [--no-anim]');

const PALETTE = ['#e8503a', '#2f7de1', '#f4b928', '#25a77c', '#8657d6', '#f2efe8', '#3a3f4b', '#ef86a8'];
let scene, base;
if (fs.statSync(pos[0], { throwIfNoEntry: false })?.isDirectory()) { base = path.resolve(pos[0]); scene = { dir: '.' }; }
else { try { scene = JSON.parse(fs.readFileSync(pos[0], 'utf8')); } catch (e) { die(`${pos[0]}: ${e.message}`); } base = path.dirname(path.resolve(pos[0])); }
const dir = path.resolve(base, scene.dir ?? '.');
const motionFile = scene.motion ? path.resolve(base, scene.motion) : path.join(dir, 'motion.json');
if (scene.motion && !fs.existsSync(motionFile)) die(`no ${motionFile}`);
const motion = fs.existsSync(motionFile) ? JSON.parse(fs.readFileSync(motionFile, 'utf8')) : {};

// parts: style from the scene laid over the file list from motion.json or the folder
const files = motion.parts ?? Object.fromEntries(fs.readdirSync(dir).filter(f => /\.stl$/i.test(f)).sort().map(f => [f.slice(0, -4), f]));
const parts = {};
for (const [n, f] of Object.entries(files)) parts[n] = { file: f };
for (const [n, s] of Object.entries(scene.parts ?? {})) {
  const style = typeof s === 'string' ? { color: s } : s;
  if (!parts[n] && !style.file) die(`scene styles unknown part '${n}' (have ${Object.keys(parts)})`);
  parts[n] = { ...parts[n], ...style };
}
if (!Object.keys(parts).length) die(`no STL parts in ${dir}`);
Object.values(parts).forEach((p, i) => { p.color ??= PALETTE[i % PALETTE.length]; });

const states = new Map([...(motion.states ?? []), ...(scene.states ?? [])].map(s => [s.label, s.poses ?? {}]));
const posesOf = (s) => {
  if (s == null) return {};
  if (typeof s !== 'string') { for (const n of Object.keys(s)) if (!parts[n]) die(`pose for unknown part '${n}'`); return s; }
  if (!states.has(s)) die(`unknown state '${s}' (have ${[...states.keys()]})`);
  return states.get(s);
};

// real capped section cuts: clip {normal, offset} keeps the side where p.normal >= offset (part's own coordinates)
let M3;
async function loadPart(n, p) {
  const buf = fs.readFileSync(path.resolve(dir, p.file));
  const ascii = buf.length < 84 || buf.readUInt32LE(80) * 50 + 84 !== buf.length;
  let v;
  if (ascii) {
    v = new Float32Array([...buf.toString('latin1').matchAll(/vertex\s+(\S+)\s+(\S+)\s+(\S+)/g)].flatMap(m => [+m[1], +m[2], +m[3]]));
  } else {
    const t = buf.readUInt32LE(80); v = new Float32Array(t * 9);
    for (let i = 0; i < t; i++) for (let k = 0; k < 9; k++) v[i * 9 + k] = buf.readFloatLE(84 + i * 50 + 12 + k * 4);
  }
  if (!v.length) die(`${p.file}: no triangles`);
  if (p.clip) {
    if (!M3) { M3 = await (await import('manifold-3d')).default(); M3.setup(); }
    // STL is triangle soup: weld equal corners first
    const seen = new Map(), vp = [], tri = new Uint32Array(v.length / 3);
    for (let i = 0; i < tri.length; i++) {
      const k = `${v[i * 3]},${v[i * 3 + 1]},${v[i * 3 + 2]}`;
      if (!seen.has(k)) { seen.set(k, vp.length / 3); vp.push(v[i * 3], v[i * 3 + 1], v[i * 3 + 2]); }
      tri[i] = seen.get(k);
    }
    const mesh = new M3.Mesh({ numProp: 3, vertProperties: Float32Array.from(vp), triVerts: tri });
    let solid; try { solid = new M3.Manifold(mesh); } catch (e) { die(`clip '${n}': STL is not a closed solid (${e.message})`); }
    const L = Math.hypot(...p.clip.normal);
    const c = solid.trimByPlane(p.clip.normal.map(x => x / L), (p.clip.offset ?? 0) / L).getMesh();
    if (!c.triVerts.length) die(`clip removes all of '${n}'`);
    v = new Float32Array(c.triVerts.length * 3);
    c.triVerts.forEach((i, k) => { for (let a = 0; a < 3; a++) v[k * 3 + a] = c.vertProperties[i * c.numProp + a]; });
  }
  return Buffer.from(v.buffer);
}
const geo = {};
for (const [n, p] of Object.entries(parts)) geo[n] = await loadPart(n, p);

const PAGE = `<!doctype html><meta charset=utf8><style>body{margin:0}</style>
<script type=importmap>{"imports":{"three":"/three/build/three.module.js","three/addons/":"/three/examples/jsm/"}}</script>
<script type=module src=/page.js></script>`;
const server = http.createServer((q, r) => {
  const u = decodeURIComponent(q.url.split('?')[0]);
  const send = (b, t) => { r.writeHead(200, { 'content-type': t }); r.end(b); };
  if (u === '/') return send(PAGE, 'text/html');
  if (u === '/page.js') return send(fs.readFileSync(path.join(HERE, 'render_page.js')), 'text/javascript');
  if (u === '/parts.json') return send(JSON.stringify(parts), 'application/json');
  if (u.startsWith('/geo/') && geo[u.slice(5)]) return send(geo[u.slice(5)], 'application/octet-stream');
  const f = path.join(ROOT, 'node_modules', path.normalize(u));
  if (u.startsWith('/three/') && f.startsWith(path.join(ROOT, 'node_modules/three/')) && fs.existsSync(f)) return send(fs.readFileSync(f), 'text/javascript');
  r.writeHead(404); r.end();
});
await new Promise(k => server.listen(0, '127.0.0.1', k));

const prof = fs.mkdtempSync(path.join(os.tmpdir(), 'render-'));
const chrome = spawn('google-chrome', ['--headless=new', '--no-sandbox', '--disable-dev-shm-usage', '--use-angle=swiftshader', '--enable-unsafe-swiftshader',
  '--ignore-gpu-blocklist', '--no-first-run', '--no-proxy-server', '--disable-background-networking', '--disable-component-update', '--remote-debugging-port=0', `--user-data-dir=${prof}`, 'about:blank'], { stdio: ['ignore', 'ignore', 'pipe'] });
live = true;
let done = false;
const quit = (code) => { if (done) return; done = true; server.close(); chrome.once('exit', () => { fs.rmSync(prof, { recursive: true, force: true, maxRetries: 5, retryDelay: 100 }); process.exit(code); }); chrome.kill(); setTimeout(() => process.exit(code), 4000); };
process.on('SIGINT', () => quit(130)); process.on('SIGTERM', () => quit(143));

try {
  const wsUrl = await new Promise((ok, no) => {
    let s = ''; const t = setTimeout(() => no(new Error('Chrome did not start: ' + s.slice(-500))), 30000);
    chrome.stderr.on('data', d => { s += d; const m = s.match(/ws:\/\/\S+/); if (m) { clearTimeout(t); ok(m[0]); } });
  });
  const port = new URL(wsUrl).port;
  const page = (await (await fetch(`http://127.0.0.1:${port}/json`)).json()).find(t => t.type === 'page');
  const ws = new WebSocket(page.webSocketDebuggerUrl);
  await new Promise((ok, no) => { ws.onopen = ok; ws.onerror = no; });
  let id = 0; const wait = new Map(), log = [];
  ws.onmessage = (e) => {
    const m = JSON.parse(e.data);
    if (m.id) { const [ok, no] = wait.get(m.id); wait.delete(m.id); m.error ? no(new Error(m.error.message)) : ok(m.result); }
    else if (m.method === 'Runtime.exceptionThrown') log.push(m.params.exceptionDetails.exception?.description ?? m.params.exceptionDetails.text);
    else if (m.method === 'Runtime.consoleAPICalled' && m.params.type === 'error') log.push(m.params.args.map(a => a.value ?? a.description).join(' '));
  };
  const cdp = (method, params = {}) => new Promise((ok, no) => { wait.set(++id, [ok, no]); ws.send(JSON.stringify({ id, method, params })); });
  const js = async (expression) => {
    const r = await cdp('Runtime.evaluate', { expression, awaitPromise: true, returnByValue: true });
    if (r.exceptionDetails) throw new Error(r.exceptionDetails.exception?.description ?? r.exceptionDetails.text);
    return r.result.value;
  };
  await cdp('Runtime.enable'); await cdp('Page.enable');
  await cdp('Page.navigate', { url: `http://127.0.0.1:${server.address().port}/` });
  for (let i = 0; !(await js('!!window.ready')); i++) { if (log.length || i > 300) throw new Error('page failed: ' + (log[0] ?? 'timeout')); await new Promise(k => setTimeout(k, 100)); }

  const out = path.resolve(opt.out === undefined || opt.out === true ? path.join(base, 'renders') : opt.out);
  fs.mkdirSync(out, { recursive: true });
  const size = opt.size ? opt.size.split('x').map(Number) : scene.size ?? [1600, 1100];
  const common = { size, background: scene.background, camera: scene.camera, exposure: scene.exposure, edges: scene.edges, samples: +(opt.samples ?? scene.samples ?? 64) };
  const snap = async (o, file) => {
    const url = await js(`window.shoot(${JSON.stringify(o)})`);
    if (log.length) throw new Error(log[0]);
    fs.writeFileSync(file, Buffer.from(url.split(',')[1], 'base64'));
  };
  const shots = (scene.shots ?? (scene.animation && !opt['still'] ? [] : [{ name: 'still' }])).filter(s => !opt.only || s.name === opt.only);
  for (const s of shots) {
    const t = Date.now(), f = path.join(out, `${s.name}.png`);
    await snap({ ...common, ...s, samples: +(opt.samples ?? s.samples ?? common.samples), camera: { ...scene.camera, ...s.camera }, from: posesOf(s.state), to: posesOf(s.state), f: 0 }, f);
    console.log(`${f}  ${((Date.now() - t) / 1000).toFixed(1)}s`);
  }
  const A = scene.animation;
  if (A && !opt['no-anim'] && (!opt.only || opt.only === 'animation')) {
    const name = A.name ?? 'animation', fr = path.join(out, `${name}_frames`);
    fs.rmSync(fr, { recursive: true, force: true }); fs.mkdirSync(fr);
    const seq = A.states.map(posesOf), steps = A.steps ?? 12, hold = A.hold ?? 4, plan = [];
    for (let i = 0; i < seq.length; i++) {
      for (let k = 0; k < hold; k++) plan.push([seq[i], seq[i], 0]);
      if (i < seq.length - 1) for (let k = 1; k < steps; k++) { const x = k / steps; plan.push([seq[i], seq[i + 1], x * x * (3 - 2 * x)]); }
    }
    // frame every part over the whole animation once, so the camera does not breathe
    const t = Date.now(), cam = { ...scene.camera, ...A.camera }, asz = opt.size ? size : A.size ?? [800, 560], smp = +(opt.samples ?? A.samples ?? 20);
    for (let i = 0; i < plan.length; i++) {
      const [from, to, f] = plan[i];
      if (i && !A.orbit && from === to && plan[i - 1][0] === from && plan[i - 1][1] === to) { fs.copyFileSync(path.join(fr, `${String(i - 1).padStart(4, '0')}.png`), path.join(fr, `${String(i).padStart(4, '0')}.png`)); continue; }
      await snap({ ...common, ...A, size: asz, samples: smp, camera: { ...cam, azimuth: (cam.azimuth ?? -35) + (A.orbit ?? 0) * i / plan.length }, from, to, f, fitAll: seq }, path.join(fr, `${String(i).padStart(4, '0')}.png`));
    }
    const fps = String(A.fps ?? 20), inp = ['-y', '-loglevel', 'error', '-framerate', fps, '-i', path.join(fr, '%04d.png')];
    for (const kind of [A.format ?? 'gif'].flat()) {
      if (kind === 'frames') continue;
      const f = path.join(out, `${name}.${kind === 'apng' ? 'png' : kind}`);
      const how = { gif: ['-vf', 'split[a][b];[a]palettegen=stats_mode=full[p];[b][p]paletteuse=dither=sierra2_4a', '-loop', '0'], apng: ['-f', 'apng', '-plays', '0'], mp4: ['-pix_fmt', 'yuv420p', '-crf', '18'] }[kind];
      if (!how) throw new Error(`unknown animation format ${kind}`);
      execFileSync('ffmpeg', [...inp, ...how, f]);
      console.log(`${f}  ${plan.length} frames  ${((Date.now() - t) / 1000).toFixed(1)}s`);
    }
    if (!A.keepFrames && ![A.format ?? 'gif'].flat().includes('frames')) fs.rmSync(fr, { recursive: true });
  }
  quit(0);
} catch (e) { console.error('ERROR ' + e.message); quit(1); }
