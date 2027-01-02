/* node test_page.js [outdir]  Drives index.html in headless Chrome over file:// with real mouse and key events. */
"use strict";
const { spawn } = require("child_process"), fs = require("fs"), path = require("path"), os = require("os");
const out = process.argv[2] || fs.mkdtempSync(path.join(os.tmpdir(), "gem-")); fs.mkdirSync(out, { recursive: true });
const port = 9300 + process.pid % 500, wait = ms => new Promise(r => setTimeout(r, ms));
const chrome = spawn("google-chrome", ["--headless=new", "--no-sandbox", "--use-angle=swiftshader", "--enable-unsafe-swiftshader", "--remote-debugging-port=" + port, "--user-data-dir=" + fs.mkdtempSync(path.join(os.tmpdir(), "prof-")), "about:blank"], { stdio: "ignore" });
const fails = [], logs = []; const ok = (c, t) => { console.log(c ? "ok  " : "FAIL", t); if (!c) fails.push(t); };
(async () => {
  let tabs; for (let i = 0; i < 60 && !tabs; i++) { await wait(200); tabs = await fetch(`http://127.0.0.1:${port}/json`).then(r => r.json()).catch(() => null); }
  const ws = new WebSocket(tabs.find(t => t.type === "page").webSocketDebuggerUrl), pend = new Map(); let id = 0; await new Promise(r => ws.onopen = r);
  ws.onmessage = e => { const m = JSON.parse(e.data); if (m.id) { pend.get(m.id)(m.result || m.error); pend.delete(m.id); } else if (m.method === "Runtime.exceptionThrown") logs.push("EXC " + (m.params.exceptionDetails.exception?.description || m.params.exceptionDetails.text)); else if (m.method === "Log.entryAdded") { if (!/GL Driver Message/.test(m.params.entry.text)) logs.push(m.params.entry.level + " " + m.params.entry.text); } else if (m.method === "Runtime.consoleAPICalled") logs.push(m.params.type + " " + m.params.args.map(a => a.value || a.description).join(" ")); else if (m.method === "Network.requestWillBeSent" && !/^(file|data):/.test(m.params.request.url)) logs.push("NETWORK " + m.params.request.url); };
  const cdp = (method, params = {}) => new Promise(r => { pend.set(++id, r); ws.send(JSON.stringify({ id, method, params })); });
  const ev = async x => (await cdp("Runtime.evaluate", { expression: x, returnByValue: true, awaitPromise: true })).result?.value, st = () => ev("__gemfall.state");
  const shot = async n => { await wait(250); const r = await cdp("Page.captureScreenshot", { format: "png" }); fs.writeFileSync(path.join(out, n + ".png"), Buffer.from(r.data, "base64")); };
  const size = (w, h, m = false) => cdp("Emulation.setDeviceMetricsOverride", { width: w, height: h, deviceScaleFactor: 1, mobile: m });
  const idle = async () => { for (let i = 0; i < 200; i++) { const s = await st(); if (s && !s.busy && !s.tweens) return s; await wait(40); } throw new Error("never idle " + JSON.stringify(await st())); };
  const mouse = (type, x, y) => cdp("Input.dispatchMouseEvent", { type, x, y, button: type === "mouseMoved" ? "none" : "left", buttons: type === "mouseReleased" ? 0 : 1, clickCount: 1, pointerType: "mouse" });
  const dragBy = async (p, dx, dy, up = 0, hold) => { const g = await ev(`__gemfall.where(${p})`); if (!g) { fails.push("cannot grab part " + p); console.log("FAIL cannot grab part", p); return st(); } const [x, y] = g; await mouse("mousePressed", x, y); for (let k = 1; k <= 8; k++) { await mouse("mouseMoved", x + dx * k / 8, y + dy * k / 8); await wait(20); } if (hold) await hold(); await mouse("mouseReleased", x + dx, y + dy); return idle(); };
  const KEY = { 1: ["ArrowRight", 39], "-1": ["ArrowLeft", 37], u: ["ArrowUp", 38], d: ["ArrowDown", 40], tab: ["Tab", 9] };
  const tap = async k => { const [key, code] = KEY[k]; await cdp("Input.dispatchKeyEvent", { type: "keyDown", key, code: key, windowsVirtualKeyCode: code }); await cdp("Input.dispatchKeyEvent", { type: "keyUp", key, code: key, windowsVirtualKeyCode: code }); };
  const url = "file://" + path.join(__dirname, "index.html"), pick = async (l, n) => { await ev(`(()=>{const a=document.getElementById("level");a.value=${l};a.onchange({target:a});const b=document.getElementById("puzzle");b.value=${n};b.onchange({target:b});})()`); return idle(); };
  for (const d of ["Page", "Runtime", "Log", "Network"]) await cdp(d + ".enable");
  await size(1280, 800); await cdp("Page.navigate", { url }); await wait(2500); await idle(); await shot("desktop-start");

  // keyboard: play the shortest route of every puzzle to a win
  const plan = await ev("JSON.stringify([0,1,2,3].map(l=>document.getElementById('level').options[l]?.textContent))"); console.log("levels", plan);
  for (let l = 0; l < (process.env.QUICK ? 1 : 4); l++) for (let n = 0; n < (process.env.ALL ? 4 : 1); n++) { let s = await pick(l, n); const r = await ev("__gemfall.solve()");
    for (const m of r.moves) { await ev(`document.querySelectorAll("#parts>div")[${m.p}].focus()`); for (let k = 0; k < m.k; k++) { await tap(m.p < 4 ? m.dir : m.dir > 0 ? "u" : "d"); s = await idle(); } }
    ok(s.won && s.S[7] === 4 && s.moves === r.dist, `keyboard win, level ${l} puzzle ${n + 1}: ${s.moves} moves, minimum ${r.dist}`); if (!l && !n) await shot("desktop-win"); }

  // mouse: same easy puzzle by dragging, orbiting nothing by hand
  let s = await pick(0, 1); let r = await ev("__gemfall.solve()");
  for (let guard = 0; guard < 20 && !s.won; guard++) { r = await ev("__gemfall.solve()"); const m = r.moves[0];
    if (m.p > 3) { await ev(`document.querySelectorAll("#parts>div")[${m.p}].focus()`); await idle(); }
    const before = s.S.join(); s = await dragBy(m.p, m.p < 4 ? m.dir * 105 : 0, m.p < 4 ? 0 : -m.dir * 7 * 3.1); if (s.S.join() === before) console.log("   drag did nothing", m, before); }
  ok(s.won, "mouse-only win in " + s.moves + " moves, minimum " + s.L.min);

  // a blocked move stays blocked, by drag and by key
  for (const [l, n] of [[1, 0], [2, 0], [3, 1]]) { s = await pick(l, n); const L = s.L, G = require("./src/logic.js"); let found = null; for (let p = 0; p < 7 && !found; p++) for (const d of [1, -1]) { const q = [...s.S]; q[p] += d; if (p > 3 && (q[p] < 0 || q[p] > 2)) continue; if (G.clashes(L, q, p).length) { found = [p, d]; break; } }
    if (!found) continue; const [p, d] = found, was = s.S.join(); if (p > 3) { await ev(`document.querySelectorAll("#parts>div")[${p}].focus()`); await idle(); } let mid;
    s = await dragBy(p, p < 4 ? d * 260 : 0, p < 4 ? 0 : -d * 150, 0, async () => { mid = await st(); await shot("blocked-" + l); });
    ok(Math.abs(mid.val[p] - s.S[p]) <= .2501 && mid.flash && s.S.join() === was && s.moves === 0, `blocked drag level ${l}, part ${p} dir ${d}: reached ${mid.val[p].toFixed(3)} clicks, flash ${mid.flash}, state unchanged`);
    await ev(`document.querySelectorAll("#parts>div")[${p}].focus()`); await tap(p < 4 ? d : d > 0 ? "u" : "d"); s = await idle(); ok(s.S.join() === was && s.moves === 0, "blocked key press leaves it where it was: " + await ev("document.getElementById('say').textContent")); }

  // hint, undo, reload
  s = await pick(1, 2); await ev("document.getElementById('hint').click()"); await idle(); await shot("hint"); await ev("document.getElementById('hint').click()"); const h1 = await idle(); ok(h1.moves === 1, "hint carries out one move"); await ev("document.getElementById('hint').click();document.getElementById('hint').click()"); const h2 = await idle();
  await cdp("Page.reload"); await wait(2500); s = await idle(); ok(s.S.join() === h2.S.join() && s.moves === h2.moves, "state survives a reload"); await ev("document.getElementById('undo').click();document.getElementById('undo').click()"); s = await idle(); ok(s.moves === 0 && s.S.slice(0, 7).every(v => !v), "undo returns to the start");
  await ev("document.activeElement.blur()"); await tap("tab"); ok(await ev("document.activeElement.getAttribute('role')") === "slider", "Tab selects a part first"); await shot("selected");
  // orbit
  const a0 = (await st()).az; await mouse("mousePressed", 60, 400); await mouse("mouseMoved", 160, 380); await mouse("mouseReleased", 160, 380); ok((await st()).az !== a0, "dragging empty space looks around"); await ev("document.getElementById('help').click()"); await shot("help"); await ev("document.getElementById('close').click()");
  // phone, dark, reduced motion
  await size(390, 800, true); await pick(2, 1); await shot("phone"); ok(await ev("document.documentElement.scrollWidth<=390"), "no sideways scroll at 390"); ok(await ev("[...document.querySelectorAll('button,select')].filter(b=>b.offsetParent).every(b=>b.getBoundingClientRect().height>=44)"), "targets at least 44 px");
  s = await idle(); { const q = s.L, G = require("./src/logic.js"); let pd = null; for (let p = 0; p < 4 && !pd; p++) for (const d of [1, -1]) { const t = [...s.S]; t[p] += d; if (!G.clashes(q, t, p).length) { pd = [p, d]; break; } } const [x, y] = await ev(`__gemfall.where(${pd[0]})`), T = (type, x2) => cdp("Input.dispatchTouchEvent", { type, touchPoints: type === "touchEnd" ? [] : [{ x: x2, y }] }); await T("touchStart", x); for (let k = 1; k <= 6; k++) await T("touchMove", x + pd[1] * 9 * k); await T("touchEnd"); const u = await idle(); ok(u.S[pd[0]] !== s.S[pd[0]] && u.moves === 1, "a finger turns a wheel on the phone"); }
  await cdp("Emulation.setEmulatedMedia", { features: [{ name: "prefers-color-scheme", value: "dark" }, { name: "prefers-reduced-motion", value: "reduce" }] }); await wait(300); await shot("phone-dark"); await size(1280, 800); await shot("desktop-dark"); r = await ev("__gemfall.solve()"); for (const m of r.moves) { await ev("document.getElementById('hint').click();document.getElementById('hint').click()"); s = await idle(); } ok(s.won, "hints alone reach a win with reduced motion, " + s.moves + " moves"); await shot("desktop-dark-win");
  // sandboxed frame without storage
  const wrap = path.join(out, "frame.html"); fs.writeFileSync(wrap, `<body style="margin:0"><iframe sandbox="allow-scripts" style="border:0;width:1280px;height:800px" src="${url}"></iframe>`); await cdp("Page.navigate", { url: "file://" + wrap }); await wait(4000); await shot("sandbox");
  ok(!logs.length, "no console output, errors or network requests " + logs.slice(0, 5).join(" | ")); console.log(fails.length ? fails.length + " FAILED" : "all passed", out); ws.close();
})().catch(e => { console.error(e, logs); fails.push(1); }).finally(() => { chrome.kill(); process.exitCode = fails.length ? 1 : 0; });
