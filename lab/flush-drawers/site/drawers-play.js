// Play Drawers by hand: take a drawer by its knob or a bar by its ring and pull.
// It follows the finger and stops where the plastic stops. A pull into a wall shows
// the pin and the wall that met, for that one bar only. While a piece is held, a ghost
// of its handle shows the stop where it will rest.
// The class makes its own row of buttons, so index.html needs only the script.
(() => {
  "use strict";
  const $ = id => document.getElementById(id), G = PuzzleGeometry, family = "drawers";
  const still = () => globalThis.matchMedia?.("(prefers-reduced-motion: reduce)").matches;
  const svg = (tag, more) => { const e = document.createElementNS("http://www.w3.org/2000/svg", tag); for (const k in more) e.setAttribute(k, more[k]); return e; };
  const cap = s => s[0].toUpperCase() + s.slice(1), ink = c => PuzzleViewer.paints[c] || c;
  const lean = .09; // how far past the last stop a piece gives, in stops

  class DrawersPlay {
    constructor(player, viewer) {
      this.player = player; this.viewer = viewer; this.frames = new WeakMap();
      const box = this.box = document.createElement("div");
      box.id = "drawersPanel"; box.hidden = true;
      box.innerHTML = '<div id="drawersPieces"></div><strong id="drawersCount"></strong><button id="drawersUndo">Undo</button><button id="drawersHint">Hint</button>' +
        '<button id="drawersShut">Shut everything</button><button id="drawersNext">Next lock</button>';
      $("turnPanel").after(box);
      const on = (id, act) => { box.querySelector("#" + id).onclick = act; };
      on("drawersUndo", () => this.undo()); on("drawersHint", () => this.hint());
      on("drawersShut", () => this.shut()); on("drawersNext", () => this.nextLock());
      // Closer in a wide window, further off on a phone, so the rings and the drawers stay in view.
      const {page} = PuzzleLab.engines.drawers, {canvas} = viewer, seen = page.view;
      Object.defineProperty(page, "view", {get: () => ({...seen, factor: Math.min(1.6, 1.15 * canvas.clientWidth / (Math.min(canvas.clientWidth, canvas.clientHeight) || 1))})});
      this.marks = svg("svg", {id: "drawersMarks", "aria-hidden": "true"});
      const stage = canvas.parentElement; stage.append(this.marks);
      // The stage hears a touch before the canvas does, so a pulled piece does not turn the view.
      const hear = (type, act) => stage.addEventListener(type, e => { if (this.active && e.target === viewer.canvas && act.call(this, e)) { e.stopPropagation(); e.preventDefault(); } }, true);
      hear("pointerdown", this.down); hear("pointermove", this.move);
      hear("pointerup", this.up); hear("pointercancel", this.up);
    }

    // ---- What the page calls ----------------------------------------------------
    render(r, view) {
      const mine = r.recipe.family === family;
      if (this.active) this.drop();
      this.active = mine && view === "try";
      this.box.hidden = !this.active; this.marks.style.display = this.active ? "" : "none";
      this.viewer.canvas.parentElement.classList.toggle("drawersStage", mine);
      if (!mine) { this.game = null; return false; }
      if (this.game !== r) {
        const again = this.game && JSON.stringify(this.game.layout) === JSON.stringify(r.layout);
        this.game = r; this.chest = r.chest;
        if (!again) this.attempt = new PuzzleLab.engines.drawers.Attempt(r.chest);
        this.address(); this.pieces();
        // A new chest opens ready to pull. The Start tab still shows the start.
        if (view === "start") queueMicrotask(() => $("views").querySelector('[data-val="try"]').click());
      }
      if (!this.active) return false;
      if (!this.frames.has(r)) this.frames.set(r, PuzzleRigPlay.prepare(r).frame);
      this.player.start({recipe: r.recipe, parts: r.parts, rig: r.rig, frame: this.frames.get(r), walkthrough: [{parts: r.parts, caption: ""}]});
      this.viewer.onProject = (project, scale) => { this.project = project; this.scale = scale; this.mark(); };
      this.at = this.attempt.state.at.slice(); this.lift = this.attempt.state.out ? this.chest.lifted : 0;
      this.draw(); this.status();
      return true;
    }
    // The kit and the level stay in the address, so a reload or a shared link opens the same lock.
    link(more = {}) {
      const {version, family, level, size, seed, params} = this.game.recipe;
      return "#" + encodeURIComponent(JSON.stringify({version, family, level, size, seed, params, ...more}));
    }
    address() { try { history.replaceState(null, "", this.link()); } catch {} }
    nextLock() {
      const {level, seed} = this.game.recipe;
      location.hash = this.link(level < 3 ? {level: level + 1} : {level: 0, seed: PuzzleLab.engines.drawers.nextSeed({}, seed)});
    }

    // ---- Picture ----------------------------------------------------------------
    draw() {
      const {index, place} = this.chest, poses = place(this.at, this.lift), old = this.posed || new Map();
      this.posed = new Map();
      const parts = this.game.parts.map(p => {
        const lit = this.lit !== undefined && this.lit === index.get(p.name), key = JSON.stringify(poses[p.name]) + lit;
        let mesh = old.get(p)?.key === key ? old.get(p).mesh : null;
        if (!mesh) { mesh = G.assemble(PuzzleRig.posed(p, poses[p.name])); if (lit) mesh.color = this.bright(p.color); }
        this.posed.set(p, {key, mesh});
        return mesh;
      });
      this.viewer.set(parts, this.frames.get(this.game));
    }
    bright(c) { return "#" + [1, 3, 5].map(k => Math.min(255, Math.round(parseInt(ink(c).slice(k, k + 2), 16) * 1.15 + 22)).toString(16).padStart(2, "0")).join(""); }
    color(i) { return ink(this.game.parts.find(p => p.name === this.chest.name[i]).color); }
    status(caption = "") {
      const {attempt: a} = this, n = a.count, moves = n + (n === 1 ? " move" : " moves");
      $("drawersCount").textContent = moves;
      $("drawersUndo").disabled = !a.history.length; $("drawersHint").disabled = a.state.out;
      $("drawersNext").classList.toggle("suggested", a.state.out);
      if (a.state.out) caption = "You freed the ruby in " + moves + ".";
      if ($("instruction").textContent !== caption) $("instruction").textContent = caption;
      const far = ["Shut", "One stop out", "Two stops out", "All the way out"];
      for (const e of $("drawersPieces").querySelectorAll("[data-where]"))
        e.textContent = far[Math.abs(a.state.at[e.dataset.where] - this.chest.design.start[e.dataset.where])];
    }
    /** Ghost, blocked pin and wall, or the arrow of a hint, drawn over the model. */
    mark() {
      const {marks, project, viewer: {canvas}} = this;
      marks.replaceChildren();
      if (!this.active || !project || !(this.hit || this.arrow || this.ghost)) return;
      marks.setAttribute("viewBox", "0 0 " + canvas.clientWidth + " " + canvas.clientHeight);
      Object.assign(marks.style, {left: canvas.offsetLeft + "px", top: canvas.offsetTop + "px", width: canvas.clientWidth + "px", height: canvas.clientHeight + "px"});
      const line = points => "M" + points.map(p => project(p).map(x => x.toFixed(1)).join()).join("L") + "Z";
      const shape = (points, fill, name) => { const d = line(points); marks.append(svg("path", {d, class: "edge"}), svg("path", {d, fill, class: name})); };
      const {q, nx} = this.chest;
      if (this.ghost) {
        const d = this.handle(this.ghost.i, this.ghost.to).map(line).join(""), g = svg("g", {class: "ghost"});
        g.append(svg("path", {d, class: "rim"}), svg("path", {d, fill: this.color(this.ghost.i), stroke: this.color(this.ghost.i)}));
        marks.append(g);
      }
      if (this.hit) for (const h of this.hit.hits) {
        const x = q.cx[h.drawer], y = q.cy[this.hit.bar] + q.sy * (h.v - (this.chest.m - 1) / 2) * q.pitch, z = q.top;
        // Seen from the bar the pin runs against the bar's own motion.
        const dx = -q.sx * h.du, dy = q.sy * h.dv, far = q.lane / 2 + 1.3, half = q.lane / 2 + 1.2;
        const wall = [[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([a, b]) => [x + dx * (far + a * 1.5) - dy * b * half, y + dy * (far + a * 1.5) + dx * b * half, z]);
        shape(Array.from({length: 20}, (_, k) => [x + q.pin / 2 * Math.cos(k * Math.PI / 10), y + q.pin / 2 * Math.sin(k * Math.PI / 10), z]), this.color(nx + h.drawer), "pin");
        shape(wall, this.color(this.hit.bar), "wall");
        const [cx, cy] = project([x + dx * 2, y + dy * 2, z]), r = Math.max(17, 8.5 * this.scale);
        marks.append(svg("circle", {cx, cy, r, class: "halo"}), svg("circle", {cx, cy, r, class: "ring"}));
      }
      if (this.arrow) {
        const [a, b] = this.arrow, p = project(a), e = project(b), l = Math.hypot(e[0] - p[0], e[1] - p[1]) || 1, u = [(e[0] - p[0]) / l, (e[1] - p[1]) / l];
        const at = (s, t) => [p[0] + u[0] * s - u[1] * t, p[1] + u[1] * s + u[0] * t].map(x => x.toFixed(1)).join();
        const d = "M" + [at(0, -4), at(l - 14, -4), at(l - 14, -11), at(l, 0), at(l - 14, 11), at(l - 14, 4), at(0, 4)].join("L") + "Z";
        marks.append(svg("path", {d, class: "edge"}), svg("path", {d, class: "arrow"}));
      }
    }
    /** The faces of piece i at a stop, cut off where the chest begins. So a ghost never shows a maze. */
    handle(i, to) {
      const {nx, place, name} = this.chest, part = this.game.parts.find(p => p.name === name[i]), box = this.box3 ||= new WeakMap();
      if (!box.has(this.game)) box.set(this.game, G.bounds(G.assemble(this.game.parts[this.chest.bodyAt]).v));
      const {lo, size} = box.get(this.game), {v, f} = G.assemble(PuzzleRig.posed(part, place(this.at.map((w, k) => k === i ? to : w))[part.name]));
      const k = i < nx ? 0 : 1, side = k ? -1 : this.chest.design.start[i] > 0 ? -1 : 1, edge = side < 0 ? lo[k] : lo[k] + size[k];
      const past = p => side * (p[k] - edge) > 0, trim = p => past(p) ? p : p.map((x, n) => n === k ? edge : x);
      // Only faces turned towards the viewer's side of the sheet, so the fill has one tone.
      return f.filter(t => t.some(n => past(v[n]))).map(t => t.map(n => trim(v[n]))).map(t => {
        const [a, b, c] = t.map(p => this.project(p));
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]) < 0 ? t : [t[0], t[2], t[1]];
      });
    }
    clear() { this.hit = this.arrow = this.ghost = null; this.lit = undefined; }

    // ---- Hand -------------------------------------------------------------------
    /** The piece under a point of the canvas: a number, "gem" or undefined. */
    under(e) {
      const b = this.viewer.canvas.getBoundingClientRect(), x = e.clientX - b.left, y = e.clientY - b.top;
      const at = (x, y) => this.chest.index.get(RigPlay.prototype.pick.call({viewer: this.viewer, game: {parts: this.game.parts}}, x, y));
      let i = at(x, y);
      // A finger is wide. Look a little around it.
      if (i === undefined && e.pointerType !== "mouse") for (let k = 0; k < 8 && i === undefined; k++) i = at(x + 13 * Math.cos(k * Math.PI / 4), y + 13 * Math.sin(k * Math.PI / 4));
      return i;
    }
    down(e) {
      if (this.held) { if (e.pointerId !== this.held.id) this.release(true); return false; }
      if (!e.isPrimary || e.button > 0 || this.attempt.state.out || !this.project) return false;
      const i = this.under(e);
      if (i === undefined) return false;
      this.finish(); this.clear();
      const [lo, hi] = i === "gem" ? [0, 0] : this.chest.reach(this.attempt.state.at, i);
      this.held = {id: e.pointerId, i, x: e.clientX, y: e.clientY, from: this.at[i], lo, hi, way: i === "gem" ? null : this.axis(i)};
      this.lit = i;
      try { this.viewer.canvas.setPointerCapture(e.pointerId); } catch {}
      this.viewer.canvas.style.cursor = "grabbing";
      this.status(); this.draw();
      return true;
    }
    /** One stop of piece i on the screen, in pixels. */
    axis(i) {
      const {q, nx} = this.chest, a = this.project([0, 0, 0]), b = this.project(i < nx ? [q.sx * q.pitch, 0, 0] : [0, q.sy * q.pitch, 0]);
      return [b[0] - a[0], b[1] - a[1]];
    }
    move(e) {
      const h = this.held;
      if (!h) { this.hover(e); return false; }
      if (e.pointerId !== h.id) return false;
      const dx = e.clientX - h.x, dy = e.clientY - h.y;
      h.pulled ||= Math.hypot(dx, dy) > 5;
      if (h.i === "gem") {
        // Held down by the cage it only gives a little.
        const free = this.chest.freed(this.attempt.state), up = -dy / (this.scale || 1);
        this.lift = Math.max(0, Math.min(free ? this.chest.lifted : .6, up));
        if (!free && up > 4) this.status("The ruby is under the cage.");
        this.draw();
        return true;
      }
      const to = h.from + (dx * h.way[0] + dy * h.way[1]) / (h.way[0] ** 2 + h.way[1] ** 2 || 1);
      this.at[h.i] = Math.max(h.lo - lean, Math.min(h.hi + lean, to));
      const way = to > h.hi + .2 ? 1 : to < h.lo - .2 ? -1 : 0, rest = this.rest();
      this.ghost = h.pulled && Math.abs(rest - this.at[h.i]) > .12 ? {i: h.i, to: rest} : null;
      if (way !== (h.hitting || 0)) { h.hitting = way; this.block(h.i, way); }
      this.draw();
      return true;
    }
    rest() { const h = this.held; return Math.max(h.lo, Math.min(h.hi, Math.round(this.at[h.i]))); }
    up(e) {
      if (!this.held || e.pointerId !== this.held.id) return false;
      this.release(e.type === "pointercancel");
      return true;
    }
    release(cancel) {
      const h = this.held;
      if (!h) return;
      const to = h.i === "gem" ? 0 : cancel ? h.from : this.rest(), said = this.hit ? $("instruction").textContent : "";
      this.held = null; this.lit = undefined; this.ghost = null; this.viewer.canvas.style.cursor = "";
      if (h.i === "gem") {
        if (!cancel && (!h.pulled || this.lift > 12)) this.take(); else this.glide();
        return;
      }
      this.attempt.slide(h.i, to);
      this.glide(); this.status(said);
    }
    drop() { if (this.held) this.release(true); this.finish(); this.clear(); }
    hover(e) {
      if (e.pointerType !== "mouse" || e.buttons || this.waiting) return;
      this.waiting = true;
      requestAnimationFrame(() => {
        this.waiting = false;
        if (this.active && !this.held) this.viewer.canvas.style.cursor = !this.attempt.state.out && this.under(e) !== undefined ? "grab" : "";
      });
    }
    /** Show what stops piece i, or clear the mark. */
    block(i, way) {
      this.hit = way ? this.chest.stop(this.attempt.state.at, i, way) : null;
      this.status(this.hit ? this.why(i) : "");
    }
    why(i) {
      const {nx, said} = this.chest, {bar, hits} = this.hit, pins = hits.map(h => said[nx + h.drawer]);
      const list = pins.length > 1 ? pins.slice(0, -1).join(", ") + " and " + pins.at(-1) : pins[0];
      return i < nx ? cap(said[i]) + " stops. Its wall meets the pin" + (pins.length > 1 ? "s" : "") + " of " + list + "."
        : cap(said[i]) + " stops. Its pin meets a wall of " + said[bar] + ".";
    }

    // ---- Moves ------------------------------------------------------------------
    /** Let everything slide to where the state says it is. */
    glide() {
      const {state} = this.attempt, a = this.at.slice(), b = state.at, l = this.lift, k = state.out ? this.chest.lifted : 0;
      cancelAnimationFrame(this.run); this.run = 0;
      const far = Math.max(...a.map((v, i) => Math.abs(v - b[i])), Math.abs(k - l) / 20), time = still() ? 0 : 90 + 130 * far;
      const end = () => { this.at = b.slice(); this.lift = k; this.run = 0; this.draw(); };
      if (!time || far < 1e-6) { end(); return; }
      let first;
      const step = now => {
        const t = Math.min(1, Math.max(0, now - (first ??= now)) / time), s = t * (2 - t);
        if (t === 1) { end(); return; }
        this.at = a.map((v, i) => v + (b[i] - v) * s); this.lift = l + (k - l) * s; this.draw();
        this.run = requestAnimationFrame(step);
      };
      this.run = requestAnimationFrame(step);
    }
    finish() {
      cancelAnimationFrame(this.run); this.run = 0;
      this.at = this.attempt.state.at.slice(); this.lift = this.attempt.state.out ? this.chest.lifted : 0;
    }
    /** One stop from a button or the keyboard. */
    nudge(i, way) {
      this.finish(); this.clear();
      if (this.attempt.state.out) return;
      const from = this.attempt.state.at[i];
      if (this.attempt.slide(i, from + way)) { this.glide(); this.status(); return; }
      this.at[i] = from + way * lean; this.block(i, way); this.glide();
    }
    take() {
      this.clear();
      const free = this.attempt.lift() || this.attempt.state.out;
      if (!free) this.lift = .6;
      this.glide(); this.status(free ? "" : "The ruby is under the cage.");
    }
    undo() { this.finish(); this.clear(); this.attempt.undo(); this.glide(); this.status(); }
    shut() { this.finish(); this.clear(); this.attempt.reset(); this.glide(); this.status(); }
    hint() {
      this.finish(); this.clear();
      const next = this.attempt.next();
      if (!next) { this.draw(); this.status("No way on from here. Shut everything and start again."); return; }
      const {q, nx, name, outward, say} = this.chest, {i, to} = next, part = this.game.parts.find(p => p.name === name[i]), {lo, size} = G.bounds(this.posed.get(part).mesh.v);
      const mid = lo.map((x, k) => x + size[k] / 2), high = lo[2] + size[2];
      this.lit = i;
      if (i === "gem") { this.arrow = [[mid[0], mid[1], high + 3], [mid[0], mid[1], high + 30]]; this.draw(); this.status("Lift out the ruby."); return; }
      const from = this.attempt.state.at[i], axis = i < nx ? 0 : 1, way = (i < nx ? q.sx : q.sy) * (to > from ? 1 : -1), pull = outward(i, from, to);
      const side = pull ? way : -way, tip = side > 0 ? lo[axis] + size[axis] : lo[axis], long = Math.max(16, Math.abs(to - from) * q.pitch);
      const near = mid.slice(), far = mid.slice(); near[axis] = tip + side * 3; far[axis] = tip + side * (3 + long);
      this.arrow = pull ? [near, far] : [far, near];
      this.draw(); this.status(say(i, from, to));
    }

    // ---- Buttons ------------------------------------------------------------------
    /** One fixed pair of arrows for each piece, in its own colour and always in the same order. */
    pieces() {
      const {said, nx, q} = this.chest, box = $("drawersPieces"), signs = {ArrowLeft: "◀", ArrowRight: "▶", ArrowUp: "▲", ArrowDown: "▼"};
      const words = {ArrowLeft: "left", ArrowRight: "right", ArrowUp: "in", ArrowDown: "out"}, held = document.activeElement?.id;
      const peek = (i, way) => {
        if (this.held || this.run || this.attempt.state.out) return;
        // The ghost shows where the press would put it, whether or not it will get there.
        const to = this.attempt.state.at[i] + way;
        this.clear(); this.lit = i; if (to >= 0 && to < this.chest.m) this.ghost = {i, to}; this.draw();
      };
      const leave = () => { if (!this.held && !this.run && (this.ghost || this.lit !== undefined)) { this.ghost = null; this.lit = undefined; this.draw(); } };
      const rows = said.map((text, i) => {
        const row = document.createElement("div"), ways = i < nx ? {ArrowLeft: -q.sx, ArrowRight: q.sx} : {ArrowUp: q.sy, ArrowDown: -q.sy};
        row.setAttribute("role", "group"); row.setAttribute("aria-label", cap(text.slice(4))); row.style.setProperty("--piece", this.color(i));
        const label = document.createElement("span"), where = document.createElement("span");
        label.textContent = cap(text.slice(4)); where.dataset.where = i; where.className = "access";
        const buttons = Object.entries(ways).map(([key, way]) => {
          const b = document.createElement("button");
          b.id = "drawers" + key + i; b.textContent = signs[key]; b.setAttribute("aria-label", cap(text.slice(4)) + " " + words[key]);
          b.onclick = () => this.nudge(i, way);
          b.onpointerenter = e => { if (e.pointerType === "mouse") peek(i, way); }; b.onfocus = () => { if (b.matches(":focus-visible")) peek(i, way); };
          b.onpointerleave = b.onblur = leave;
          b.onkeydown = e => { if (e.key in ways) { e.preventDefault(); this.nudge(i, ways[e.key]); } };
          return b;
        });
        row.append(buttons[0], label, where, buttons[1]);
        return row;
      });
      const ruby = document.createElement("button");
      ruby.id = "drawersRuby"; ruby.textContent = "Lift the ruby"; ruby.style.setProperty("--piece", this.color("gem"));
      ruby.onclick = () => { this.finish(); this.take(); };
      box.replaceChildren(...rows.slice(0, nx), ruby, ...rows.slice(nx));
      if (held?.startsWith("drawers")) $(held)?.focus();
    }
  }
  globalThis.DrawersPlay = DrawersPlay;
})();
