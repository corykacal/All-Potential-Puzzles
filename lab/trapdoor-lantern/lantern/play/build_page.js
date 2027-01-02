/* node build_page.js   ->  index.html (one self-contained file)
   Layouts: every *.json in ../final/logic/layouts is used. A level with none there is filled from ../variant_c/layouts.
   Housing meshes come from ../final/cad and are cached in meshes.json; delete that file (or pass --cad) to rebuild them.
   Wheels' rims and bars' teeth are drawn by the page from the layout itself, so any layout works. */
"use strict";
const fs = require("fs"), path = require("path"), here = __dirname, P = (...a) => path.join(here, ...a), R = f => fs.readFileSync(f, "utf8");
const G = require("./src/logic.js");
const LEVELS = ["Easy", "Medium", "Hard", "Expert"];

async function meshes() {
  const cache = P("meshes.json");
  if (fs.existsSync(cache) && !process.argv.includes("--cad")) return JSON.parse(R(cache));
  const S = require("../final/cad/solids.js"), H = require("../final/cad/housing.js"), { D } = S, K = await S.kernel(), out = {};
  const L = o => ({ sites: [0, 2, 4], solid: [0, 0, 0, 0], pocket: [0, 0, 0, 0], teeth: [0, 1, 2, 3].map(() => [0, 0, 0]), top: 0, exit: 0, ...o }), low = D.pitch - D.discT;
  const put = (n, m) => { m = m.simplify(0.04); const g = m.getMesh(), v = [], np = g.numProp; for (let i = 0; i < g.numVert; i++) for (let c = 0; c < 3; c++) v.push(Math.round(200 * g.vertProperties[np * i + c]));
    const wide = g.numVert > 65535; out[n] = { v: Buffer.from(new Int16Array(v).buffer).toString("base64"), i: Buffer.from((wide ? new Uint32Array(g.triVerts) : new Uint16Array(g.triVerts)).buffer).toString("base64"), wide }; console.log(n, g.numVert, "vertices", g.numTri, "triangles"); };
  // Three-fold symmetry: two bases and two roofs cover all six bearings. Seen from above, the unused bearing 0 is turned into place.
  for (const e of [0, 1]) { put("base" + e, H.base(K, L({ exit: e, top: 0 }))); put("roof" + e, H.roof(K, L({ top: e }))); }
  put("ring", S.ring(K, L({}))); put("core", S.core(K, L({})));
  put("under", S.wheel(K, L({}), 3).trimByPlane([0, 0, -1], -(low + 0.01)));  // hub and basket, pocket at bearing 0
  put("bar", S.bar(K, L({}), 0));                                            // spine, head and foot
  const keep = {}; for (const k in D) if (typeof D[k] === "number") keep[k] = D[k];
  const all = { D: keep, parts: out }; fs.writeFileSync(cache, JSON.stringify(all)); return all;
}

function layouts() {
  const read = d => fs.existsSync(d) ? fs.readdirSync(d).filter(f => f.endsWith(".json")).sort().map(f => ({ f: path.join(d, f), j: JSON.parse(R(path.join(d, f))) })).filter(x => x.j && x.j.solid && x.j.teeth && x.j.pocket) : [];
  const fresh = read(P("../final/logic/layouts")), old = read(P("../variant_c/layouts")), out = [];
  LEVELS.forEach((name, lv) => { const own = a => a.filter(x => x.j.levelName === name || (x.j.levelName === undefined && x.j.level === lv)), use = own(fresh).length ? own(fresh) : own(old);
    for (const { f, j } of use) {
      const L = { level: lv, seed: j.seed, solid: j.solid, teeth: j.teeth, pocket: j.pocket, exit: j.exit, sites: j.sites || [0, 2, 4], start: { w: j.start?.w || [0, 0, 0, 0], b: j.start?.b || [0, 0, 0] } };
      const r = G.solve(L, [...L.start.w, ...L.start.b, 0]);
      if (!r) { console.error("SKIPPED, cannot be solved:", f); continue; }
      if (j.hands && j.hands !== r.dist) console.error("WARNING", f, "says", j.hands, "hand moves, this page finds", r.dist);
      L.min = r.dist; out.push(L); console.log(path.relative(here, f), name, "minimum", r.dist);
    } });
  return out;
}

// Both halves of three.js as plain functions inside one module: no imports, no blob URLs.
function three() {
  const B = P("../../node_modules/three/build/"), names = s => s.split(",").map(x => x.trim()).filter(Boolean).map(x => x.split(/\s+as\s+/));
  const slim = s => s.replace(/^[ \t]*\/\*\*(?!\s*@license)[\s\S]*?\*\/[ \t]*\n/gm, "");
  let core = R(B + "three.core.js"), mod = R(B + "three.module.js"), renderer;
  core = slim(core.replace(/^export \{([^}]*)\};?\s*$/m, (_, s) => "return {" + names(s).map(([a, b]) => (b ? b + ":" + a : a)).join(",") + "};"));
  mod = mod.replace(/^import \{([^}]*)\} from '\.\/three\.core\.js';$/m, (_, s) => "const {" + names(s).map(([a, b]) => (b ? a + ":" + b : a)).join(",") + "} = CORE;").replace(/^export \{[^}]*\} from '\.\/three\.core\.js';$/m, "");
  mod = slim(mod.replace(/^export \{([^}]*)\};?\s*$/m, (_, s) => { renderer = names(s).filter(([a, b]) => (b || a) === "WebGLRenderer").length; return "return {WebGLRenderer};"; }));
  if (!renderer || /^(import|export) /m.test(core + "\n" + mod)) throw new Error("three.js build layout changed");
  return "const CORE=(()=>{" + core + "\n})();\nconst THREE={...CORE,...(()=>{" + mod + "\n})()};\n";
}

(async () => {
  const M = await meshes(), Ls = layouts(), safe = s => s.replace(/<\/script/gi, "<\\/script").replace(/<!--/g, "<\\!--");
  const js = three() + "const MESH=" + JSON.stringify(M) + ";\nconst LAYOUTS=" + JSON.stringify(Ls) + ";\n" + R(P("src/logic.js")).replace(/^if \(typeof module.*$/m, "") + "\n" + R(P("src/game.js"));
  const html = R(P("src/page.html")).replace("/*CSS*/", () => R(P("src/play.css"))).replace("/*JS*/", () => safe(js));
  fs.writeFileSync(P("index.html"), html); console.log("index.html", (html.length / 1e6).toFixed(2), "MB,", Ls.length, "puzzles");
})();
