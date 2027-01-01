// Offline kit downloads. Load alongside docs/geometry.js and docs/three-mf.js.
(() => {
  "use strict";
  const gap = 3;
  const encoder = new TextEncoder();
  const round = x => Math.round(x * 1e6) / 1e6; // Match PuzzleGeometry.Mesh.

  function partsOf(result) {
    const parts = result.parts;
    if (!Array.isArray(parts) || !parts.length) throw Error("No printable parts.");
    if (new Set(parts.map(p => p.name)).size !== parts.length)
      throw Error("Each part needs a unique name.");
    return parts;
  }

  // Use print-oriented vertices, never the exploded or assembled view.
  function place(part, origin, float32 = false) {
    const {lo} = PuzzleGeometry.bounds(part.v);
    const convert = float32 ? Math.fround : round;
    const v = part.v.map(p => p.map((x, i) => convert(x - lo[i] + origin[i])));
    const mesh = {...part, v, origin, size: PuzzleGeometry.bounds(v).size};
    mesh.volume = PuzzleGeometry.check(mesh);
    return mesh;
  }

  // First fit, bottom left. Each candidate corner is bounded by a bed edge
  // or by previously placed parts. Keep the orientation of every piece.
  function corner(plate, width, depth, bed) {
    const xs = [gap], ys = [gap];
    for (const p of plate) {
      xs.push(round(p.origin[0] + p.size[0] + gap));
      ys.push(round(p.origin[1] + p.size[1] + gap));
    }
    xs.sort((a,b) => a-b);
    ys.sort((a,b) => a-b);
    for (const y of new Set(ys)) {
      const top = round(y + depth + gap);
      if (top > bed) break;
      for (const x of xs) {
        const right = round(x + width + gap);
        if (right > bed) break;
        if (plate.every(({origin:[a,b], size:[w,h]}) =>
          right <= a || top <= b || x >= round(a+w+gap) || y >= round(b+h+gap)))
          return [x,y,0];
      }
    }
  }

  function arrange(result, bed) {
    if (!Number.isFinite(bed) || bed <= 2*gap)
      throw Error("Choose a square bed wider than 6 mm to allow 3 mm margins.");
    const order = partsOf(result).map(part => {
      const [w,h] = PuzzleGeometry.bounds(part.v).size.map(round);
      if (!(w > 0 && h > 0)) throw Error("Invalid footprint for " + part.name);
      return {part,w,h};
    }).sort((a,b) => b.h*b.w - a.h*a.w);
    const plates = [];
    for (const {part,w,h} of order) {
      const needed = round(Math.max(w,h) + 2*gap);
      if (needed > bed)
        throw Error(part.name + " needs a bed of at least " + needed +
          " mm per side including 3 mm margins. Choose a smaller puzzle or a larger bed.");
      let origin;
      const plate = plates.find(p => (origin = corner(p,w,h,bed)));
      if (plate) plate.push(place(part, origin));
      else plates.push([place(part, [gap,gap,0])]);
    }
    return plates;
  }

  const table = Uint32Array.from({length: 256}, (_,n) => {
    for (let bit = 0; bit < 8; bit++) n = (n >>> 1) ^ (n & 1 ? 0xedb88320 : 0);
    return n;
  });
  function crc32(data) {
    let n = 0xffffffff;
    for (const byte of data) n = (n >>> 8) ^ table[(n ^ byte) & 255];
    return ~n >>> 0;
  }

  // ZIP32, stored binary payloads and fixed timestamps. All paths are ASCII.
  function zip(files) {
    const entries = files.map(([path,data]) => ({
      name:encoder.encode(path), data, crc:crc32(data)
    }));
    const size = entries.reduce((n,e) => n + 76 + 2*e.name.length + e.data.length, 22);
    if (entries.length >= 65535 || size >= 0xffffffff)
      throw Error("This kit exceeds the plain ZIP limits. Choose fewer parts.");
    const out = new Uint8Array(size), view = new DataView(out.buffer);
    let pos = 0;
    function u16(n) { view.setUint16(pos,n,true); pos += 2; }
    function u32(n) { view.setUint32(pos,n,true); pos += 4; }
    function put(data) { out.set(data,pos); pos += data.length; }
    function header({name,data,crc}) {
      u16(10); u16(0); u16(0); u16(0); u16(0x21);
      u32(crc); u32(data.length); u32(data.length); u16(name.length); u16(0);
    }
    for (const entry of entries) {
      entry.offset = pos;
      u32(0x04034b50); header(entry); put(entry.name); put(entry.data);
    }
    const start = pos;
    for (const entry of entries) {
      u32(0x02014b50); u16(20); header(entry);
      u16(0); u16(0); u16(0); u32(0); u32(entry.offset); put(entry.name);
    }
    const length = pos - start;
    u32(0x06054b50); u16(0); u16(0); u16(entries.length); u16(entries.length);
    u32(length); u32(start); u16(0);
    return out;
  }

  function bundle(result, plates, recipeText, guideText) {
    const parts = partsOf(result);
    const missing = new Set(parts.map(p => p.name));
    for (const plate of plates) {
      if (!plate.length) throw Error("Empty print plate.");
      for (const part of plate) {
        if (!missing.delete(part.name)) throw Error("Unexpected or repeated part on plate.");
      }
    }
    if (missing.size) throw Error("Missing a print plate. Arrange the kit again.");
    if (![recipeText, guideText, result.solution].every(t => typeof t === "string"))
      throw Error("Recipe, guide and solution must be text.");
    const number = i => String(i+1).padStart(2,"0");
    const files = [
      ["recipe.json", encoder.encode(recipeText)],
      ["guide.txt", encoder.encode(guideText)],
      ["solution.txt", encoder.encode(result.solution)]
    ];
    plates.forEach((plate,i) => files.push(["plate-"+number(i)+".3mf", puzzle3mf(plate)]));
    parts.forEach((part,i) => {
      const slug = part.name.replace(/[^A-Za-z0-9_-]+/g,"-").slice(0,80);
      const stl = PuzzleGeometry.stl([place(part,[0,0,0],true)]);
      files.push(["parts/"+number(i)+"-"+slug+".stl", new Uint8Array(stl)]);
    });
    return zip(files);
  }

  globalThis.KitFiles = {arrange, bundle};
})();
