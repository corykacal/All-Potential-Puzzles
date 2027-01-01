// The same validated mathematical instance can have multiple physical media.
(() => {
  "use strict";
  const lab = PuzzleLab;
  const families = Object.freeze(["aspect", "dials", "cards", "ghost", "facets", "channel"]);
  const schema = "puzzle-research-kit/1";
  const beds = Object.freeze([180, 220, 256, 300, 350]);
  const fmt = x => String(Math.round(x * 100) / 100);
  function check(ok, message) { if (!ok) throw Error(message); }
  function object(o) { return o !== null && typeof o === "object" && !Array.isArray(o); }
  function engine(id) {
    check(families.includes(id) && Object.hasOwn(lab.engines,id), "This edition cannot build that family.");
    return lab.engines[id];
  }
  function initial(id, level=1, size=1, seed=42) {
    const params = engine(id).defaults(level, size);
    return {family:id,level,size,seed,params};
  }
  function make(input) {
    check(object(input), "Choose a puzzle first.");
    const {family,level,size,seed,params} = input;
    const e = engine(family);
    check([0,1,2].includes(level) && [0,1,2].includes(size) &&
      Number.isInteger(seed) && seed>=0 && seed<=999999, "Use a whole seed from 0 to 999999 and a valid preset.");
    check(object(params), "Missing puzzle parameters.");
    const keys=Object.keys(e.defaults(level,size));
    check(Object.keys(params).length===keys.length &&
      keys.every(k=>Object.hasOwn(params,k) && ["number","string"].includes(typeof params[k])),
      "The recipe has missing or unrecognized settings.");
    return lab.generate(family,level,size,seed,params);
  }
  function recast(result, family) {
    const before=result.recipe;
    check(["cards","dials"].includes(before.family) && ["cards","dials"].includes(family),
      "Changing medium requires a track puzzle.");
    const next=initial(family,before.level,before.size,before.seed);
    for (const key of Object.keys(next.params)) if (Object.hasOwn(before.params,key))
      next.params[key]=before.params[key];
    const after=make(next);
    check(JSON.stringify(before.layout.tracks)===JSON.stringify(after.layout.tracks)
      && result.metric[0]===after.metric[0], "The track or optimum changed. Kept the original puzzle.");
    return after;
  }
  function serialize(result, bed) {
    check(beds.includes(bed),"Choose a supported square bed.");
    return JSON.stringify({schema,bed,design:result.recipe},null,2)+"\n";
  }
  // Treat files as data only. Recompute all coordinates and costs locally.
  function restore(text) {
    check(typeof text==="string" && text.length<=1048576, "Select a kit recipe under 1 MB.");
    let data;
    try { data=JSON.parse(text); } catch { throw Error("This file is not valid JSON."); }
    check(object(data) && data.schema===schema && beds.includes(data.bed) &&
      Object.keys(data).length===3 && object(data.design), "Select a Research Kit v1 recipe.");
    const result=make(data.design);
    check(JSON.stringify(result.recipe)===JSON.stringify(data.design),
      "The stored design differs from the regenerated puzzle. Use the original kit version or original recipe.");
    return {result,bed:data.bed};
  }
  function guide(result, plates, bed) {
    const {family,seed}=result.recipe;
    const lines=[engine(family).title+" • Research Kit", "Seed "+seed+" • Millimetres",
      "", "HOW TO PLAY", result.rules];
    if (result.diagrams?.length) lines.push("",...result.diagrams.map(x=>x+"\n"));
    lines.push("", "PRINT AND ASSEMBLE", result.print, "",
      "For a "+bed+" × "+bed+" mm bed. If you need extra brim space, check your slicer first.",
      "Use each 3MF plate OR the individual STL copies. Print at 100% scale in the supplied orientations.",
      "Prototype only. Inspect first layers and clearances before committing to a full set.",
      "Keep small parts away from young children.", "", "PARTS BY PLATE");
    plates.forEach((plate,i)=>{
      lines.push("", "Plate "+(i+1));
      for (const p of plate) lines.push("  "+p.name+"  "+p.size.map(fmt).join(" × ")+" mm");
    });
    lines.push("", "The recipe restores this design in the same edition. The solution is saved separately.");
    return lines.join("\n")+"\n";
  }
  globalThis.KitSession = {families,beds,engine,initial,make,recast,serialize,restore,guide,fmt};
})();
