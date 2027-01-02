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
    // The kit keeps the original track discs, which its cards share.
    return lab.engines[id].legacy ?? lab.engines[id];
  }
  function initial(id, level=1, size=1, seed=42) {
    const params = engine(id).defaults(level, size);
    return {family:id,level,size,seed,params};
  }
  // Research Kit v1 describes the unmarked parts. Workshop-specific finishing
  // operations can change their dimensions or the serialized recipe.
  function finish(r, design) {
    const plate=PuzzleGeometry.plate(r.parts);
    check(new Set(plate.map(p=>p.name)).size===plate.length,"Give each part a unique name.");
    const recipe={version:1,...design,layout:r.layout,units:"mm",
      parts:plate.map(({name,size,origin})=>({name,size,origin}))};
    return {...r,plate,recipe};
  }
  function generate(id, level=1, size=1, seed=42, overrides={}) {
    const spec=initial(id,level,size,seed);
    return make({...spec,params:{...spec.params,...overrides}});
  }
  function graphInput(graph) {
    const tag=x=>Number.isSafeInteger(x) || (typeof x==="string" && x.length<=32 &&
      !/[\x00-\x1F\x7F]/.test(x) && x.trim().length>0);
    check(object(graph) && JSON.stringify(graph).length<=20000 &&
      Object.keys(graph).every(k=>["vertices","start","goal","edges"].includes(k)),
      "Use vertices, start, goal and edges only. Channel accepts reversible connections.");
    check(Array.isArray(graph.vertices) && graph.vertices.every(tag) &&
      new Set(graph.vertices.map(String)).size===graph.vertices.length &&
      tag(graph.start) && tag(graph.goal), "Give every station a distinct name and set start and goal.");
    check(Array.isArray(graph.edges) && graph.edges.every(e=>Array.isArray(e)
      ? e.length>=2 && e.length<=4 && e.every(tag)
      : object(e) && Object.keys(e).every(k=>["from","to","label","reverse"].includes(k))
        && Object.values(e).every(tag)), "Each row needs two station names and up to two direction labels.");
    return graph;
  }
  function custom(spec) {
    const {ball,objective}=spec.params;
    check(["5","6","8"].includes(ball) && Object.keys(spec.params).length===2, "Choose a supported ball diameter.");
    const r=engine("channel").construct(graphInput(spec.graph),{ball:Number(ball),objective});
    check(r.path!==null,"No solution for this graph. Connect the goal and all required rows.");
    check(r.path.length>0,"The puzzle starts solved. Pick another goal or require every row.");
    return finish(r,{family:"channel",level:1,size:1,seed:0,params:{ball,objective},graph:r.graph});
  }
  function make(input) {
    check(object(input), "Choose a puzzle first.");
    const {family,level,size,seed,params} = input;
    const e = engine(family);
    check([0,1,2].includes(level) && [0,1,2].includes(size) &&
      Number.isInteger(seed) && seed>=0 && seed<=999999, "Use a whole seed from 0 to 999999 and a valid preset.");
    check(object(params), "Missing puzzle parameters.");
    if (family==="channel" && Object.hasOwn(input,"graph")) return custom(input);
    const keys=Object.keys(e.defaults(level,size));
    check(Object.keys(params).length===keys.length &&
      keys.every(k=>Object.hasOwn(params,k) && ["number","string"].includes(typeof params[k])),
      "The recipe has missing or unrecognized settings.");
    // Unmarked v1 exports predate the Workshop's optional engraving field.
    const result=lab.generate(family,level,size,seed,params,"none",undefined,
      Boolean(lab.engines[family].legacy));
    delete result.recipe.mark;
    return result;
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
    const lines=[engine(family).title+" • Research Kit", (result.recipe.graph?"Custom graph":"Seed "+seed)+" • Millimetres",
      "", "HOW TO PLAY", result.rules];
    if (result.layout.graph) {
      lines.push("", "STATIONS FROM LEFT TO RIGHT", result.layout.columns.join(" | "), "", "ROW LEGEND");
      result.layout.graph.edges.forEach((e,i)=>lines.push((i+1)+". "+e.from+" → "+e.to+" ("+e.label+")   "+e.to+" → "+e.from+" ("+e.reverse+")"));
    }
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
  globalThis.KitSession = {families,beds,engine,initial,generate,make,recast,serialize,restore,guide,fmt};
})();
