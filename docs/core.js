// Shared deterministic generation and input validation for browser and tests.
(() => {
  "use strict";
  const engines=Object.create(null);
  function random(seed) {
    let state=seed;
    return n=>{
      state=(Math.imul(state,1664525)+1013904223)>>>0;
      let x=state;
      x=Math.imul(x^(x>>>16),0x7feb352d);
      x=Math.imul(x^(x>>>15),0x846ca68b);
      return Math.floor(((x^(x>>>16))>>>0)/4294967296*n);
    };
  }
  function choose(items,level,seed,score) {
    if (!items.length) throw Error("No solution meets these filters. Broaden the range.");
    const scores=[...new Set(items.map(score))].sort((a,b)=>a-b);
    const threshold=Math.min(2,level)/2*(scores.length-1);
    const choices=items.filter(x=>Math.abs(scores.indexOf(score(x))-threshold)<=
      (level===3?0:Math.max(level===1?0.5:0,(scores.length-1)*0.19)));
    return choices[random(seed)(choices.length)];
  }
  const colors=["#eeaa3d","#528fb5","#2a9b8c","#dd7152","#8678b7","#82b268","#3b6c91","#cf758c"];
  const dark="#394e61";
  function generate(family,level=1,size=1,seed=42,overrides={},mark=globalThis.identifyPuzzle?"name":"none",form,legacy=false) {
    const current=form?PuzzleForms.engine(family,form):engines[family];
    const engine=legacy?current?.legacy:current;
    if (!engine || ![0,1,2,3].includes(level) || ![0,1,2].includes(size) ||
        !Number.isInteger(seed) || seed<0 || seed>999999) throw Error("Check the family, difficulty, size and seed (0–999999).");
    const defaults=engine.defaults(level,size);
    if (Object.keys(overrides).some(k=>!Object.hasOwn(defaults,k))) throw Error("Unknown expert parameter.");
    const params={...defaults,...overrides};
    const fields=engine.generationFields || engine.fields;
    for (const [id,label,min,max,step=1] of [...fields,...(engine.printFields||[])]) {
      const v=params[id];
      if (Array.isArray(min)) {
        if (!min.includes(v)) throw Error("Check "+label);
      } else if (!Number.isFinite(v) || v<min || v>max ||
                 Math.abs((v-min)/step-Math.round((v-min)/step))>1e-6)
        throw Error(label+" must be "+min+"–"+max+" in steps of "+step+".");
    }
    if (!["name","specs","none"].includes(mark)) throw Error("Unknown engraving setting.");
    const result=engine.build(params,level,seed,globalThis.PuzzleBuild?.take(family,params,level,seed));
    // Preserve old links and recipes for previously printed fixed boards.
    const recipe={version:current.legacy && !legacy?2:1,family,level,size,seed,params,layout:result.layout,units:"mm",mark};
    if (form) {recipe.form=form; PuzzleForms.prepare(result,recipe);}
    // The standalone maker tools load only the track solver and bare spindle.
    if (family==="dials" && globalThis.fitSpindle) fitSpindle(result,recipe);
    if (mark!=="none") {
      if (family==="relay") relayToken(result,recipe);
      else identifyPuzzle(result,recipe);
    }
    if (globalThis.PuzzleGuides) PuzzleGuides.install(result,recipe);
    if (form) PuzzleForms.finish(result,recipe);
    let plate=PuzzleGeometry.plate(result.parts,family==="comb"?3:4), plates=[plate];
    // Repack a kit that would hang over the bed. Use several beds if it must.
    if (result.bed && Math.max(...PuzzleGeometry.bounds(plate.flatMap(p=>p.v)).size.slice(0,2))>result.bed) {
      plates=PuzzleGeometry.plates(result.parts,result.bed);
      if (plates.length===1) [plate]=plates;
    }
    if (new Set(plate.map(p=>p.name)).size!==plate.length) throw Error("Each part needs a unique name.");
    const extent=PuzzleGeometry.bounds(plate.flatMap(p=>p.v)).size;
    recipe.parts=plate.map(({name,size,origin})=>({name,size,origin}));
    return {...result,plate,plates,extent,recipe};
  }
  globalThis.PuzzleLab={engines,generate,random,choose,colors,dark};
})();
