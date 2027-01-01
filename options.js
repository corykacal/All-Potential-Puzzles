// Keep valid version-1 recipes readable. The editor narrows their broad
// thresholds to choices the current kit or sampled batch actually offers.
(() => {
  "use strict";
  function choices([, ,from,to,step=1],limit={}) {
    if (limit.values) return limit.values;
    if (Array.isArray(from)) return from;
    const min=limit.min??from, max=limit.max??to;
    const items=Array.from({length:Math.round((max-min)/step)+1},(_,i)=>
      Number((min+i*step).toFixed(5)));
    if (limit.allowZero && min>0) items.push(0);
    return items;
  }
  function snap(key,value,list) {
    if (list.includes(value)) return value;
    if (typeof list[0]!=="number") return list[0];
    if (key==="maximum") {
      const valid=list.filter(x=>x>0);
      return valid.filter(x=>x<=value).at(-1)??valid[0];
    }
    if (["minimum","minMovers","minNewSquares"].includes(key))
      return list.find(x=>x>=value)??list.at(-1);
    return list.reduce((best,x)=>Math.abs(x-value)<Math.abs(best-value)?x:best);
  }
  function editor(engine,level,size,seed,overrides={},expert=true) {
    const params={...engine.defaults(level,size),...overrides};
    const generation=expert?engine.generationFields||engine.fields:[];
    const definitions=[...generation,...engine.printFields];
    const options={};
    // A board change can affect several dependent choices at once. Apply
    // structural bounds before looking up a batch by its new cache key.
    for (let pass=0;pass<4;pass++) {
      const limits=expert?engine.limits?.(params,level,seed)??{}:{};
      const inactive=engine.inactive?.(params)??[];
      let changed=false;
      function constrain(field) {
        const key=field[0];
        if (inactive.includes(key)) { delete options[key]; return; }
        const list=choices(field,limits[key]);
        if (!list.length) throw Error("No valid choices for "+field[1]+".");
        options[key]=list;
        const v=snap(key,params[key],list);
        if (v!==params[key]) {changed=true;params[key]=v;}
      }
      const range=field=>["minimum","maximum"].includes(field[0]);
      for (const field of definitions) if (!range(field)) constrain(field);
      if (changed) continue;
      if (expert && engine.distances && !inactive.includes("minimum")) {
        const scores=engine.distances(params,level,seed);
        if (scores.length) {
          const lo=scores.find(x=>x>=params.minimum)??scores.at(-1);
          const hi=params.maximum?Math.max(lo,scores.filter(x=>x<=params.maximum).at(-1)??lo):scores.at(-1);
          const maxima=scores.filter(x=>x>=lo);
          if (limits.maximum?.allowZero) maxima.push(0);
          limits.minimum={values:scores.filter(x=>x<=hi)};
          limits.maximum={values:maxima};
        } else {
          // No verified solution in this sample. Retain all structural
          // controls so the player can shrink the search or change seed.
          delete options.minimum;
          delete options.maximum;
          break;
        }
      }
      for (const field of generation) if (range(field)) constrain(field);
      if (!changed) break;
    }
    return {options,params,generation};
  }
  globalThis.PuzzleOptions={editor};
})();
