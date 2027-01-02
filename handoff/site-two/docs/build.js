// Slow puzzles without a frozen page. The search and the parts are made in a worker.
// An engine joins in by taking a fourth value:
//   build(params,level,seed,found)   found is undefined, or {layout,parts,...keep} from
//     the same build in the worker. Use it in place of the search and the mesh work.
//     keep is any other plain data that build put in result.keep
// A browser may refuse a worker, as Chrome does for a page opened from disk. Then an
// engine that also has the next one runs here in short turns between paints:
//   *plan(params,level,seed,known)   returns found. Yields between small steps. known
//     is an earlier answer that differs only in print settings
(() => {
  "use strict";
  const found=new Map(), slice=14;
  let worker, turn=0, notice;
  const sorted=list=>JSON.stringify(list.sort(([a],[b])=>a<b?-1:1));
  const key=(family,params,level,seed)=>JSON.stringify([family,level,seed])+sorted(Object.entries(params));
  // The same puzzle whatever its print settings.
  const rule=(family,params,level,seed)=>{
    const print=new Set((PuzzleLab.engines[family].printFields||[]).map(f=>f[0]));
    return JSON.stringify([family,level,seed])+sorted(Object.entries(params).filter(([k])=>!print.has(k)));
  };
  function stop() {
    turn++; worker?.terminate(); worker=null; clearTimeout(notice);
  }
  // Meshes cross over as typed arrays, which move instead of being copied.
  function pack(x,moved=[]) {
    const walk=x=>{
      if (!x || typeof x!=="object") return x;
      if (Array.isArray(x.v) && Array.isArray(x.f) && Array.isArray(x.v[0])) {
        const v=Float64Array.from({length:3*x.v.length},(_,i)=>x.v[(i/3)|0][i%3]), f=Uint32Array.from({length:3*x.f.length},(_,i)=>x.f[(i/3)|0][i%3]);
        moved.push(v.buffer,f.buffer);
        return {...x,v,f,packed:true};
      }
      return Array.isArray(x)?x.map(walk):Object.fromEntries(Object.entries(x).map(([k,y])=>[k,walk(y)]));
    };
    return {value:walk(x),moved};
  }
  function unpack(x) {
    if (!x || typeof x!=="object") return x;
    if (x.packed) {
      const {packed,...rest}=x, rows=a=>{ const out=new Array(a.length/3); for (let i=0,j=0;i<out.length;i++,j+=3) out[i]=[a[j],a[j+1],a[j+2]]; return out; };
      return {...rest,v:rows(x.v),f:rows(x.f)};
    }
    return Array.isArray(x)?x.map(unpack):Object.fromEntries(Object.entries(x).map(([k,y])=>[k,unpack(y)]));
  }
  // Runs inside the worker.
  function serve(pack) {
    onmessage=({data:[family,params,level,seed,known]})=>{
      try {
        const engine=PuzzleLab.engines[family]; let found;
        if (engine.plan) {
          const run=engine.plan(params,level,seed,known);
          let r; do r=run.next(); while (!r.done);
          found=r.value;
        } else { const r=engine.build(params,level,seed); found={layout:r.layout,parts:r.parts,...r.keep}; }
        const {value,moved}=pack(found);
        postMessage({value},moved);
      } catch (e) { postMessage({error:e.message}); }
    };
    postMessage({ready:true});
  }
  function hire(job,done,refused) {
    try {
      const all=[...document.querySelectorAll("script[src]")].map(s=>s.src), end=all.findIndex(s=>/\/play-steps\.js/.test(s));
      const text="importScripts("+all.slice(0,end).map(s=>JSON.stringify(s)).join(",")+");("+serve+")("+pack+");";
      const url=URL.createObjectURL(new Blob([text],{type:"text/javascript"}));
      const w=worker=new Worker(url);
      w.onerror=e=>{ e.preventDefault(); URL.revokeObjectURL(url); w.terminate(); if (worker===w) { worker=null; refused(); } };
      w.onmessage=({data})=>{
        if (data.ready) { URL.revokeObjectURL(url); w.postMessage([...job.slice(0,4),job[4] && {layout:job[4].layout}]); return; }
        w.terminate(); if (worker===w) { worker=null; done(data.error?data:{value:unpack(data.value)}); }
      };
    } catch { refused(); }
  }
  // Without plan there is nothing to share out. Build in one go, after the notice shows.
  function share([family,params,level,seed,known],done,mine) {
    let run;
    if (!PuzzleLab.engines[family].plan) { setTimeout(()=>done({}),50); return; }
    const work=()=>{
      if (turn!==mine) return;
      try {
        run??=PuzzleLab.engines[family].plan(params,level,seed,known);
        const end=performance.now()+slice;
        do { const r=run.next(); if (r.done) { done({value:r.value}); return; } } while (performance.now()<end);
      } catch (e) { done({error:e.message}); return; }
      setTimeout(work);
    };
    setTimeout(work,30);
  }
  // A promise while the search runs, or null when there is nothing to wait for.
  // It never rejects. take() throws the error when the puzzle is built.
  function find(family,level,size,seed,overrides={}) {
    stop();
    const engine=PuzzleLab.engines[family];
    if (!(engine?.plan || engine?.build.length>3) || ![0,1,2,3].includes(level) || !Number.isInteger(seed)) return null;
    const params={...engine.defaults(level,size),...overrides};
    if (engine.fields.some(([k,,min,max])=>Array.isArray(min)?!min.includes(params[k]):!(params[k]>=min && params[k]<=max))) return null;
    const id=key(family,params,level,seed), mine=turn;
    if (found.has(id)) return null;
    const wait=document.getElementById("wait");
    notice=setTimeout(()=>{ wait.textContent="Still building. A hard puzzle can take about 15 seconds."; },3000);
    return new Promise(resolve=>{
      const like=rule(family,params,level,seed), known=[...found.values()].find(a=>a.like===like)?.value;
      const job=[family,params,level,seed,known];
      const done=answer=>{
        if (turn!==mine) return;
        clearTimeout(notice);
        if (found.size>7) found.delete(found.keys().next().value);
        found.set(id,{...answer,like}); setTimeout(resolve);
      };
      hire(job,done,()=>share(job,done,mine));
    });
  }
  function take(family,params,level,seed) {
    const answer=found.get(key(family,params,level,seed));
    if (answer?.error) throw Error(answer.error);
    return answer?.value;
  }
  globalThis.PuzzleBuild={find,take,stop,recipe:r=>r && typeof r.params==="object"?find(r.family,r.level,r.size,r.seed,r.params):null};
})();
