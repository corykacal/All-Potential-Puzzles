const {load}=require("/root/work/repo/lab/engine/load.js"); load("/root/work/repo/lab/engine/roundblock",{level:0}); const R=globalThis.Roundblock;
console.log(Object.keys(R), R.places.length);
function comps(hedges){ const f=new Uint8Array(49); for (const h of hedges) for (const c of R.streets[h].cells) f[c]=1;
 const ok=R.places.map(p=>p.cells.every(c=>!f[c])), id=R.places.map(()=>-1); let n=0; const out=[];
 R.places.forEach((p,i)=>{ if(!ok[i]||id[i]>=0) return; const q=[i]; id[i]=n; for (const a of q) for (const s of R.places[a].steps) if (ok[s.to]&&id[s.to]<0){id[s.to]=n;q.push(s.to);} out.push(q.length); n++; }); return out; }
console.log("none",comps([]));
for (const k of Object.keys(R.table)) console.log(k,comps(k.split(",").map(Number)));
for (let h=0;h<12;h++) console.log(h,JSON.stringify(R.streets[h]),comps([h]));
console.log(JSON.stringify(R.places.slice(0,4)));
