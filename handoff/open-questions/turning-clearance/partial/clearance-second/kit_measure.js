// Measured sizes of the printed Sliders parts at several settings, as JSON.
global.window=global;
for (const n of ["geometry","core","sliders"]) require("../../../../../docs/"+n+".js");
const out=[];
for (const gap of [0.2,0.5,0.75,1]) for (const size of [0,1,2]) {
  const r=PuzzleLab.generate("sliders",0,size,42,{gap},"none");
  const box=p=>{const v=p.mesh?p.mesh.v:p.v;return [0,1].map(k=>Math.max(...v.map(a=>a[k]))-Math.min(...v.map(a=>a[k])));};
  const tray=r.parts[0], v=tray.mesh?tray.mesh.v:tray.v, xs=[...new Set(v.map(a=>+a[0].toFixed(6)))].sort((a,b)=>a-b);
  out.push({gap,size,bars:r.layout.bars,parts:r.parts.slice(1).map(box),trayOuter:box(tray),low:xs.slice(0,6),high:xs.slice(-6)});
}
console.log(JSON.stringify(out));
