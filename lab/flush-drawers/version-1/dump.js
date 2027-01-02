// node lab/flush-drawers/version-1/dump.js lab/flush-drawers/version-1/d2.json out.json : world-space parts for stress.py
const fs=require('fs'),M=require('./crossed-mesh.js'),G=globalThis.PuzzleGeometry;
const p=JSON.parse(fs.readFileSync(process.argv[2])),{parts,q}=M.parts(p,p.print||{});
let o=[];for(const t of parts){const vol=G.check(t);let a=G.assemble(t);if(t.stand)a.v=t.v.map(([x,y,z])=>[t.center[0]+y-t.size[1]/2,t.center[1]+z-t.size[2]/2,t.center[2]+x-t.size[0]/2]);o.push({name:t.name,color:t.color,v:a.v,f:t.f,size:t.size,vol})}
fs.writeFileSync(process.argv[3],JSON.stringify({p,q,parts:o}));
for(const t of o)console.log(t.name.padEnd(12),t.size.map(x=>x.toFixed(1)).join(' x '),'mm',(t.vol/1000).toFixed(1)+'cm3');
