global.window=global;
for (const name of ["geometry","core","sliders"]) require("/tmp/w/repo/docs/"+name+".js");
for (const lev of [0,1,2,3]){const r=PuzzleLab.generate("sliders",lev,1,42,{},"none");
console.log(JSON.stringify(r.layout));
if(lev==0) for(const p of r.parts){const v=p.mesh?p.mesh.v:p.v; if(!v){console.log(Object.keys(p));break} const f=k=>[Math.min(...v.map(a=>a[k])),Math.max(...v.map(a=>a[k]))]; console.log(p.name,f(0),f(1),f(2),p.center,p.angle??p.rotation)}}
