const R=process.env.REPO||"app";
for (const f of ["docs/geometry.js","docs/core.js","classics/lib/solid.js","classics/lib/check.js","classics/gears/gears.js"]) require(R+"/"+f);
const fs=require("fs"),G=GearMaze;
const [lv,a,b]=process.argv.slice(2).map(Number);
const out=[];
for(let s=a;s<=b;s++){ const t=Date.now(); const [n,aim]=G.levels[lv]; const l=G.search(n,aim,s); const sol=G.solve(l); out.push({level:lv,seed:s,layout:l,hops:sol.hops,teeth:sol.teeth}); console.error(lv,s,sol.hops,Date.now()-t);}
fs.writeFileSync(`L${lv}_${a}.json`,JSON.stringify(out));
