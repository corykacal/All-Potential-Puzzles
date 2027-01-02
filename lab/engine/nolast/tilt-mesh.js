// Meshes for tilt.cpp: node tilt-mesh.js LEVEL SEED GAP OUTFILE, then g++ -O2 -o tilt tilt.cpp and ./tilt OUTFILE SECONDS
const {load}=require("../load.js"); const [lv,seed,gap,out,dir]=process.argv.slice(2);
const r=load(dir||__dirname,{level:+lv,seed:+seed,set:{clearance:+gap}}).result,rig=r.rig,G=PuzzleGeometry;
const parts=r.parts.map((p,i)=>{ const w=PuzzleCheck.world(p),h=rig.home[i]; return {v:w.v.map(q=>[q[0]-h[0],q[1]-h[1],q[2]]),f:w.f}; });
const jobs=[]; let s=rig.start; for(const id of rig.solution){ const m=rig.moves(s).find(m=>m.id===id),set=id.split("+").map(t=>[...t].map(c=>+c-1)); if(set.length>2) for(const g of set) jobs.push([g,set.filter(h=>h!==g).flat()]); s=m.to; }
let t=parts.length+"\n"; for(const p of parts) t+=p.v.length+" "+p.f.length+"\n"+p.v.map(q=>q.join(" ")).join("\n")+"\n"+p.f.map(q=>q.join(" ")).join("\n")+"\n";
t+=jobs.length+"\n"+jobs.map(([a,b])=>a.length+" "+a.join(" ")+" "+b.length+" "+b.join(" ")).join("\n")+"\n"; require("fs").writeFileSync(out,t);
