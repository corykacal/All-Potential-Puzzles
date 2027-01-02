// layout -> reduced tooth model. Reads L*.json, writes trays.txt
const R=process.env.REPO||"app";
for (const f of ["docs/geometry.js","docs/core.js","classics/gears/gears.js"]) require(R+"/"+f);
const G=GearMaze,{mod,unit}=G;
function reduce(l){
  const n=l.gears.length, out={t:l.gears.map(g=>g.t)}, ref=Array(n), kids=Array(n).fill(0).map(()=>[]), par=Array(n).fill(-1), cont=[];
  for(const e of l.links){ par[e.b]=e.a; }
  // time at which the tooth-grid point U on gear k reaches angle a: dir*s = t*a-U
  const reach=(k,a,U)=>mod(l.gears[k].dir*(l.gears[k].t*a-U),unit*l.gears[k].t);
  // reference angle of gear k: parent contact, or the first link's angle for the root
  const refAngle=k=>{ if(par[k]<0) return l.links.find(e=>e.a===k).angle; return l.links.find(e=>e.b===k).angle+180; };
  const later=(k,a)=>mod(l.gears[k].dir*l.gears[k].t*(a-refAngle(k)),unit*l.gears[k].t); // delay after reference
  const s0=Array(n), P=Array(n), order=Array(n), corner=(k,a)=>{ const d=later(k,a); let c=0; for(let j=0;j<order[k].length;j++) if(order[k][j].d<d) c=j; return c; };
  const queue=[0]; s0[0]=reach(0,refAngle(0),l.gears[0].grid);
  for(const k of queue){
    const list=[]; if(par[k]>=0) list.push({to:par[k],d:0});
    for(const e of l.links) if(e.a===k) list.push({to:e.b,d:later(k,e.angle)});
    list.sort((a,b)=>a.d-b.d); order[k]=list;
    for(const c of list) if(c.to!==par[k]){ s0[c.to]=s0[k]+c.d; queue.push(c.to); }
    P[k]=l.gears[k].pockets.map(U=>{ const x=reach(k,refAngle(k),U)-s0[k]; if(mod(x,unit)) throw Error("grid"); return mod(x/unit,l.gears[k].t); }).sort((a,b)=>a-b);
  }
  return {t:out.t,order:order.map(o=>o.map(c=>c.to)),par,P,enter:[l.enter.g,corner(l.enter.g,l.enter.angle)],door:[l.door.g,corner(l.door.g,l.door.angle)]};
}
// text: n / t / par / deg kids... / enter g c door g c / pockets masks
const text=r=>[r.t.length,...r.t,...r.par,...r.order.flatMap(o=>[o.length,...o]),...r.enter,...r.door,...r.P.map(p=>p.reduce((m,x)=>m+2**x,0))].join(" ");
module.exports={reduce,text};
if(require.main===module){ const fs=require("fs"); for(const f of process.argv.slice(2)) for(const x of JSON.parse(fs.readFileSync(f))) console.log(x.level,x.seed,x.hops,text(reduce(x.layout))); }
