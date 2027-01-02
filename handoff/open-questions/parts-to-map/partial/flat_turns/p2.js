const {load,rigOf}=require(process.env.HOME+"/work/repo/lab/engine/load.js");
const r=load(process.argv[2],{seed:42,level:+process.argv[3],size:+(process.argv[4]||0)}).result;
console.log(Object.keys(r).join(), r.metric,r.secondary); console.log(JSON.stringify(r.layout).slice(0,1500)); console.log(JSON.stringify(r.path).slice(0,300));
console.log(r.startText,'|',r.winText,'|',r.setupText,'|',r.rules,'|',r.solution);
console.log(r.walkthrough&&r.walkthrough.length, r.walkthrough&&r.walkthrough.slice(0,3).concat(r.walkthrough.slice(-1)).map(s=>s.caption+" "+JSON.stringify((s.parts||[]).map(p=>p&&[p.name,p.center,p.rotate,p.invert])).slice(0,500)).join("\n"));
console.log(JSON.stringify(r.recipe&&r.recipe.params));
