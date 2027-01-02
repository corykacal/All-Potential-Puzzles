// node vary.js LEVEL SEEDS : how often, how fast and how far the seed varies its core
const G=require("../lantern_c.js"),X=require("./strict.js"),lv=+process.argv[2],n=+process.argv[3];let ok=0,ev=[],dh=[],ds=[];const t=Date.now();
for(let s=1;s<=n;s++){const z=G.search(s,lv);ev.push(z.used);if(z.made==="core")continue;ok++;const c=G.core(G.CORES[lv][s%G.CORES[lv].length]),y=G.judge(c,c.step,G.LEVELS[lv]);dh.push(X.dist(X.pack(c),X.pack(z.h)));ds.push(G.unlike(G.shape(y.path),G.shape(z.y.path)));}
for(const v of [ev,dh,ds])v.sort((a,b)=>a-b);console.log(G.LEVELS[lv].name,"varied",ok+"/"+n,"looks med",ev[n>>1],"max",ev[n-1],"| teeth and blocks away from core",dh.join(" "),"| shape",ds.join(" "),"|",((Date.now()-t)/n).toFixed(0)+" ms each");
