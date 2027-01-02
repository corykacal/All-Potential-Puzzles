const fs=require("fs"),{load}=require("/home/user/work/lab/engine/load.js"); load("/home/user/work/lab/engine/stopper",{seed:42,level:1}); const S=StopperRule;
const src=fs.readFileSync("/tmp/stopper/cand.js","utf8"),a=src.indexOf("function all(text)"),b=src.indexOf("const file=dir"); const all=new Function("S",src.slice(a,b)+"; return all;")(S);
const B=JSON.parse(fs.readFileSync("best_1.json")),pool=B.pool.slice().sort((x,y)=>y.length-x.length||(x<y?-1:1)),no=[],yes=[],kit=[];
for (const g of B.good.sort((a,b)=>a.slides-b.slides||a.ids.length-b.ids.length||a.fits-b.fits)) { const f=all(g.g),y=f.filter(t=>S.solve(S.rule(S.read(t))).path); if (f.length!==g.fits||y.length!==1) throw Error("differs "+g.g);
 no.push(...f.filter(t=>t!==y[0])); yes.push(y[0]); const plugs=new Set(g.g.slice(27).replaceAll(".","")).size;
 kit.push([[...g.g].map(c=>c==="."?c:"ABCDEFGH"[pool.indexOf(g.ids[c.charCodeAt(0)-65])]).join(""),g.slides,g.fits,g.tip]); }
fs.writeFileSync("no.txt",no.join("\n")+"\n");fs.writeFileSync("yes.txt",yes.join("\n")+"\n");fs.writeFileSync("kit.json",JSON.stringify({pool,kit}));
console.log(pool.join("\n"));for(const k of kit)console.log(k.join(" "),[...new Set(k[0].replaceAll(".",""))].sort().join(""));console.log("false",no.length);
