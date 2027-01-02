const Z=require("./lantern.js");const t0=Date.now();
const cfg=[];
for(const wide of [false,true])for(const exit of [false,true])for(const [K,S,W,B] of [[6,4,2,3],[6,5,2,4],[6,4,3,3],[6,5,3,3],[6,5,3,4],[8,5,3,3]])cfg.push({K,S,W,B,wide,exit});
for(const c of cfg){const H=c.S-1+6,P={...c,H,pad:Math.max(1,Math.floor((H-2*c.W+1)/2))};
  const res=[],t=Date.now();let bl,b=-1;let s=1;
  while(Date.now()-t<9000){const r=Z.search(P,s++,300);res.push(r.best);if(r.best>b){b=r.best;bl=r.L}}
  const a=Z.analyse(bl);console.log(JSON.stringify(c),"runs",res.length,"best",res.sort((x,y)=>y-x).slice(0,5).join(),"clicks",a.click,"states",a.states,"keys",a.universalKeys,"retreat",a.minRetreat,"noW",a.withoutWheel+"","noB",a.withoutBar+"")}
