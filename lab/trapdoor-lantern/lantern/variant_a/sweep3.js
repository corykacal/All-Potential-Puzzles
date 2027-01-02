// optimise real choice on the route, not length alone
const Z=require("./lantern.js");
const score=M=>{const C=Z.compile(M),h=Z.bfs(C,"hand",{path:true});if(h.d<1)return -1;const o=Z.routeChoice(C,h.path);return .35*h.d+o.reduce((s,x)=>s+Math.min(2,Math.log2(Math.max(1,x))),0)};
for(const c of [{K:6,S:4,W:3,B:3,even:1},{K:6,S:3,W:3,B:3,even:1},{K:8,S:4,W:3,B:4,even:1},{K:6,S:4,W:3,B:4},{K:6,S:3,W:3,B:6},{K:6,S:4,W:4,B:3,even:1},{K:8,S:4,W:2,B:4,even:1},{K:6,S:4,W:3,B:3,even:1,wide:1}]){
  const H=c.S-1+2*c.W,P={...c,H,pad:Math.max(1,Math.floor((H-2*c.W+1)/2))};
  const res=[];let bl,b=-1,s=1;const t=Date.now();
  while(Date.now()-t<30000){const r=Z.search(P,s++,300,score);res.push(r.best);if(r.best>b){b=r.best;bl=r.L}}
  const a=Z.analyse(bl);console.log(JSON.stringify(c),"runs",res.length,res.sort((x,y)=>y-x).slice(0,4).map(x=>x.toFixed(1)).join(),"HAND",a.hand,"clicks",a.click,"states",a.states,"keys",a.universalKeys,"retreat",a.minRetreat,"ups",a.barUps,"noW",a.withoutWheel+"","noB",a.withoutBar+"","perPart",a.perPart+"","choices",a.choices.join(),"bits",a.choiceBits,"rand",a.randomMedian,"push",a.pusherMedian)}
