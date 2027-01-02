// all-down goal, narrow notches: size choice, and evenly spaced bars vs free stations
const Z=require("./lantern.js");
for(const c of [{K:6,S:4,W:3,B:3},{K:6,S:4,W:3,B:3,even:1},{K:6,S:3,W:3,B:3,even:1},{K:8,S:4,W:3,B:4,even:1},{K:6,S:4,W:3,B:4},{K:5,S:4,W:3,B:3},{K:6,S:4,W:4,B:3,even:1},{K:6,S:3,W:3,B:6},{K:6,S:4,W:2,B:5}]){
  const H=c.S-1+2*c.W,P={...c,H,pad:Math.max(1,Math.floor((H-2*c.W+1)/2))};
  const res=[];let bl,b=-1,s=1;const t=Date.now();
  while(Date.now()-t<24000){const r=Z.search(P,s++,400);res.push(r.best);if(r.best>b){b=r.best;bl=r.L}}
  const a=Z.analyse(bl);console.log(JSON.stringify(c),"runs",res.length,"best",res.sort((x,y)=>y-x).slice(0,6).join(),"clicks",a.click,"states",a.states,"keys",a.universalKeys,"retreat",a.minRetreat,"ups",a.barUps,"noW",a.withoutWheel+"","noB",a.withoutBar+"","perPart",a.perPart+"","movable",a.movableAlongRoute.join(""))}
