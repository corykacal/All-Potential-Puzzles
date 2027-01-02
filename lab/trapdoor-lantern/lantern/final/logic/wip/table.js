"use strict";
// node table.js LEVEL FROM TO : generate the seeds, print timing and variety, keep the boards in table_LEVEL.jsonl
const fs=require("fs"),path=require("path"),G=require("../lantern_c.js"),X=require("./strict.js");const [lv,a,b]=process.argv.slice(2).map(Number),ms=[],P=[],S=[],H={},made={};let hash=0;const out=[];
for(let s=a;s<=b;s++){const t=process.hrtime.bigint(),L=G.generate(s,lv);ms.push(Number(process.hrtime.bigint()-t)/1e6);for(const c of JSON.stringify([L.solid,L.teeth,L.pocket,L.exit,L.handPath,L.clickPath]))hash=Math.imul(hash,31)+c.charCodeAt(0)|0;
  const per=[0,0,0,0],mv=[];L.handPath.slice(1).forEach((t,k)=>{const u=L.handPath[k];per[u[7]]++;mv.push([0,1,2,3,4,5,6].find(p=>u[p]!==t[p]));});P.push(X.pack(L));S.push(X.shape(mv,per));H[L.hands]=(H[L.hands]||0)+1;made[L.made]=(made[L.made]||0)+1;out.push(JSON.stringify(L));}
const n=ms.length,nh=P.map(()=>99),ns=P.map(()=>99);let same=0,close=0;for(let i=0;i<n;i++)for(let j=0;j<i;j++){const d=X.dist(P[i],P[j]),e=X.sdist(S[i],S[j]);if(!d)same++;if(e<4)close++;nh[i]=Math.min(nh[i],d);nh[j]=Math.min(nh[j],d);ns[i]=Math.min(ns[i],e);ns[j]=Math.min(ns[j],e);}
const g=[];for(const s of S)if(!g.some(q=>X.sdist(s,q)<4))g.push(s);for(const v of [ms,nh,ns])v.sort((x,y)=>x-y);
console.log(G.LEVELS[lv].name.padEnd(7),n+" seeds","| ms median",ms[n>>1].toFixed(0),"worst",ms[n-1].toFixed(0),"|",JSON.stringify(made),"| hands",JSON.stringify(H),"| same hardware",same,"nearest hardware min/med",nh[0]+"/"+nh[n>>1],"| solution groups",g.length,"nearest shape min/med",ns[0]+"/"+ns[n>>1],"| hash",hash);
fs.writeFileSync(path.join(__dirname,"table_"+lv+".jsonl"),out.join("\n")+"\n");
