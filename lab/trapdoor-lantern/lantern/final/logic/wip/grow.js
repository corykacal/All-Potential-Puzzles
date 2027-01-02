"use strict";
// node grow.js LEVEL POOLFILE SECS MIN_DISTANCE '{opts}' : add solved boards that differ strictly from every board already in the pool.
const fs=require("fs"),K=require("./kick.js"),X=require("./strict.js"),S9=require("./s9.js"),G=require("./g2.js");const [lv,file,secs,md]=[+process.argv[2],process.argv[3],+process.argv[4],+process.argv[5]],o={budget:20000,stale:800,heat1:3,heat2:2,leaves:12,beam:[1,1,1,2],scratch:.3,...JSON.parse(process.argv[6]||"{}")};
const P=fs.existsSync(file)?fs.readFileSync(file,"utf8").trim().split("\n").filter(Boolean).map(JSON.parse):[],Q=P.map(x=>X.pack(x.h)),sp={...S9.SPEC[lv],...(o.sp||{})};
const PAR=o.parents?fs.readFileSync(o.parents,"utf8").trim().split("\n").map(JSON.parse).map(x=>({...x,mn:x.mn.map((v,i)=>v+(i>0?2:1))})):[];
const r=G.rng(Date.now()>>>0),ri=n=>Math.floor(r()*n);let hit=0,add=0,ev=0,near=[];const t0=Date.now(),n0=P.length;
while(Date.now()-t0<secs*1000){const par=PAR.length&&(P.length<6||r()<o.pp),fresh=!par&&(P.length<6||r()<o.scratch);let z;
  if(fresh){const w=[0,0,0,0];for(let q=0;q<60;q++){const tot=sp.lo+ri(sp.hi-sp.lo+1),m=Math.min(sp.b,Math.floor(.4*tot));let left=tot;for(let f=0;f<3;f++){w[f]=sp.a+ri(m-sp.a+1);left-=w[f];}w[3]=left;if(left>=sp.a&&left<=m)break;}z=K.run([{h:{solid:[1,1,1,1],teeth:[[0,0,0],[0,0,0],[0,0,0],[0,0,0]]},mn:w}],lv,ri(1e9),{...o,mode:0});}
  else z=K.run(par?PAR:P,lv,ri(1e9),{...o,mode:r()<.7?3:1,n:6});
  ev+=z.used;if(!z.h)continue;hit++;const p=X.pack(z.h);let m=99;for(const q of Q)m=Math.min(m,X.dist(p,q));near.push(m);if(m<md)continue;add++;Q.push(p);P.push({h:z.h,d:z.ch,H:z.H,clicks:z.clicks,mn:z.R.mn,mx:z.R.mx,x:z.x});fs.appendFileSync(file,JSON.stringify(P.at(-1))+"\n");}
const T=(Date.now()-t0)/1000;near.sort((a,b)=>a-b);console.log(S9.SPEC[lv].n,"pool",n0,"->",P.length,"hits",hit,(hit/T).toFixed(2)+"/s","evals/s",(ev/T).toFixed(0),"distance to pool med",near[near.length>>1]);
