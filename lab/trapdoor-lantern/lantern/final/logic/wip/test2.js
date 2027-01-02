const G=require("./g2.js"),F=require("./fast.js"),{rng,pop,T}=G;
const r=rng(9),ri=n=>Math.floor(r()*n),TOOTH=[0,1,2,4,3,5,6];let n=0,bad=0,sz=0,t1=0,t2=0,big=0;
for(let q=0;q<40000;q++){const h={solid:[0,0,0,0].map(()=>1+ri(62)),teeth:[0,0,0,0].map(()=>[0,0,0].map(()=>TOOTH[ri(7)]))};
  if(!G.walls(h))continue;if(!G.build(2400)){big++;continue;}n++;
  const d=[1+ri(5),ri(6),ri(6)];let ok=true;const mine=[];
  let a=process.hrtime.bigint();G.build(2400);for(let f=1;f<4&&ok;f++){mine.push(...T[f-1]);if(T[f-1][d[f-1]]===255){ok=false;break;}G.stage(f,d[f-1]);}if(ok)mine.push(...T[3]);t1+=Number(process.hrtime.bigint()-a);
  a=process.hrtime.bigint();F.setWalls(h);F.stage(0,0,255);const his=[...F.T[0]];let ok2=true;for(let f=1;f<4&&ok2;f++){if(F.T[f-1][d[f-1]]===255){ok2=false;break;}F.stage(f,d[f-1],255,f>1?d[f-2]:-1);his.push(...F.T[f]);}t2+=Number(process.hrtime.bigint()-a);
  sz+=G.size;if(mine.join()!==his.slice(0,mine.length).join()){bad++;if(bad<4)console.log(JSON.stringify(h),d,mine.join(),his.join());}}
console.log({n,big,bad,meanSize:sz/n,usPerEvalNew:t1/n/1000,usOld:t2/n/1000});
