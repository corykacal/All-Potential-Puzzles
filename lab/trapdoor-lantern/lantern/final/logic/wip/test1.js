// compare staged evaluator with the old bfs on random hardware+markers
const F=require("./fast.js"),O=require("/home/user/work/lantern/variant_c/lantern_c.js");
const r=F.rng(5),ri=n=>Math.floor(r()*n);let n=0,bad=0,solv=0;
for(let q=0;q<6000;q++){const h={solid:[0,0,0,0].map(()=>1+ri(62)),teeth:[0,0,0,0].map(()=>[0,0,0].map(()=>[0,1,2,4,3,5,6][ri(7)]))};
 const pocket=[0,0,0,0].map(()=>ri(6)),exit=ri(6);
 const A={...h,pocket,exit};const b=O.bfs(A,{hand:true});
 F.setWalls(h);if(F.Wall[0]&&(F.HOT[0]&~F.Wall[0])){if(b.dist!==-1)bad++;continue;}
 // if the gem falls at once the old returns -1
 const d=[0,1,2].map(f=>(pocket[f+1]-pocket[f]+6)%6);d.push((exit-pocket[3]+6)%6);
 if(d[0]===0)continue; n++;
 let t=0,ok=true;F.stage(0,0,255);for(let f=0;f<4;f++){if(F.T[f][d[f]]===255){ok=false;break;}if(f<3)F.stage(f+1,d[f],255,f>0?d[f-1]:-1);}
 const v=ok?F.T[3][d[3]]:-1;if(v!==b.dist){bad++;if(bad<5)console.log(q,v,b.dist,JSON.stringify(A));}else if(v>0)solv++;}
console.log({n,bad,solv});
