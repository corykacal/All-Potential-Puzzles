// Feel proxies: an aimless player who never immediately undoes a move; what blocks a wheel; how long each stroke is.
const fs=require("fs"),L=require("./lanternb.js");
for(const f of process.argv.slice(2)){const j=JSON.parse(fs.readFileSync(f)),g=L.fromJSON(j),q=L.quick(g),{m,ups}=q,st=L.stepper(m),r=L.rng(5),T=[];
 for(let k=0;k<400;k++){let s=ups[Math.floor(r()*ups.length)],last="",n=0;while(!L.isDown(m)(s)&&n<20000){const o=[];for(let p=0;p<5;p++)for(const d of[-1,1]){let t=st(s,p,d);if(t>=0)o.push([p,d]);}let c=o.filter(x=>x[0]+","+-x[1]!==last);if(!c.length)c=o;const[p,d]=c[Math.floor(r()*c.length)];let e=st(s,p,d);while(r()<0.5){const t=st(e,p,d);if(t<0)break;e=t;}s=e;last=p+","+d;n++;}T.push(n);}T.sort((a,b)=>a-b);
 let b1=0,b=0;for(const s of q.comp.order){const{w,b:bb}=L.decode(m,s);for(let i=0;i<2;i++)for(const d of[1,-1]){const x=g.ang.filter((a,k)=>!g.H[i][bb[k]*12+L.mod(a-w[i]-(d>0?1:0),12)]).length;if(x){b++;if(x===1)b1++;}}}
 const mv=j.stats.moves,one=mv.filter(x=>/[+-]1$/.test(x)).length;
 console.log(f,"aimless median",T[200],"p90",T[360],"| blocked turns with one culprit",(100*b1/b).toFixed()+"%","| single-click moves",one+"/"+mv.length,"| grooves",L.edges(g),"| starts",j.stats.startPoses+" of "+j.stats.allUpPosesAnyComponent,"wins",j.stats.winPoses+" of "+j.stats.allDownPosesAnyComponent,"solo",j.soloBars.join(),"\n  ",mv.join(" "));}
