const {layout}=require("lab/manifest/dials.js"),G=JSON.parse(require("fs").readFileSync("handoff/open-questions/counterexamples/partial/engines/atlas2.json"));
let bad={plane:[],ball:[]},minr=1,big=0;
for(const pairs of G){const E=new Set(pairs.map(p=>p.split("-").sort().join("-")));
 for(const ball of [false,true]){const key=ball?"ball":"plane";try{const l=layout(pairs,{ball}),n=l.names.length;let worst=0,sep=9,why="";
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let gap;if(ball){const a=l.caps[i],b=l.caps[j],c=a.axis.reduce((s,x,k)=>s+x*b.axis[k],0);gap=(Math.acos(Math.max(-1,Math.min(1,c)))*180/Math.PI-a.angle-b.angle)/Math.min(a.angle,b.angle);}
    else{const a=l.discs[i],b=l.discs[j];gap=(Math.hypot(a.x-b.x,a.y-b.y)-a.r-b.r)/Math.min(a.r,b.r);}
    if(E.has([l.names[i],l.names[j]].sort().join("-")))worst=Math.max(worst,Math.abs(gap));else sep=Math.min(sep,gap);}
  if(!ball){const r=l.discs.map(d=>d.r);minr=Math.min(minr,Math.min(...r)/Math.max(...r));}
  if(!(worst<1e-4)||!(sep>1e-3))bad[key].push([pairs.join(" "),worst,sep]);}catch(e){bad[key].push([pairs.join(" "),e.message]);}}}
console.log(G.length,"webs; bad plane",bad.plane.length,"bad ball",bad.ball.length,"smallest/largest",minr);for(const k in bad)console.log(k,bad[k].slice(0,8));
const cnt={};for(const k in bad)for(const b of bad[k]){const m=k+" | "+(typeof b[1]==="string"?b[1]:"geometry");cnt[m]=(cnt[m]||0)+1;}console.log(cnt);
require("fs").writeFileSync("bad2.json",JSON.stringify(bad.plane.map(b=>b[0])));
