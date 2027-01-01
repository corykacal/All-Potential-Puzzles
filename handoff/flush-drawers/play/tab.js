const fs=require('fs'),M=require('./lib.js');const r=process.argv.slice(2).flatMap(f=>fs.readFileSync(f,'utf8').trim().split('\n').map(JSON.parse)).filter(x=>x.depth>0);
const g={};for(const x of r){const k=[x.key,x.kind,'T'+x.target,x.which].join(' ');(g[k]??=[]).push(x)}
const F=['depth','n','legal','br','forced','live','dull','must','dead','away','counter','e10','e50','e90'];const med=a=>M.q(a,[.5])[0];
console.log('group'.padEnd(24),F.join(' '));for(const k of Object.keys(g).sort())console.log(k.padEnd(24),F.map(f=>+med(g[k].map(x=>Math.min(x[f],3000))).toFixed(2)).join(' '),'#'+g[k].length);
const rk=a=>{const o=a.map((v,i)=>[v,i]).sort((x,y)=>x[0]-y[0]),z=[];o.forEach((x,i)=>z[x[1]]=i);return z};
const cor=(a,b)=>{const n=a.length,x=rk(a),y=rk(b),m=(n-1)/2;let s=0,t=0;for(let i=0;i<n;i++){s+=(x[i]-m)*(y[i]-m);t+=(x[i]-m)**2}return s/t};
for(const kd of['drawers','flush']){const z=r.filter(x=>x.kind===kd);console.log(kd,z.length,'spearman with e50:',F.slice(0,11).map(f=>f+' '+cor(z.map(x=>x[f]),z.map(x=>x.e50)).toFixed(2)).join(', '),'depth*log n',cor(z.map(x=>x.depth*Math.log(x.n)),z.map(x=>x.e50)).toFixed(2));
 console.log('   with effort ratio e50/depth:',F.slice(0,11).map(f=>f+' '+cor(z.map(x=>x[f]),z.map(x=>x.e50/x.depth)).toFixed(2)).join(', '))}
