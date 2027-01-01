const C=require('./core.js');
function start(nx,ny,m,pins,R,home){const ids=[...Array(nx*ny).keys()];for(let i=ids.length-1;i;i--){const j=R()*(i+1)|0;[ids[i],ids[j]]=[ids[j],ids[i]]}
 const rule=Array(nx*ny).fill(null);ids.slice(0,pins).forEach(k=>rule[k]=new Uint8Array(m*m).fill(1));return{nx,ny,m,rule,home}}
function climb(o,seed,ms){const R=C.rng(seed);let p=start(o.nx,o.ny,o.m,o.pins,R,o.home);const act=[...p.rule.keys()].filter(k=>p.rule[k]);
 let best=-1e9,out=null,cur=-1e9;const t0=Date.now();let it=0;
 while(Date.now()-t0<ms){it++;const f=(Date.now()-t0)/ms,T=3*(1-f)**2+.05;const nT=1+(R()*3|0),und=[];
  for(let a=0;a<nT;a++){const k=act[R()*act.length|0],c=R()*o.m*o.m|0;if(c===o.home[k/o.ny|0]*o.m+o.home[o.nx+k%o.ny])continue;p.rule[k][c]^=1;und.push([k,c])}
  let s=-1e9;if(act.every(k=>C.anchored(p.rule[k],o.m)))s=o.score(p);
  if(s>=cur||R()<Math.exp((s-cur)/T)){cur=s;if(s>best){best=s;out=p.rule.map(r=>r&&r.slice())}}else for(const[k,c]of und)p.rule[k][c]^=1}
 return{...p,rule:out,best,it}}
module.exports={climb};
if(require.main===module){const[nx,ny,m,pins,mode]=process.argv.slice(2).map((v,i)=>i<4?+v:v);
 const mid=m>>1,home=Array(nx+ny).fill(mode==='d'?0:mid);
 const score=p=>{const g=C.compile(p),b=C.bfs(g,[C.enc(g,home)]);if(mode==='d'){let best=999;for(let q=0;q<b.count;q++)if(C.dec(g,b.Q[q])[nx]===m-1){best=b.D[b.Q[q]];break}return best===999?-50+b.max:best+b.count/g.N}return b.max+2*Math.log10(b.count)};
 for(let s=1;s<4;s++){const r=climb({nx,ny,m,pins,home,score},s,+process.argv[7]||8000);const g=C.compile(r),b=C.bfs(g,[C.enc(g,home)]);console.log(nx,ny,m,'pins',pins,mode,'score',r.best.toFixed(1),'ecc',b.max,'states',b.count,'walls',r.rule.reduce((a,x)=>a+(x?x.filter(v=>!v).length:0),0),'it',r.it)}}
