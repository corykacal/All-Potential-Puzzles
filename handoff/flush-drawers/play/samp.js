const M=require('./lib.js'),C=M.C,live=require('./live.js'),{climb}=require('../prototype/climb.js'),fs=require('fs');
const[,,key,kinds,targets,seeds,ms,out,which]=process.argv;const[nx,ny,m]=key.split('').map(Number);
for(const kind of kinds.split(','))for(const target of targets.split(',').map(Number))for(let seed=1;seed<=+seeds;seed++){
 const R=C.rng(seed*77+1),D=kind==='drawers';const home=Array.from({length:nx+ny},()=>D?0:m%2?m>>1:1+(R()*2|0)),gem=ny-1;
 const gemAt=(g,b)=>{for(let q=0;q<b.count;q++)if(Math.floor(b.Q[q]/g.pw[nx+gem])%m===m-1)return b.D[b.Q[q]];return -1};
 const old=p=>{const g=C.compile(p),b=C.bfs(g,[C.enc(g,home)]),d=D?gemAt(g,b):b.max;return(d<0?-60+b.max:-Math.abs(target-d)*1.2)+8*Math.log10(b.count)};
 const O=which==='new'&&require('./objective.js');const score=O?p=>{const g=C.compile(p);return O.score({...p,kind,gem},g,C.bfs(g,[C.enc(g,home)]),{target})}:old;
 const r=climb({nx,ny,m,pins:nx*ny,home,score},seed,+ms);if(!r.rule)continue;
 const p={kind,nx,ny,m,home,gem:D?gem:undefined,rule:r.rule.map(x=>[...x])};const G=M.graph(p);if(G.dist[G.start]<1){console.log('fail',key,kind,target,seed);continue}
 let ok=0;for(const x of G.g.ok)ok+=x;
 const s={...M.stats(G),...live(G)},e=M.effort(G,100,{cap:3000});const row={key,kind,target,seed,which:which||'old',it:r.it,...s,legal:ok,e10:M.q(e)[0],e50:M.q(e)[1],e90:M.q(e)[2],p};fs.appendFileSync(out,JSON.stringify(row)+'\n')}
