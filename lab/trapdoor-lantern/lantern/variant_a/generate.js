// node generate.js <seed> <level 1-4>  -> layout JSON on stdout. Deterministic.
"use strict";
const Z=require("./lantern.js");
const P={K:6,S:4,W:3,B:3,H:9,pad:2,even:1,maxTeeth:4};
// median moves of a random no-take-back player: keeps levels ordered by wandering as well as by length
const WANDER=[null,[0,350],[350,1000],[1000,2000],[2000,1e9]];
const TARGET=[null,[7,10],[13,14],[19,20],[24,99]];
// every wheel setting that is legal with all pegs up: how many of them can be solved?
function upStarts(L,full){const C=Z.compile(L);let legal=0,solv=0;for(let x=0;x<C.K**C.W;x++){const v=Z.decode(C,x).slice(0,C.W).concat(Array(C.B).fill(0));if(!Z.legal(C,v))continue;legal++;if(full.dist[x]>=0)solv++}return{legal,solv,nearest:Z.bfs(C,"hand",{anyUp:true}).d}}
// drop teeth and notches that change nothing anyone could reach
function prune(L){const sig=M=>{const r=Z.bfs(Z.compile(M),"hand",{full:true});return r.d+"/"+r.size};const s=sig(L);let M=L;
  for(let j=0;j<L.bars.length;j++)for(const t of L.bars[j].teeth){const N=JSON.parse(JSON.stringify(M));N.bars[j].teeth=N.bars[j].teeth.filter(x=>x!==t);if(N.bars[j].teeth.length&&sig(N)===s)M=N}
  for(let i=0;i<L.wheels.length;i++)for(let k=0;k<L.K;k++)if(M.wheels[i].notch[k]){const N=JSON.parse(JSON.stringify(M));N.wheels[i].notch[k]=0;if(sig(N)===s)M=N}
  return M}
// relabel wheel settings so that 0,0,0 is an all-up start nearest to the win: the quoted minimum then holds for every start
function home(L){const C=Z.compile(L),p=Z.bfs(C,"hand",{path:true,anyUp:true}).path;if(!p)return L;const M=JSON.parse(JSON.stringify(L));
  M.wheels.forEach((w,i)=>{const r=p[0][i],rot=a=>a.map((_,c)=>a[((c-r)%L.K+L.K)%L.K]);w.notch=rot(w.notch);w.join=rot(w.join)});return M}
function gates(a,lo,hi){return a.hand>=lo&&a.hand<=hi&&a.universalKeys===0&&a.minRetreat>=1&&a.perPart.every(x=>x>=1)
  &&a.withoutWheel.every(d=>d<a.hand)&&a.withoutBar.every(d=>d<a.hand)}
function generate(seed,level,maxTries=400){const[lo,hi]=TARGET[level],iters=level===4?500:200;
  const score=M=>{const C=Z.compile(M),h=Z.bfs(C,"hand",{path:true,anyUp:true});if(h.d<1)return -1;const bits=Z.routeChoice(C,h.path).reduce((s,x)=>s+Math.min(2,Math.log2(Math.max(1,x))),0);
    const off=h.d<lo?lo-h.d:h.d>hi?h.d-hi:0;return 40-3*off+(level===4?.35*h.d+bits:bits)};
  for(let t=0;t<maxTries;t++){const sub=(Math.imul(seed,7919)+t*104729+level*15485863)>>>0;
    const r=Z.search(P,sub,iters,score);if(!r.L||r.best<0)continue;const L=prune(home(r.L));const a=Z.analyse(L);if(!gates(a,lo,hi)||a.randomMedian<WANDER[level][0]||a.randomMedian>WANDER[level][1])continue;
    const full=Z.bfs(Z.compile(L),"hand",{full:true}),u=upStarts(L,full);if(u.legal!==u.solv||u.nearest!==a.hand)continue; // start = "all pegs up", no marks needed
    return{seed,level,tries:t+1,...L,analysis:{...a,upStarts:u}}}
  return null}
module.exports={generate,upStarts,prune,P};
if(require.main===module){const r=generate(+process.argv[2]||1,+process.argv[3]||1);console.log(JSON.stringify(r))}
