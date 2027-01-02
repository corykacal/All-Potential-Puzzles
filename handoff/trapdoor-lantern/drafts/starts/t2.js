const S=require("/home/user/work/lantern/final/starts/starts.js"),fs=require("fs");
const dir="/home/user/work/lantern/final/logic/layouts/";
const q=(a,p)=>a.slice().sort((x,y)=>x-y)[Math.min(a.length-1,Math.floor(p*a.length))];
for(const f of fs.readdirSync(dir)){const L=JSON.parse(fs.readFileSync(dir+f)),B=S.open(L);
 const sols=B.pos.map((_,a)=>S.solve(B,a)),n=B.n;const t=Date.now();
 const U=sols.map(x=>new Float32Array(n));for(let a=0;a<n;a++)for(let b=0;b<a;b++)U[a][b]=U[b][a]=S.unlike(sols[a].word,sols[b].word);
 // new[a][b] = share of a's shortest length before it can be on b's solution
 const F=sols.map(s=>S.meet(B,s.states));const t2=Date.now();
 const pack=(val,th)=>{let best=0;for(let r=0;r<30;r++){const order=[...Array(n).keys()].sort(()=>Math.random()-.5),c=[];for(const a of order)if(c.every(b=>val(a,b)>=th))c.push(a);best=Math.max(best,c.length);}return best;};
 const ud=(a,b)=>U[a][b], fr=(a,b)=>Math.min(F[b][B.start[a]]/B.hands[a],F[a][B.start[b]]/B.hands[b]);
 const o=F[0],fo=B.pos.map((_,a)=>o[B.start[a]]/B.hands[a]);
 const first=new Set(sols.map(s=>s.states.find((x,k)=>k&&Math.floor(x/n)>=2)));
 console.log(f.padEnd(20),"n",n,(t2-t)+"ms","ways",B.ways[B.start[0]],L.report.shortestSolutions,"pack U",[.2,.3,.4,.5].map(t=>pack(ud,t)).join("/"),"pack fresh",[.2,.3,.4,.5].map(t=>pack(fr,t)).join("/"),"fresh vs official",[.25,.5,.75,.9,1].map(p=>q(fo,p).toFixed(2)).join("/"),"joins after first floor0 drop",first.size);}
