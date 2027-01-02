const S=require("/home/user/work/lantern/final/starts/starts.js"),G=require("/home/user/work/lantern/final/logic/lantern_c.js"),fs=require("fs");
const dir="/home/user/work/lantern/final/logic/layouts/";
const q=(a,p)=>a.slice().sort((x,y)=>x-y)[Math.min(a.length-1,Math.floor(p*a.length))];
for(const f of fs.readdirSync(dir)){const L=JSON.parse(fs.readFileSync(dir+f)),t=Date.now(),B=S.open(L),ms=Date.now()-t,o=S.solve(B,0);
 // cross-check all w0=0 starts with the generator's own search
 let bad=0;const nx=c=>c;for(let a=0;a<B.n;a++){const p=B.pos[a];if(p[0])continue;const fl=S.rest(L,p,0)-1;const d=G.bfs(L,{hand:true,starts:[[p[0]+6*p[1]+36*p[2]+216*p[3],p[4]+3*p[5]+9*p[6],fl]]}).dist;if(d!==B.hands[a])bad++;}
 const H=B.hands,w=S.wins(B),hw=w.map(a=>H[a]);const sols=B.pos.map((_,a)=>S.solve(B,a));
 const D=S.spread(B,o.end);
 let u=[],m=[];for(let a=0;a<B.n;a+=3)for(let b=0;b<a;b+=3)u.push(S.unlike(sols[a].word,sols[b].word));
 console.log(f.padEnd(20),ms+"ms n",B.n,"H",o.hands,L.hands,"clk",o.clicks,L.clicks,"ways",B.ways[B.start[0]],"bad",bad,"| all",[0,.25,.5,.75,1].map(p=>q(H,p)).join("/"),"| wins",w.length,[0,.25,.5,.75,1].map(p=>q(hw,p)).join("/"),"| dist",q([...D],.5),Math.max(...D),"| ends",S.ends(B,0).length,"again",H[o.end],"| unlike",[.1,.5,.9].map(p=>q(u,p).toFixed(2)).join("/"));}
