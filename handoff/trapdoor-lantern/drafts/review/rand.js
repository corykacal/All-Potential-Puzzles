// random boards, not from the generator: do all implementations agree, also on unsolvable ones and on boards with double falls?
const {few,S,G,P}=require('./cmp.js');const r=G.rng(12345),ri=n=>Math.floor(r()*n);
let n=0,bad=0,sol=0,twice=0,d11=0,v={onlyAtEnd:0,stopAtFall:0,max5:0,max6:0,max10:0,max11:0,oneFall:0},aligned=0,ex=[];const lim=+process.argv[2]||400;const t0=Date.now();
while(n<lim){const L={sites:[0,2,4],solid:[0,0,0,0].map(()=>1+ri(62)),teeth:[0,0,0,0].map(()=>[0,0,0].map(()=>[0,1,2,4,3,5,6][ri(7)])),pocket:[0,0,0,0].map(()=>ri(6)),exit:ri(6),start:{w:[0,0,0,0],b:[0,0,0]}};
 const C=S.compile(L);if(!C.legal[0])continue;if(L.pocket[0]===L.pocket[1]){aligned++;continue}if(S.component(L,C).size>2400)continue;
 n++;const R=S.search(L,'hands',{},C),K=S.search(L,'clicks',{},C),h=R.best,c=K.best;const f=x=>x<0||x===null?Infinity:x;
 const pg=P.solve(L,[0,0,0,0,0,0,0,0]),got=[f(G.bfs(L,{hand:true}).dist),pg?pg.dist:Infinity,few(L,'hands')],gc=[f(G.bfs(L).dist),few(L,'clicks')];
 if(h<Infinity)sol++;
 // generator's fast engine (judge) on the same board
 const lev={...G.LEVELS[0],apart:1},y=G.judge(L,G.steps(L),lev);const jh=y.hands===undefined?Infinity:y.hands;
 if(got.some(x=>x!==h)||gc.some(x=>x!==c)||jh!==h){bad++;ex.push({L,h,got,c,gc,jh})}
 if(h<Infinity){const p=S.pathOf(R).states;if(p.some((s,i)=>i&&s[7]-p[i-1][7]>1))twice++;
 for(const k in v){const o=k==='onlyAtEnd'?{settleAtEnd:1}:k==='stopAtFall'?{stopAtFall:1}:k==='oneFall'?{oneFall:1}:{maxRun:+k.slice(3)};if(S.search(L,'hands',o,C).best!==h)v[k]++;}}
}
console.log({n,sol,bad,twice,alignedSkipped:aligned,v,ms:Date.now()-t0});console.log(JSON.stringify(ex.slice(0,3)));
