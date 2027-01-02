// compare implementations on boards: cmp.js FILE.jsonl...
const fs=require('fs'),S=require('/home/user/work/lantern/final/review/solver.js'),G=require('/tmp/w_review/copy/logic/lantern_c.js'),P=require('/tmp/w_review/copy/play_logic2.js');
const test=fs.readFileSync('/tmp/w_review/copy/engine/gemfall/test.js','utf8');const assert=require('assert');
const few=eval('('+test.slice(test.indexOf('function fewest('),test.indexOf('function claim('))+')');
module.exports={few,S,G,P};
if(require.main===module){let bad=0,n=0,boards=[];
for(const f of process.argv.slice(2))for(const x of fs.readFileSync(f,'utf8').split('\n'))if(x.trim()){const L=JSON.parse(x);if(L.error){console.log('ERROR',L.seed,L.level,L.error);bad++;continue}
 n++;const r=S.solve(L),dead=S.deadEnds(L,r.K),nd=S.needed(L);
 const sH=r.hands,sC=r.clicks;
 const gH=G.bfs(L,{hand:true}).dist,gC=G.bfs(L).dist,pg=P.solve(L,[0,0,0,0,0,0,0,0]),tH=few(L,'hands'),tC=few(L,'clicks');
 const v={};for(const[o,nm]of[[{settleAtEnd:1},'onlyAtEnd'],[{stopAtFall:1},'stopAtFall'],[{maxRun:5},'max5'],[{maxRun:6},'max6'],[{oneFall:1},'oneFall']])v[nm]=S.search(L,'hands',o).best;
 // domination: lower floor never worse
 const idle=nd.list.filter(x=>!(x.dh>0)).map(x=>x.name);
 const ok=sH===L.hands&&sC===L.clicks&&gH===sH&&gC===sC&&pg&&pg.dist===sH&&tH===sH&&tC===sC&&!dead&&!idle.length&&r.component===L.report.component&&r.legal===L.report.legal;
 // drops in shortest click: multi falls
 const multi=Math.max(...L.clickPath.slice(1).map((s,i)=>s[7]-L.clickPath[i][7])), multiH=Math.max(...L.handPath.slice(1).map((s,i)=>s[7]-L.handPath[i][7]));
 if(!ok)bad++;
 console.log(JSON.stringify({seed:L.seed,level:L.level,ok,h:[sH,L.hands,gH,pg&&pg.dist,tH],c:[sC,L.clicks,gC,tC],comp:[r.component,L.report.component],states:r.states,dead,idle,v,multi,multiH,ms:L.ms,made:L.made,ways:L.report.shortestSolutions}));}
console.log(n,'boards,',bad,'bad');}
