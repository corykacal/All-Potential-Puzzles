const G=require('/tmp/w_review/copy/logic/lantern_c.js'),fs=require('fs'),S=require('/home/user/work/lantern/final/review/solver.js');
// cores: idle parts, safe, and all layouts reproducible in scrambled order
for(let l=0;l<4;l++){let idle=0,unsafe=0,mis=0;for(const z of G.CORES[l]){const c=G.core(z),L={...c,...G.markers(c.step),sites:[0,2,4],start:{w:[0,0,0,0],b:[0,0,0]}},H=S.search(L,'hands').best;
 if(S.needed(L).list.some(x=>!(x.dh>0)))idle++;if(!G.safe(c,c.step,H))unsafe++;if(G.judge(c,c.step,G.LEVELS[l]).hands!==H)mis++}
 console.log('cores',l,'idle',idle,'unsafe',unsafe,'judge differs',mis)}
const dir='/tmp/w_review/copy/logic/layouts/';let bad=0;for(const f of fs.readdirSync(dir).reverse()){const L=JSON.parse(fs.readFileSync(dir+f)),g=G.generate(L.seed,L.level);g.report=G.report(g);if(JSON.stringify(g)!==JSON.stringify(L))bad++,console.log('not reproduced',f)}
console.log('layouts not reproduced',bad);
// targets on the 160 boards
for(let l=0;l<4;l++){const B=fs.readFileSync('b/l'+l+'.jsonl','utf8').trim().split('\n').map(JSON.parse),v=G.LEVELS[l];const o={};const t=(k,c)=>o[k]=(o[k]||0)+(c?1:0);for(const L of B){const R=L.report,H=L.hands;t('hands',H<v.hands[0]||H>v.hands[1]);t('floor',R.floorHandsMin.some((x,f)=>x<v.floor[f]));t('share',R.largestFloorShare>(v.share||.4));t('apart',R.dropsApartAtLeast<v.apart);t('rooms',R.component>v.rooms);t('rooms2',R.component>2*v.rooms);t('use',Math.min(...R.movesPerPart)<v.use);t('retraced',R.retracedMoves/H>v.retraced);t('choice',R.choiceMean<v.choice);t('forced',R.longestForced>v.forced);t('idle',R.idleFeatures);t('stuck',R.stuckStates)}
 console.log(v.name,'boards missing a target',JSON.stringify(o),'distinct hardware',new Set(B.map(L=>JSON.stringify([L.solid,L.teeth]))).size)}
for(const s of [0,-1,1.5,2**32+1,NaN,'7'])try{const L=G.generate(s,0);console.log('seed',s,'ok hands',L.hands,JSON.stringify(L.solid))}catch(e){console.log('seed',s,e.message)}
try{G.generate(1,4)}catch(e){console.log('level 4:',e.message)}
