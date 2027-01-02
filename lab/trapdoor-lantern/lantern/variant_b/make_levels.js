// Builds the four shipped boards, then samples more seeds to see how reliable the generator is.
const fs=require("fs"),L=require("./lanternb.js");
// solo cost: one bar alone against both wheels. The sum is what the puzzle would cost if bars did not interfere.
const solo=g=>g.ang.map((_,j)=>{const h={...g,B:1,ang:[g.ang[j]]},q=L.quick(h);return q.d;});
const out=[];
for(let l=0;l<4;l++){let r=null,best=null;for(let s=1;s<=5;s++){const t=Date.now();r=L.generate(s,l);console.log(L.LEVELS[l].name,"seed",s,r?[r.stats.hand,r.stats.clicks,"C"+r.stats.component,"br"+r.stats.meanBranching,"rm"+r.stats.removalHand.wheels+"/"+r.stats.removalHand.bars,"ser"+r.stats.serialHand,"re"+r.stats.pegsReRaisedFromDown,"dead"+r.stats.deadEnds,"ecc"+r.stats.farthestHand,"solo"+solo(r.board),"tries"+r.tries].join(" "):"FAIL",Date.now()-t+"ms");
 if(r){const a=r.stats,v=3*a.clicks/a.hand+1.5*a.meanBranching-5*a.deadEnds/a.component;if(!best||v>best.v)best={v,r};}}
 if(best){const r=best.r;const j=L.toJSON(r.board,{level:r.level,seed:r.seed,soloBars:solo(r.board),stats:r.stats});fs.writeFileSync(`level${l+1}_${r.level.toLowerCase()}.json`,JSON.stringify(j));}}
