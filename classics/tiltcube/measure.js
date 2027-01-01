// Quality of generated cubes. node measure.js [cubes per level] [lengths...]
"use strict";
require("./tiltcube.js");
const T=PuzzleLab.engines.tiltcube, {random}=PuzzleLab;
const [count=20,...lengths]=process.argv.slice(2).map(Number);
const middle=a=>[...a].sort((x,y)=>x-y)[a.length>>1];
const bits=x=>(x&1)+(x>>1&1)+(x>>2);

function measure(q,seed) {
  const {G,D,mazes,homes,path}=q, rand=random(seed), at=G.keys.map(T.unpack), r={};
  r.states=G.keys.length; r.farthest=Math.max(...D); r.reset=q.reset;
  const tips=T.explore(mazes,homes,T.start(),false), only=T.distances(tips,i=>tips.home[i]===7)[0];
  r.tipsOnly=only<0?NaN:only;
  let idle=0, idleTips=0, unsure=0, tipCount=0;
  G.out.forEach((row,i)=>row.forEach((j,x)=>{
    const {side,balls}=at[i], still=at[j].balls.every((c,a)=>c===balls[a]), m=T.moves[side][x];
    idle+=still;
    if (m.kind==="tip") { tipCount++; idleTips+=still; }
    unsure+=balls.some((c,a)=>T.fast(mazes[a],a,c,side,m.to,m.kind!=="tip").length>1);
  }));
  r.idleTips=idleTips/tipCount; r.idleMoves=idle/tipCount/3; r.speedMatters=unsure/tipCount/3;
  // Random play, with and without a habit of keeping balls that are home.
  for (const careful of [false,true]) {
    let wins=0;
    for (let t=0;t<200;t++) {
      let i=0;
      for (let k=0;k<200 && G.home[i]!==7;k++) {
        let row=G.out[i];
        if (careful && rand(20)) { const keep=row.filter(j=>!(G.home[i]&~G.home[j])); if (keep.length) row=keep; }
        i=row[rand(row.length)];
      }
      wins+=G.home[i]===7;
    }
    r[careful?"carefulWins":"randomWins"]=wins/200;
  }
  // From how many positions with two balls home can the third come home while they stay?
  const keep=new Uint8Array(G.keys.length), queue=[];
  G.home.forEach((h,i)=>{ if (h===7) { keep[i]=1; queue.push(i); } });
  for (const i of queue) for (const j of G.back[i])
    if (!keep[j] && !(G.home[j]&~G.home[i])) { keep[j]=1; queue.push(j); }
  for (const k of [1,2]) {
    const all=G.keys.map((_,i)=>i).filter(i=>bits(G.home[i])===k);
    r[k===1?"oneHomeCanFinish":"twoHomeCanFinish"]=all.filter(i=>keep[i]).length/all.length;
  }
  // Exact search over every route: home exactly one ball, then exactly two, then
  // all three, with no ball ever leaving. 1 means such a route exists.
  let late=queue.filter(i=>G.home[i]===7);
  for (const k of [2,1]) {
    const seen=new Uint8Array(G.keys.length), found=[];
    const add=j=>{ if (!seen[j]) { seen[j]=1; found.push(j); } };
    for (const i of late) for (const j of G.back[i]) if (bits(G.home[j])===k && !(G.home[j]&~G.home[i])) add(j);
    for (const i of found) for (const j of G.back[i]) if (G.home[j]===G.home[i]) add(j);
    late=found;
  }
  r.someOneByOneRoute=+(late.length>0);
  r.leans=path.filter(m=>m.kind!=="tip").length; r.lightLeans=path.filter(m=>m.kind==="light lean").length;
  const ways=new Map(), way=i=>{
    if (!D[i]) return 1;
    if (!ways.has(i)) ways.set(i,[...new Set(G.out[i])].filter(j=>D[j]===D[i]-1).reduce((s,j)=>s+way(j),0));
    return ways.get(i);
  };
  r.shortestRoutes=way(0);
  return r;
}
module.exports={measure,middle};
if (require.main===module) for (const length of lengths.length?lengths:[6,8,10,12]) {
  const rows=[], ms=[]; let lost=0;
  for (let seed=0;seed<count;seed++) {
    const t=Date.now();
    try { rows.push(measure(T.design(length,seed),seed)); } catch (e) { lost++; }
    ms.push(Date.now()-t);
  }
  console.log(`\n${length} moves: ${rows.length} of ${count} seeds gave a cube, median ${middle(ms)} ms, slowest ${Math.max(...ms)} ms`);
  for (const k of Object.keys(rows[0])) {
    const v=rows.map(r=>r[k]), good=v.filter(x=>!Number.isNaN(x));
    console.log("  "+k.padEnd(18)+(good.length?[middle(good),Math.min(...good),Math.max(...good)].map(x=>+x.toFixed(2)).join("  "):"none")+
      (good.length<v.length?`  (${v.length-good.length} cubes have none)`:""));
  }
}
