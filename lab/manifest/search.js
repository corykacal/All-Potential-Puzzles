// Find dials whose rules make a deep puzzle on a given web.
//
//   node lab/manifest/search.js SOLID SEED [TRIALS] [LIMIT] [picture]
//
// Every dial with d neighbours gets d settings and a random set of teeth. All
// positions that can be reached from one legal position are explored. The one
// farthest out becomes the win: a rope is laid over the dials so that it closes
// into one loop there. Every other position where the rope happens to close is
// found too, and the distance to the nearest of them all is what counts. With
// `picture` there is no rope: a picture is whole in one position only.
"use strict";
const W=require("./web.js"),L=require("./lean.js"),{range}=L;

// Numbers in [0,1) that are the same on every computer.
function stream(seed) { let s=(seed*2654435761+12345)%2147483647||1; return ()=>{ s=s*48271%2147483647; return s/2147483647; }; }
const slotsOf=web=>i=>range(web.around[i].length),settingsOf=web=>web.around.map(a=>a.length);

// Everything about one pattern: who blocks whom, the rope, every win, and how
// far each position is from a win.
function solve(web,teeth,walk,win,limit=3e6) {
  const settings=settingsOf(web),slots=slotsOf(web),game=L.game(web,teeth.map((m,i)=>L.rim(settings[i],settings[i],m,slots(i))));
  const key=walk?null:game.code(win),rope=walk&&L.ropes(web,walk,win,settings,slots),done=walk?L.closed(web,rope,settings,slots):s=>game.code(s)===key,reach=L.explore(game,[win],limit); if (!reach) return null;
  const wins=reach.codes.map(game.state).filter(done),from=L.explore(game,wins,limit);
  return {web,teeth,walk,win,settings,slots,game,rope,done,wins,from};
}
function search(web,seed,{trials=6000,limit=30000,least=100,keep=6,wins=1,picture=false}={}) {
  const random=stream(seed),settings=settingsOf(web),slots=slotsOf(web),n=settings.length,best=[];
  for (let t=0;t<trials;t++) {
    const teeth=settings.map(m=>{ const q=.25+.3*random(); return range(m).reduce((s,k)=>random()<q?s|1<<k:s,0); });
    const game=L.game(web,teeth.map((m,i)=>L.rim(settings[i],settings[i],m,slots(i)))); let first=null;
    for (let k=0;k<300 && !first;k++) { const s=settings.map(m=>Math.floor(random()*m)); if (game.legal(s)) first=s; }
    const reach=first && L.explore(game,[first],limit),floor=best.length<keep?8:best.at(-1).depth;
    if (!reach || reach.size<least || reach.depth<=floor) continue;
    const win=game.state(reach.codes.at(-1)),walk=picture?null:L.loops(web,random,1)[0]; if (!walk && !picture) continue;
    const made=solve(web,teeth,walk,win); if (made.wins.length>wins || made.from.depth<=floor) continue;
    best.push({depth:made.from.depth,wins:made.wins.length,size:made.from.size,choices:+made.from.choices.toFixed(2),teeth,walk,win});
    best.sort((a,b)=>b.depth-a.depth); best.length=Math.min(best.length,keep);
  }
  return best;
}
module.exports={search,solve,stream,slotsOf,settingsOf};
if (require.main===module) {
  const [solid="dodecahedron",seed="1",trials="6000",limit="30000",goal=""]=process.argv.slice(2);
  for (const b of search(W.solid(solid),+seed,{trials:+trials,limit:+limit,picture:goal==="picture"})) console.log(JSON.stringify(b));
}
