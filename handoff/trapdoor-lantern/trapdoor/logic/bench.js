// node bench.js <level 0-3 or all> <seeds> [options JSON] [generator file]
// Prints min/median/max of what each level measures, one row per quantity.
"use strict";
const path = require("path");
const [which="all", count="60", opt="{}", file="trapdoor.js"] = process.argv.slice(2);
const T = require(path.resolve(__dirname,file)), options = JSON.parse(opt);
const mid = a => a.slice().sort((x,y) => x-y)[a.length>>1];
const show = a => [Math.min(...a),mid(a),Math.max(...a)].map(x => +x.toFixed(2)).join("/");

// A simulated newcomer: goes to the least-seen neighbour, never the plate just moved.
function explorer(y, trials=101) {
  const n = y.n, open = T.KEYS.map(k => new Set(y.mazes[k].edges.map(e => e.flat().join())));
  const ok = (p,k,d) => {
    const q = Math.min(p[k],p[k]+d);
    return k<2 ? [0,1].every(j => open[2*k+j].has([n-2-q,p[2+j],n-1-q,p[2+j]].join()))
               : [0,1].every(i => open[2*i+k-2].has([n-1-p[i],q,n-1-p[i],q+1].join()));
  };
  const memo = {}, goal = y.home.join();
  const next = p => memo[p] || (memo[p] = [0,1,2,3].flatMap(k => [-1,1].flatMap(d => {
    const o = [], q = p.slice();
    while (q[k]+d>=0 && q[k]+d<n && ok(q,k,d)) { q[k]+=d; o.push([k,q.slice()]); }
    return o;
  })));
  let s = 12345;
  const rand = () => (s=(s*1103515245+12345)%2147483648)/2147483648, out = [];
  for (let t=0; t<trials; t++) {
    let p = y.start, last = -1, c = 0;
    const seen = {};
    while (p.join()!==goal && c<20000) {
      seen[p] = (seen[p]||0)+1;
      let o = next(p).filter(([k]) => k!==last);
      if (!o.length) o = next(p);
      const low = Math.min(...o.map(([,q]) => seen[q]||0));
      o = o.filter(([,q]) => (seen[q]||0)===low);
      const [k,q] = o[Math.floor(rand()*o.length)];
      p = q; last = k; c++;
    }
    out.push(c);
  }
  return mid(out);
}

for (const level of which==="all" ? [0,1,2,3] : [+which]) {
  const rows = {}, add = (k,v) => (rows[k] = rows[k]||[]).push(v), arms = {};
  for (let seed=1; seed<=+count; seed++) {
    const t = Date.now();
    let y;
    try { y = T.generate(seed,level,options); } catch (e) { add("failed",1); continue; }
    const s = y.solution, q = y.stats, len = s.slides;
    add("ms",Date.now()-t); add("missed targets",y.recipe.misses); add("slides",len); add("clicks",s.clicks);
    add("stops per slide",s.moves.reduce((a,[,d]) => a+Math.abs(d),0)/len);
    add("one-stop share",s.moves.filter(([,d]) => Math.abs(d)===1).length/len);
    add("reversal share",q.reversals/len); if ("undone" in q) add("undone share",q.undone/len);
    if ("fresh" in q) add("new-ground share",q.fresh/len);
    if (q.corridor_to_home) add("least maze steps to home",Math.min(...q.corridor_to_home));
    add("mean choices",q.mean_choices); add("decision share",q.decision_share);
    add("longest forced run",q.longest_forced_run); add("two-plate run",q.longest_two_plate_run);
    add("states",q.reachable); add("farthest",q.farthest); add("dead-end depth",q.dead_end_depth);
    add("left after opening a maze",Math.max(...Object.values(q.slides_without_maze))/len);
    add("least cells used",Math.min(...q.cells_used)); add("explorer slides",explorer(y));
    if (q.longest_wall_lever) { const a = Math.max(...q.longest_wall_lever); add("wall lever",a); arms[a]=(arms[a]||0)+1; }
    if (q.home_exits) add("home exits",Math.max(...q.home_exits));
    if ("stranded" in q) add("stranded drops",q.stranded);
  }
  console.log(`\n${T.LEVELS[level].name}, ${count} seeds (min/median/max)`);
  for (const [k,v] of Object.entries(rows)) console.log("  "+k.padEnd(28)+show(v)+(k==="missed targets" ? `   above 0: ${v.filter(x => x>0).length}` : ""));
  if (Object.keys(arms).length) console.log("  puzzles by longest lever   ",JSON.stringify(arms));
}
