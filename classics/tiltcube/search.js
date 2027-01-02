// How the cubes in tiltcube.js `seeds` were found. Prints new ones.
// node search.js [first seed] [seconds]. Expect about one cube in 50 seconds.
"use strict";
require("./tiltcube.js");
const T=PuzzleLab.engines.tiltcube, {random}=PuzzleLab;
const [first=1,seconds=300]=process.argv.slice(2).map(Number), bits=x=>(x&1)+(x>>1&1)+(x>>2);

// How close is a cube to one that judge() accepts? Lower is better.
function cost(mazes,homes) {
  const G=T.explore(mazes,homes,T.start()), d=T.distances(G,i=>G.home[i]===7)[0];
  if (d<0) return 3000;
  const path=T.solve(mazes,homes,T.start(),true,G);
  if (!path) return 2000-300*Math.max(...G.home.map(bits));
  const keep=T.keeping(G);
  return (keep<0?0:500-10*Math.min(keep,20))+20*Math.max(0,6-d)+Math.max(0,path.length-d-4);
}
const end=Date.now()+1000*seconds;
for (let seed=first;Date.now()<end;seed++) {
  const rand=random(seed), home=()=>T.inner[rand(4)];
  let sets=[0,1,2].map(a=>T.tree(rand,a)), homes=sets.map(home), best=Infinity;
  for (let still=0;still<250;still++) {
    const trial=sets.slice(), goals=homes.slice(), a=rand(3);
    if (best<Infinity) { if (rand(6)) trial[a]=T.mutate(sets[a],rand,a); else goals[a]=home(); }
    const mazes=trial.map(T.masks), c=cost(mazes,goals);
    if (c<best) still=0;
    if (c<=best) { best=c; sets=trial; homes=goals; }
    if (c<20 && T.judge(mazes,goals)) {
      console.log(JSON.stringify([...mazes.map(m=>m.join("")),goals]));
      break;
    }
  }
}
