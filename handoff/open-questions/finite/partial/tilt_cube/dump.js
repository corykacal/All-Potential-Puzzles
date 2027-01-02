// writes generated cubes as text: length seed D steady mazes homes endside kinds sides
require("../../../../../classics/tiltcube/tiltcube.js"); const T=PuzzleLab.engines.tiltcube;
for (const L of process.argv[2].split(",").map(Number)) for (let seed=+process.argv[3];seed<=+process.argv[4];seed++){ let q; try{q=T.design(L,seed);}catch(e){console.log(L,seed,"none");continue;}
 let s=T.start(); const sides=[]; for(const m of q.path){s=T.move(q.mazes,s,m);sides.push(m.to);}
 console.log(L,seed,q.D[0],q.path.length,q.mazes.map(m=>m.join("")).join(" "),q.homes.join(" "),s.side,q.path.map(m=>m.kind[0]).join(""),sides.join(""),Math.max(...q.D),q.reset,q.G.keys.length);}
