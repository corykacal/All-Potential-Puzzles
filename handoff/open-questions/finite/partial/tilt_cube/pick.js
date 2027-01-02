require("../../../../../classics/tiltcube/tiltcube.js"); const T=PuzzleLab.engines.tiltcube;
const wall=(m,a,c,s)=>!T.open(m,a,c,s);
for (const L of [8,9,10,11]) for (let seed=1;seed<=12;seed++){ let q; try{q=T.design(L,seed);}catch(e){continue;}
 let s=T.start(); const sides=[4]; for(const m of q.path){s=T.move(q.mazes,s,m);sides.push(s.side);}
 console.log(L,seed,"D",q.D[0],"steady",q.path.length,"end",s.side,"sides",sides.join(""),"homes",q.homes.join(),"kinds",q.path.map(m=>m.kind[0]).join(""), "dep", T.keeping(q.G));}
