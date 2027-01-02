// Proves the rule with a second solver, replays every solution, and checks a case
// that must fail. Run: node lab/engine/birdcage/test.js
"use strict";
const assert=require("node:assert"),{load}=require("../load.js");
// Second solver, written from the README. It walks single steps on a list of
// "z,a,b,c" words and counts a run of steps of one kind as one move.
function second(L) {
  const A=L.headings,Z=L.levels,p=L.posts,mod=x=>(x+A)%A,key=s=>s.join(",");
  const along=(s,i,e)=>{ // one step of one kind, or null
    const t=s.slice();
    if (i===0) { const row=e>0?s[0]:s[0]-1; if (row<0 || !p.every((q,k)=>q.v[row*A+s[k+1]]===1)) return null; t[0]+=e; return t; }
    const from=e>0?s[i]:mod(s[i]-1); if (p[i-1].h[s[0]*A+from]!==1) return null; t[i]=mod(s[i]+e); return t;
  };
  let edge=[[0,0,0,0]],cost=0; const seen=new Set([key(edge[0])]);
  while (edge.length) {
    const next=[]; cost++;
    for (const s of edge) for (let i=0;i<4;i++) for (const e of [1,-1]) {
      let t=s; for (let n=0;n<Math.max(A,Z);n++) {
        t=along(t,i,e); if (!t) break; if (t[0]===Z) return {moves:cost,places:seen.size};
        if (!seen.has(key(t))) { seen.add(key(t)); next.push(t); }
      }
    }
    edge=next;
  }
  return {moves:Infinity,places:seen.size};
}
let count=0;
for (const level of [0,1,2,3]) for (const seed of [42,0,7,1234]) {
  const {result:r}=load(__dirname,{seed,level}),L=r.layout,two=second(L);
  assert.equal(two.moves,r.difficulty.value,"the two solvers disagree at level "+level+" seed "+seed);
  let s=r.rig.start; assert(!r.rig.won(s));
  for (const id of r.rig.solution) { const m=r.rig.moves(s).find(m=>m.id===id); assert(m,"step "+id+" is not legal"); s=m.to; }
  assert(r.rig.won(s),"the solution does not lift the cage off"); count++;
  // Every post has one way out at the top, and the cage needs all three at once.
  for (const p of L.posts) assert.equal(p.v.slice(-L.headings).reduce((a,b)=>a+b),1);
  // Close one of the three ways out: nobody can win any more.
  const shut=structuredClone(L); shut.posts[1].v.fill(0,-L.headings);
  assert.equal(second(shut).moves,Infinity); assert.equal(BirdCage.solve(shut),null);
}
console.log("ok: "+count+" puzzles, two solvers agree, all solutions replay, closed tops cannot be won");
