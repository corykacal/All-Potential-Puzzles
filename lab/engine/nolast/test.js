// Tests for Heartbreak. The second solver below is written from the README's
// rules and shares no code with the engine: it works with small steps of real
// motion instead of algebra.
//   node lab/engine/nolast/test.js
"use strict";
const assert=require("node:assert"),path=require("node:path");
const {load}=require(path.join(__dirname,"../load.js"));
let count=0; const test=(name,f)=>{ const t=Date.now(); f(); count++; console.log("ok   "+name+"  "+(Date.now()-t)+" ms"); };

// Rule: a crack opens only along its own line. Try to push a set of groups apart
// by relaxation: random outward speeds, then repeatedly remove sideways slip
// and keep every crack opening. It converges only if one motion opens them all.
function canOpen(seams,groups,rand) {
  const at=p=>groups.findIndex(g=>g.includes(p)),list=seams.map(s=>[at(s.a),at(s.b),s.dir]).filter(([i,j])=>i>=0&&j>=0&&i!==j);
  const reach=new Set([0]); for (let k=0;k<groups.length;k++) for (const [i,j] of list) if (reach.has(i)||reach.has(j)) { reach.add(i); reach.add(j); }
  if (reach.size<groups.length) return false;
  for (let tries=0;tries<3;tries++) {
    const v=groups.map(()=>[rand()-.5,rand()-.5]);
    for (let it=0;it<6000;it++) {
      let worst=0;
      for (const [i,j,d] of list) {
        const x=v[j][0]-v[i][0],y=v[j][1]-v[i][1],along=Math.max(1,x*d[0]+y*d[1]),ex=(along*d[0]-x)/2,ey=(along*d[1]-y)/2;
        v[j][0]+=ex; v[j][1]+=ey; v[i][0]-=ex; v[i][1]-=ey; worst=Math.max(worst,Math.hypot(ex,ey)/along);
      }
      if (worst<1e-5) return true;
      if (Math.max(...v.flat().map(Math.abs))>1e4) break;
    }
  }
  return false;
}
function second(layout,hands) {
  let seed=1; const rand=()=>(seed=(seed*48271)%2147483647)/2147483647,n=layout.seeds.length,memo=new Map(),name=s=>s.map(g=>[...g].sort().join("")).sort().join(" ");
  const start=[...Array(n).keys()].map(i=>[i]),seen=new Map([[name(start),{s:start,to:[]}]]),todo=[start];
  for (const s of todo) for (let code=1;code<2**s.length;code++) {
    const pick=s.filter((_,i)=>code>>i&1); if (pick.length<2 || pick.length>hands) continue;
    const k=name(pick); if (!memo.has(k)) memo.set(k,canOpen(layout.seams,pick,rand)); if (!memo.get(k)) continue;
    const t=[...s.filter(g=>!pick.includes(g)),pick.flat()],id=name(t); seen.get(name(s)).to.push(id); if (!seen.has(id)) { seen.set(id,{s:t,to:[]}); todo.push(t); }
  }
  const good=new Map(),fine=id=>{ if (seen.get(id).s.length===1) return true; if (!good.has(id)) good.set(id,seen.get(id).to.some(fine)); return good.get(id); };
  return {builds:seen.size,dead:[...seen.keys()].filter(id=>!fine(id)).length,pairs:[...memo].filter(([k,v])=>v && k.split(" ").length===2 && k.length===3).length,solvable:fine(name(start))};
}
const made={}; const puzzle=(level,seed)=>made[level+"/"+seed]||=load(__dirname,{seed,level}).result;

test("the second solver counts the same partial builds and dead ends",()=>{
  for (const [level,seed] of [[0,42],[1,42],[2,42]]) { const r=puzzle(level,seed),q=second(r.layout,r.layout.seeds.length); assert(q.solvable); assert.deepStrictEqual([q.builds,q.dead,q.pairs],[r.quality.builds,r.quality.dead,r.quality.pairs]); }
});
test("three pieces: every pair joins and none of them leads home",()=>{ const q=second(puzzle(0,42).layout,2); assert.strictEqual(q.pairs,3); assert.strictEqual(q.solvable,false); });
test("the listed solution wins",()=>{
  for (const [level,seed] of [[0,42],[1,42],[2,42]]) { const {rig}=puzzle(level,seed); let s=rig.start; for (const id of rig.solution) { const m=rig.moves(s).find(m=>m.id===id); assert(m,id); s=m.to; } assert(rig.won(s)); assert(!rig.won(rig.start)); }
});
test("two parallel cracks: the piece they share goes in last",()=>{
  const l=structuredClone(puzzle(0,42).layout),[x,y]=l.seams,share=[x.a,x.b].find(p=>p===y.a||p===y.b); y.dir=(x.a===share)===(y.a===share)?[...x.dir]:x.dir.map(v=>-v);
  assert.strictEqual(second(l,2).solvable,true); const route=Nolast.solve(l); assert.strictEqual(route.length,2); assert(route[1].some(g=>g.length===1 && g[0]===share));
});
test("must fail: a heart with one crack turned too far can never be closed",()=>{
  const l=structuredClone(puzzle(0,42).layout),[x,y,z]=l.seams,share=[x.a,x.b].find(p=>p===y.a||p===y.b),sign=(x.a===share)===(y.a===share)?1:-1,t=.5;
  // The third crack now points between the other two, so no three pushes balance.
  const out=s=>s.a===share?s.dir:s.dir.map(v=>-v),d=[0,1].map(i=>out(x)[i]*t+out(y)[i]*(1-t)),n=Math.hypot(...d); void sign; z.dir=d.map(v=>v/n); if (z.a!==x.a && z.a!==x.b) throw Error("unexpected seam order");
  assert.strictEqual(second(l,3).solvable,false); assert.strictEqual(Nolast.solve(l),null);
});
test("the same seed gives the same heart",()=>{ const a=puzzle(1,42).layout,b=load(__dirname,{seed:42,level:1}).result.layout; assert.strictEqual(JSON.stringify(a),JSON.stringify(b)); });
test("loose parts open nothing new",()=>{ for (const [level,seed] of [[0,42],[1,42],[2,42]]) assert.strictEqual(Nolast.sneaks(puzzle(level,seed).layout,.55).out.length,0); });
console.log(count+" tests passed");
