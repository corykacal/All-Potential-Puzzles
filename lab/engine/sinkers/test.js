// Proves the rule of Sinkers a second way, and the plastic behind it.
//
//   node lab/engine/sinkers/test.js
//
// The second solver knows nothing about stacks or parking. It puts coins on
// the cells of a comb and pushes one coin one cell at a time. Pushing the same
// coin on is free, touching another coin costs one move.
"use strict";
const assert=require("node:assert/strict"),path=require("node:path");
const {load}=require("../load.js"),{straight,resting}=require("../sweep.js");
const here=__dirname,make=(seed,level,set)=>load(here,{seed,level,set}).result,S=()=>globalThis.Sinkers;
const range=n=>Array.from({length:n},(_,i)=>i);

// ---- second solver, from the README's rules ----
function comb(slots) {
  const cells=[],at=new Map();
  slots.forEach((w,c)=>{ for (let l=0;l<=w.length;l++) { at.set(c+","+l,cells.length); cells.push({c,l,wide:l?w[l-1]:99}); } });
  const near=cells.map(({c,l})=>[[c,l-1],[c,l+1],...(l?[]:[[c-1,0],[c+1,0]])].map(k=>at.get(k.join())).filter(x=>x!==undefined));
  return {cells,at,near};
}
// Fewest moves from the full funnel to every settled position, or null.
// A position is one number: the cell of each coin as a digit in base B.
function second(slots,funnel) {
  const {cells,at,near}=comb(slots),n=slots[funnel].length,B=cells.length,unit=range(n+1).map(i=>B**i);
  const best=new Uint8Array(unit[n]*(n+1)).fill(255),found=new Map(),p=new Array(n);
  const first=range(n).reduce((a,i)=>a+unit[i]*at.get(funnel+","+(n-i)),0);
  // Written the way the engine writes it: which coins, in which order.
  const text=()=>{
    const road=slots.map((_,c)=>p.indexOf(at.get(c+",0"))+1);
    return road.join("")+"|"+slots.map((w,c)=>range(w.length).map(l=>p.indexOf(at.get(c+","+(l+1)))+1).filter(x=>x).join("")).join("|");
  };
  let now=[first*(n+1)]; best[now[0]]=0;
  for (let d=0;now.length;d++) {
    const later=[];
    for (let i=0;i<now.length;i++) {
      const k=now[i]; if (best[k]<d) continue;
      const last=k%(n+1),where=(k-last)/(n+1);
      for (let s=0;s<n;s++) p[s]=Math.floor(where/unit[s])%B;
      const t=text(); if (!found.has(t)) found.set(t,d);
      for (let s=0;s<n;s++) for (const q of near[p[s]]) {
        if (cells[q].wide<s+1 || p.includes(q)) continue;
        const cost=d+(last===s+1?0:1),to=(where+(q-p[s])*unit[s])*(n+1)+s+1;
        if (best[to]<=cost) continue;
        best[to]=cost; (cost===d?now:later).push(to);
      }
    }
    now=later;
  }
  return found;
}
// One build per level is enough. Everything below uses these four.
const built=range(4).map(level=>make(42,level));
const notes=[],did=(text,ok=true)=>{ assert.ok(ok,text); notes.push("ok  "+text); };

// 1. Both solvers agree on every position of several puzzles.
{
  let puzzles=0,places=0;
  const other0=S().search(3,3,5,7,7,14).layout;
  for (const layout of [other0,...built.slice(0,3).map(r=>r.layout)]) {
    const {near}=S().survey(layout),other=second(layout.slots,layout.funnel);
    assert.equal(other.size,near.size,"same positions");
    for (const [k,v] of near) assert.equal(other.get(k),v.d,"fewest moves at "+k);
    puzzles++; places+=near.size;
  }
  did("two solvers agree on all "+places+" positions of "+puzzles+" puzzles");
}
// 2. The printed solution wins, and leaving one move out does not.
{
  for (const level of range(4)) {
    const {rig}=built[level]; let s=rig.start;
    for (const id of rig.solution) { const m=rig.moves(s).find(m=>m.id===id); assert.ok(m,"step "+id); s=m.to; }
    assert.ok(rig.won(s)); assert.ok(!rig.won(rig.start));
    let t=rig.start,stuck=false;
    for (const id of rig.solution.slice(1)) { const m=rig.moves(t).find(m=>m.id===id); if (!m) { stuck=true; break; } t=m.to; }
    assert.ok(stuck || !rig.won(t),"the solution needs its first move");
  }
  did("solutions win at every level, and fail without their first move");
}
// 3. Must fail: a funnel filled upside down, smallest coin on top, can never be reached.
{
  const all=[...second([[3,2,1],[3,3],[3]],0).keys()];
  did("none of "+all.length+" positions has the funnel filled in the wrong order",all.length===171 && !all.some(k=>k.split("|")[1]==="123"));
  did("coin 3 never gets below a step of width 2",!S().fits([1,3],[3,2]) && S().fits([1,2],[3,2]));
}
// 4. The plastic: every coin down every slot, pressed against either side.
{
  const r=built[1],M=globalThis.SinkersMesh,c=r.recipe.params.clearance,q=M.shapes(r.layout);
  const world=r.parts.map(PuzzleCheck.world),body=world.find(p=>p.name==="Body"),back=world.find(p=>p.name==="Back");
  const move=(p,dx,dy,dz=0)=>({...p,v:p.v.map(([x,y,h])=>[x+dx,y+dy,h+dz])});
  let free=0,held=0;
  for (const s of range(q.n).map(i=>i+1)) {
    const own=r.parts.find(p=>p.name==="Coin "+s),base=move(PuzzleCheck.world(own),-own.center[0],-own.center[1]);
    r.layout.slots.forEach((w,k)=>{
      let deep=0; while (deep<w.length && w[deep]>=s) deep++;
      for (const side of [-.95*c,0,.95*c]) {
        const a=move(base,q.x(k)+side,0);
        if (deep) { const g=straight(a,body,[0,q.y(deep),0],{grid:.15}); assert.ok(!g.width,"coin "+s+" catches in slot "+(k+1)+" at "+g.at); free++; }
        const stop=straight(move(a,0,q.y(deep)),body,[0,-M.pitch,0],{grid:.15}); assert.ok(stop.width>=1.2,"coin "+s+" stops at step "+deep+" of slot "+(k+1)); held++;
      }
    });
    // A dimple sits over the pip at a stop, and nowhere half-way.
    const at=move(base,q.x(0),0);
    assert.ok(!resting(at,back,{}),"coin "+s+" rests free of its pip"); assert.ok(resting(move(at,8,0),back,{})>.5,"the pip is felt half-way");
  }
  did("every coin runs down every slot in the middle and along both sides, "+free+" runs, and stops "+held+" times by 1.2 mm or more");
  // Without its pips the back plate slides home free of the body.
  const mesh=M.back(r.layout,{pips:false}),plate={v:mesh.v.map(([x,y,h])=>[x,y,h]),f:mesh.f};
  const home=straight(plate,body,[0,-220,0],{grid:.15});
  did("the back plate slides in with a real gap, and only its pips rub",!home.width);
  did("the back plate cannot be pulled straight off",straight(plate,body,[0,0,-30],{grid:.15}).width>=.6);
}
console.log(notes.join("\n"));
