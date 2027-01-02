// Can a loose, leaning key cheat on a whole plate?
//
//   node lab/engine/latchkey/lean.js [seed] [level] [gap] [yaw step] [lean step] [most lean]
//
// The key starts at the start and goes everywhere it can: along, across, in and out, turning, rolling and
// pitching, one small step at a time. It is the real mesh of the key, as surface points about 1 mm apart.
// Two questions. Does it ever stand at a stop that the rule cannot reach? Does it reach the keyhole in fewer
// single steps (one square, one quarter, one push or pull) than the rule needs? Either one is a cheat.
// Points and not faces touch the plate, so the key is a little more free than a real one. Needs g++.
"use strict";
const fs=require("node:fs"),os=require("node:os"),path=require("node:path"),{execFileSync}=require("node:child_process"),{load}=require("../load.js");
function points(mesh,w,top) { // surface points as (along, across, up)
  const seen=new Map(),put=p=>{ if (p[1]>top) return; const k=p.map(x=>Math.round(x/1.1)).join(); if (!seen.has(k)) seen.set(k,[p[0],p[2]-w,p[1]]); },mixed=(...list)=>list[0][0].map((_,i)=>list.reduce((s,[p,t])=>s+p[i]*t,0));
  const len=(a,b)=>Math.hypot(...a.map((x,i)=>x-b[i]));
  mesh.v.forEach(put);
  for (const t of mesh.f) for (let i=0;i<3;i++) { const a=mesh.v[t[i]],b=mesh.v[t[(i+1)%3]],n=Math.ceil(len(a,b)/.8); for (let k=1;k<n;k++) put(mixed([a,1-k/n],[b,k/n])); }
  for (const t of mesh.f) { const [a,b,c]=t.map(i=>mesh.v[i]),n=Math.ceil(Math.max(len(a,b),len(b,c),len(c,a))/.9); for (let i=1;i<n;i++) for (let j=1;i+j<n;j++) put(mixed([a,1-(i+j)/n],[b,i/n],[c,j/n])); }
  return [...seen.values()];
}
function lean(b,gap,{yaw=5,tip=4,most=48,budget=55}={}) {
  const M=globalThis.LatchkeyMesh,L=globalThis.Latchkey,s=M.sizes(gap),p=points(M.key(gap),s.wide,s.gap/2+M.Z.arm+8),dir=fs.mkdtempSync(path.join(os.tmpdir(),"latchkey-")),exe=path.join(dir,"lean");
  execFileSync("g++",["-O2","-o",exe,path.join(__dirname,"lean.cpp")]);
  const input=[b.N,M.U,M.Z.plate,M.Z.wall,M.SLOT,M.HOLE,M.ROUND,M.tip,b.N*M.U/2+M.edge,b.e,b.ed,b.k,b.start,yaw,tip,most,...b.slot,...b.F[0],...b.F[1],p.length,...p.flat().map(x=>x.toFixed(3)),budget].join(" ");
  const r=JSON.parse(execFileSync(exe,{input,maxBuffer:1e8})); fs.rmSync(dir,{recursive:true});
  const D=new Map([[b.start,0]]); for (const u of D.keys()) L.each(b,u,(t,k,n)=>{ if (n===1&&!D.has(t)) D.set(t,D.get(u)+1); });
  const rule=Math.min(...L.exits(b).filter(u=>D.has(u)).map(u=>D.get(u))),reached=Object.keys(r.stops).map(Number);
  return {...r,rule,ruleStops:D.size,reached:reached.length,missed:[...D.keys()].filter(u=>!(u in r.stops)).length,forbidden:reached.filter(u=>!D.has(u)),sooner:reached.filter(u=>D.has(u)&&r.stops[u]<D.get(u)).length,highest:Math.max(...Object.entries(r.range).filter(([p])=>+p!==b.e&&+p!==b.k).map(([,h])=>Math.max(h[0],h[1])))};
}
module.exports={lean,points};
if (require.main===module) {
  const [seed=42,level=2,gap=.6,yaw=5,tip=4,most=48]=process.argv.slice(2).map(Number),{result}=load(__dirname,{seed,level}),r=lean(result.board,gap,{yaw,tip,most}); delete r.stops;
  console.log("seed "+seed+", level "+level+", gap "+gap+": "+(r.finished?"":"NOT FINISHED, ")+(r.forbidden.length?r.forbidden.length+" stops the rule forbids":"no stop the rule forbids")+", "+r.steps+" steps to the keyhole where the rule needs "+r.rule+"\n"+JSON.stringify(r));
}
