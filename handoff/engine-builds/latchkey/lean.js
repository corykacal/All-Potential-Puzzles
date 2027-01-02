// Can a loose, leaning key cheat on a whole plate?
//
//   node lab/engine/latchkey/lean.js [seed] [level] [gap] [yaw step] [lean step] [most lean]
//
// The key starts at the start and goes everywhere it can: along, across, in and out, turning, rolling and
// pitching, one small step at a time. It is the real mesh of the key, as surface points about 1.5 mm apart.
// Two questions. Does it ever stand at a stop that the rule cannot reach? Does it reach the keyhole in fewer
// single steps (one square, one quarter, one push or pull) than the rule needs? Either one is a cheat.
// Points and not faces touch the plate, so the key is a little more free than a real one. Needs g++.
"use strict";
const fs=require("node:fs"),os=require("node:os"),path=require("node:path"),{execFileSync,spawn}=require("node:child_process"),{load}=require("../load.js");
function points(mesh,w,top) { // surface points as (along, across, up)
  const seen=new Map(),put=p=>{ if (p[1]>top) return; const k=p.map(x=>Math.round(x/1.5)).join(); if (!seen.has(k)) seen.set(k,[p[0],p[2]-w,p[1]]); },mixed=(...list)=>list[0][0].map((_,i)=>list.reduce((s,[p,t])=>s+p[i]*t,0));
  const len=(a,b)=>Math.hypot(...a.map((x,i)=>x-b[i]));
  mesh.v.forEach(put);
  for (const t of mesh.f) for (let i=0;i<3;i++) { const a=mesh.v[t[i]],b=mesh.v[t[(i+1)%3]],n=Math.ceil(len(a,b)/1.1); for (let k=1;k<n;k++) put(mixed([a,1-k/n],[b,k/n])); }
  for (const t of mesh.f) { const [a,b,c]=t.map(i=>mesh.v[i]),n=Math.ceil(Math.max(len(a,b),len(b,c),len(c,a))/1.2); for (let i=1;i<n;i++) for (let j=1;i+j<n;j++) put(mixed([a,1-(i+j)/n],[b,i/n],[c,j/n])); }
  return [...seen.values()];
}
// Takes one plate or a list. `each` is called with every answer as it comes.
function lean(boards,gap,{yaw=3.75,tip=3,most=36,budget=240,each=()=>{}}={}) {
  const list=[].concat(boards),M=globalThis.LatchkeyMesh,s=M.sizes(gap),top=s.gap/2+M.Z.arm,lid=M.head(gap),p=points({v:[...M.key(gap).v,...lid.v.map(([x,y,z])=>[x,top+M.HEAD.high-z,s.wide+y])],f:[...M.key(gap).f,...lid.f.map(t=>t.map(i=>i+M.key(gap).v.length))]},s.wide,top+2.2),dir=fs.mkdtempSync(path.join(os.tmpdir(),"latchkey-")),exe=path.join(dir,"lean");
  execFileSync("g++",["-O3","-march=native","-o",exe,path.join(__dirname,"lean.cpp")]);
  const input=[M.U,M.Z.plate,M.Z.wall,M.SLOT,M.HOLE,M.ROUND,M.tip,M.RIM.head,M.RIM.room,M.RIM.half,M.RIM.end,...M.RIM.neck,...M.RIM.foot,yaw,tip,most,budget,p.length,...p.flat().map(x=>x.toFixed(3)),list.length,...list.flatMap(b=>[b.N,b.N*M.U/2+M.edge,b.e,b.ed,b.k,ways(b).length,...ways(b),...b.slot,...b.F[0],...b.F[1]])].join(" ");
  return new Promise((done,fail)=>{
    const child=spawn(exe),answers=[]; let text="";
    child.stdout.on("data",d=>{ text+=d; for (let i;(i=text.indexOf("\n"))>=0;text=text.slice(i+1)) { const r=judge(list[answers.length],JSON.parse(text.slice(0,i))); answers.push(r); each(r,list[answers.length-1]); } });
    child.on("error",fail); child.on("close",code=>{ fs.rmSync(dir,{recursive:true}); code||answers.length<list.length?fail(Error("lean stopped with "+code)):done(answers); }); child.stdin.end(input);
  });
}
// The ways to stand in the keyhole that the rule can reach.
const ways=b=>{ const L=globalThis.Latchkey,seen=new Set([b.start]); for (const u of seen) L.each(b,u,t=>seen.add(t)); return L.exits(b).filter(u=>seen.has(u)); };
// Squares that touch the keyhole. Only there may the middle of the key rise, on its way out.
const beside=(b,p)=>[b.e,b.k].some(q=>Math.max(Math.abs(p%b.N-q%b.N),Math.abs(Math.floor(p/b.N)-Math.floor(q/b.N)))<=1);
// Holds one answer against the rule.
function judge(b,r) {
  const L=globalThis.Latchkey; if (r.error) return {...r,ok:false};
  const D=new Map(ways(b).map(u=>[u,0])); for (const u of D.keys()) L.each(b,u,(t,k,n)=>{ if (n===1&&!D.has(t)) D.set(t,D.get(u)+1); });
  const rule=D.get(b.start),steps=r.stops[b.start],reached=Object.keys(r.stops).map(Number);
  const q={...r,steps,rule,ruleStops:D.size,reached:reached.length,missed:[...D.keys()].filter(u=>!(u in r.stops)).length,forbidden:reached.filter(u=>!D.has(u)),sooner:reached.filter(u=>D.has(u)&&r.stops[u]<D.get(u)).length,highest:Math.max(...Object.entries(r.range).filter(([p])=>!beside(b,+p)).map(([,h])=>Math.max(h[0],h[1])))};
  // To pass: a full search, no forbidden stop, no stop reached sooner than the rule says, every stop reached, and the middle of the key never leaves the plate.
  q.ok=q.finished&&!q.forbidden.length&&!q.sooner&&!q.missed&&q.steps===rule&&q.highest<8.5; return q;
}
module.exports={lean,points,judge};
if (require.main===module) {
  const [seed=42,level=2,gap=.6,yaw=3.75,tip=3,most=36]=process.argv.slice(2).map(Number),{result}=load(__dirname,{seed,level});
  lean(result.board,gap,{yaw,tip,most}).then(([r])=>{ delete r.stops; delete r.range;
    console.log("seed "+seed+", level "+level+", gap "+gap+": "+(r.ok?"PASS":"FAIL")+(r.finished?"":", NOT FINISHED")+", "+(r.forbidden.length?r.forbidden.length+" stops the rule forbids":"no stop the rule forbids")+", "+r.steps+" steps to the keyhole where the rule needs "+r.rule+"\n"+JSON.stringify(r)); });
}
