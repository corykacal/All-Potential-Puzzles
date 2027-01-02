// A second solver for Give Way, written from the README's rules with plain sets
// and coordinates. It shares no code with giveway.js.   node lab/engine/giveway/test.js
"use strict";
const path=require("node:path"),root=path.resolve(__dirname,"../../..");
for (const f of ["geometry","core","solid","rig"]) require(path.join(root,"docs",f+".js"));
require("./giveway-mesh.js"); require("./giveway.js");
const W=globalThis.GiveWay; let bad=0;
const ok=(x,text)=>{ console.log((x?"ok   ":"FAIL ")+text); if (!x) bad++; };
const way={right:[1,0],left:[-1,0],down:[0,1],up:[0,-1]};
function second(b,walls=b.walls,knobs=2) {
  const edge=(a,c)=>[a,c].map(String).sort().join("|"),link=l=>new Set(l.map(([x,y,d])=>edge([x,y],d?[x,y+1]:[x+1,y])));
  const streets=link(b.streets),fence=link(walls),inside=([x,y],n)=>x>=0&&y>=0&&x<n&&y<n,add=(a,c,k=1)=>[a[0]+k*c[0],a[1]+k*c[1]];
  const street=(a,c)=>streets.has(edge(a,c)),free=(a,c)=>inside(c,b.N+1)&&!fence.has(edge(a,c));
  // A state is the station of every knob and the corner the block stands in.
  function next([ks,u]) {
    const out=[];
    for (const [name,d] of Object.entries(way)) {
      ks.forEach((k,i)=>{ const t=add(k,d); if (street(k,t) && free(add(k,u),add(t,u)) && !ks.some((o,j)=>j!==i&&""+o===""+t)) out.push([["round","square"][i]+" "+name,[ks.map((o,j)=>j===i?t:o),u]]); });
      const U=add(u,d); if (!inside(U,2)) continue;
      for (let held=0;held<1<<ks.length;held++) {
        const to=ks.map((k,i)=>held>>i&1?add(k,d,-1):k);
        if (!ks.every((k,i)=>held>>i&1?street(k,to[i]):free(add(k,u),add(add(k,u),d)))) continue;
        if (ks.length>1 && ""+to[0]===""+to[1]) continue;
        out.push(["block "+name+["",", hold round",", hold square",", hold both"][held],[to,U]]);
      }
    }
    return out;
  }
  const start=u=>[knobs===2?[b.square,b.round]:[b.square],u],home=([ks])=>""+ks[0]===""+b.round&&(knobs===1||""+ks[1]===""+b.square);
  function search(from) {
    const seen=new Map([[JSON.stringify(from),0]]),q=[from];
    for (const s of q) { const d=seen.get(JSON.stringify(s)); if (home(s)) return d; for (const [,t] of next(s)) { const k=JSON.stringify(t); if (!seen.has(k)) { seen.set(k,d+1); q.push(t); } } }
    return -1;
  }
  return {next,start,home,search};
}
const list=W.tables.flatMap((l,i)=>l.map(t=>[i,W.read(t)]));
let agree=0,replay=0; const show=[];
for (const [level,b] of list) {
  const s=W.measure(b),t=second(b),[, ,u,v]=s.m.open(s.start),n=t.search(t.start([u,v]));
  if (n===s.steps) agree++;
  let p=t.start([u,v]),fine=true;
  for (const x of s.path) { const m=t.next(p).find(m=>m[0]===W.idOf(x.kind,x.d,x.ride)); if (!m) { fine=false; break; } p=m[1]; }
  if (fine && t.home(p)) replay++;
  show.push([level,n,second(b,b.walls,1).search(second(b,b.walls,1).start([u,v])),second(b,[]).search(t.start([u,v]))]);
}
ok(agree===list.length,"both solvers give the same length on "+agree+" of "+list.length+" boards");
ok(replay===list.length,"the second rule book accepts "+replay+" of "+list.length+" solutions and sees a win");
for (let l=0;l<4;l++) console.log("     level "+l+": "+show.filter(s=>s[0]===l).map(s=>s[1]+" pushes (one knob alone "+s[2]+", no walls "+s[3]+")").join(", "));
ok(show.filter(s=>s[0]>0).every(s=>s[1]>Math.max(s[2],s[3])),"above level 0 both together are deeper than either half alone");
const b=W.read(W.tables[1][0]),none=b.streets.filter(([x,y,d])=>!(x===b.round[0]&&y===b.round[1]||x===b.round[0]-(d?0:1)&&y===b.round[1]-(d?1:0)));
ok(second({...b,streets:none}).search(second(b).start([0,0]))<0 && !W.measure({...b,streets:none}),"with the channel to one seat closed, both solvers say it cannot be done");
let round=true; for (const [,b] of list) for (let k=0;k<8;k++) { const t=W.turned(b,k); if (W.write(W.read(W.write(t)))!==W.write(t) || W.measure(t).steps!==W.measure(b).steps) round=false; }
ok(round,"turned and mirrored boards keep their length");
process.exitCode=bad?1:0;
