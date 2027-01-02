// A second solver for Give Way, written from the README's rules with plain sets
// and coordinates. It shares no code with giveway.js.   node lab/engine/giveway/test.js
"use strict";
const path=require("node:path"),root=path.resolve(__dirname,"../../..");
for (const f of ["geometry","core","solid","rig"]) require(path.join(root,"docs",f+".js"));
require("./giveway-mesh.js"); require("./giveway.js");
const W=globalThis.GiveWay; let bad=0;
const ok=(x,text)=>{ console.log((x?"ok   ":"FAIL ")+text); if (!x) bad++; };
const way={right:[1,0],left:[-1,0],down:[0,1],up:[0,-1]};
const edge=(a,c)=>[a,c].map(String).sort().join("|"),link=l=>new Set(l.map(([x,y,d])=>edge([x,y],d?[x,y+1]:[x+1,y])));
const inside=([x,y],n)=>x>=0&&y>=0&&x<n&&y<n,add=(a,c,k=1)=>[a[0]+k*c[0],a[1]+k*c[1]];
function second(b,walls=b.walls,knobs=2) {
  const streets=link(b.streets),fence=link(walls),street=(a,c)=>streets.has(edge(a,c)),free=(a,c)=>inside(c,b.N+1)&&!fence.has(edge(a,c));
  // A state is the station of every knob and the corner the slab stands in.
  function next([ks,u]) {
    const out=[];
    for (const [name,d] of Object.entries(way)) {
      ks.forEach((k,i)=>{ const t=add(k,d); if (street(k,t) && free(add(k,u),add(t,u)) && !ks.some((o,j)=>j!==i&&""+o===""+t)) out.push([["round","cross"][i]+" "+name,[ks.map((o,j)=>j===i?t:o),u]]); });
      const U=add(u,d); if (!inside(U,2)) continue;
      for (let held=0;held<1<<ks.length;held++) {
        const to=ks.map((k,i)=>held>>i&1?add(k,d,-1):k);
        if (!ks.every((k,i)=>held>>i&1?street(k,to[i]):free(add(k,u),add(add(k,u),d)))) continue;
        if (ks.length>1 && ""+to[0]===""+to[1]) continue;
        out.push(["slab "+name+["",", hold round",", hold cross",", hold both"][held],[to,U]]);
      }
    }
    return out;
  }
  const start=u=>[knobs===2?[b.cross,b.round]:[b.cross],u],home=([ks])=>""+ks[0]===""+b.round&&(knobs===1||""+ks[1]===""+b.cross);
  function search(from) {
    const seen=new Map([[JSON.stringify(from),0]]),q=[from];
    for (const s of q) { const d=seen.get(JSON.stringify(s)); if (home(s)) return d; for (const [,t] of next(s)) { const k=JSON.stringify(t); if (!seen.has(k)) { seen.set(k,d+1); q.push(t); } } }
    return -1;
  }
  return {next,start,home,search};
}
const list=W.tables.flatMap((l,i)=>l.map(t=>[i,W.read(t)]));
let agree=0,replay=0,idle=0,hidden=0; const show=[];
for (const [level,b] of list) {
  const s=W.measure(b),t=second(b),[, ,u,v]=s.m.open(s.start),from=t.start([u,v]),n=t.search(from);
  if (n===s.steps) agree++;
  let p=from,fine=true;
  for (const x of s.path) { const m=t.next(p).find(m=>m[0]===W.idOf(x.kind,x.d,x.ride)); if (!m) { fine=false; break; } p=m[1]; }
  if (fine && t.home(p)) replay++;
  show.push([level,n,second(b,b.walls,1).search(second(b,b.walls,1).start([u,v])),second(b,[]).search(from)]);
  // A bar must never stand under the closed side of a home: nobody could see it there.
  const fence=link(b.walls),streets=link(b.streets);
  for (const h of [b.round,b.cross]) for (const d of Object.values(way)) if (!streets.has(edge(h,add(h,d)))) for (let o=0;o<4;o++) { const q=add(h,[o&1,o>>1]); if (fence.has(edge(q,add(q,d)))) hidden++; }
}
ok(agree===list.length,"both solvers give the same length on "+agree+" of "+list.length+" boards");
ok(replay===list.length,"the second rule book accepts "+replay+" of "+list.length+" solutions and sees a win");
for (let l=0;l<4;l++) console.log("     level "+l+", pushes (one knob alone, no bars): "+show.filter(s=>s[0]===l).map(s=>s[1]+" ("+s[2]+", "+s[3]+")").join(", "));
ok(show.every(s=>s[1]>s[2] && s[1]>s[3]),"both together are deeper than either half alone");
ok(!hidden,"no bar stands under the closed side of a home");
// Every bar that could stop a knob can be seen: it crosses a channel or lies under a window.
{ const M=GiveWayMesh; let blind=0; for (const [,b] of list) { const z=M.sizes(b.N,18,.35),sees=M.openings(z,b); for (const [a,c,d] of b.walls) for (let o=0;o<4;o++) {
    const p=M.cell(z,a,c),q=M.cell(z,d?a:a+1,d?c+1:c),x=(p[0]+q[0])/2-((o&1)-.5)*z.P,y=(p[1]+q[1])/2+((o>>1)-.5)*z.P,i=(x+z.half)/z.P,j=(z.half-y)/z.P,near=i>-.6&&j>-.6&&i<b.N-.4&&j<b.N-.4;
    if (near && ![[0,0],[2,0],[-2,0],[0,2],[0,-2]].some(e=>PuzzleSolid.within(sees,x+e[0],y+e[1]))) blind++; } }
  ok(!blind,"every bar next to a station shows in a channel or in a window"); }
// Free motion: the slab and both knobs glide on a 2 mm grid, any way the plastic
// allows and a little more: feet 0.5 mm slimmer on every side than printed, knobs
// that may overlap by 0.4 mm. Count gates passed: the middle of a channel step, or
// the border between two floor places. Every push of the rule passes exactly two.
// Fewer gates would be a shortcut.
function freeMotion(b,G=9,P=18) {
  const z=GiveWayMesh.sizes(b.N,P,.35),N=b.N,Q=N+1,n=(N-1)*G+1,F=N*G+1,h=P/G,foot=(P-3)/2-.85,near=i=>Math.floor((2*i+G)/(2*G)),at=new Map(),spots=[];
  for (let j=0;j<n;j++) for (let i=0;i<n;i++) { const s=(x,y,d)=>b.streets.some(e=>e[0]===x&&e[1]===y&&e[2]===d),x=Math.floor(i/G),y=Math.floor(j/G); if (i%G && j%G || i%G && !s(x,y,0) || j%G && !s(x,y,1)) continue; at.set(j*n+i,spots.length); spots.push([i,j]); }
  const K=spots.length,L=(G+1)**2,step=[[1,0],[-1,0],[0,1],[0,-1]],nb=spots.map(([i,j])=>step.map(([x,y])=>i+x<0||i+x>=n?-1:at.get((j+y)*n+i+x)??-1));
  const clear=new Uint8Array(F*F).fill(1);
  for (let j=0;j<F;j++) for (let i=0;i<F;i++) for (const [x,y,d] of b.walls) { const a=Math.abs(i*h-(x+(d?0:.5))*P),c=Math.abs(j*h-(y+(d?.5:0))*P); if (a<foot+(d?(P-3)/2:1.5) && c<foot+(d?1.5:(P-3)/2)) clear[j*F+i]=0; }
  const apart=new Uint8Array(K*K),arm=z.round+z.crossW/2-.4; // ring against the arms of the cross, foot against foot
  for (let a=0;a<K;a++) for (let c=0;c<K;c++) { const x=Math.abs(spots[a][0]-spots[c][0])*h,y=Math.abs(spots[a][1]-spots[c][1])*h; if (Math.max(x,y)>=2*foot && Math.hypot(x-z.crossA,y-z.crossA)>=arm && Math.hypot(x,y)>=arm) apart[a*K+c]=1; }
  const floor=(k,u,v)=>[near(spots[k][0]+u),near(spots[k][1]+v)],gap=(p,q)=>Math.abs(p[0]-q[0])+Math.abs(p[1]-q[1]),place=(a,c,u,v)=>((v*(G+1)+u)*K+c)*K+a;
  const home=h=>at.get(h[1]*G*n+h[0]*G),A=home(b.round),B=home(b.cross),dist=new Int16Array(K*K*L).fill(-1),done=new Uint8Array(K*K*L),line=[[]],out=[];
  for (const v of [0,G]) for (const u of [0,G]) { dist[place(A,B,u,v)]=0; line[0].push(place(A,B,u,v)); }
  for (let g=0;g<line.length;g++) for (const s of line[g]||[]) {
    if (done[s]) continue; done[s]=1;
    const a=s%K,c=Math.floor(s/K)%K,o=Math.floor(s/K/K),u=o%(G+1),v=(o-u)/(G+1);
    const go=(a2,c2,U,V)=>{
      if (a2<0 || c2<0 || U<0 || V<0 || U>G || V>G || !apart[a2*K+c2] || !clear[(spots[a2][1]+V)*F+spots[a2][0]+U] || !clear[(spots[c2][1]+V)*F+spots[c2][0]+U]) return;
      const t=place(a2,c2,U,V); if (done[t]) return;
      const d=g+gap(floor(a,0,0),floor(a2,0,0))+gap(floor(c,0,0),floor(c2,0,0))+gap(floor(a,u,v),floor(a2,U,V))+gap(floor(c,u,v),floor(c2,U,V));
      if (dist[t]<0 || d<dist[t]) { dist[t]=d; (line[d]||=[]).push(t); }
    };
    step.forEach(([x,y],k)=>{ const r=k^1; go(nb[a][k],c,u,v); go(a,nb[c][k],u,v); go(a,c,u+x,v+y); go(nb[a][r],c,u+x,v+y); go(a,nb[c][r],u+x,v+y); go(nb[a][r],nb[c][r],u+x,v+y); });
  }
  for (const v of [0,G]) for (const u of [0,G]) out.push(dist[place(B,A,u,v)]);
  return out;
}
{ const save=W.tables[0].map(t=>{ const b=W.read(t),m=W.model(b),{dist}=W.distances(m),g=freeMotion(b); return Math.max(...m.starts.map((p,i)=>dist[p]-g[i]/2)); });
  ok(Math.max(...save)<=1,"free gliding saves at most "+Math.max(...save)+" push on the "+save.length+" level 0 boards, and nothing on "+save.filter(x=>!x).length); }
const b=W.read(W.tables[1][0]),none=b.streets.filter(([x,y,d])=>!(x===b.round[0]&&y===b.round[1]||x===b.round[0]-(d?0:1)&&y===b.round[1]-(d?1:0)));
ok(second({...b,streets:none}).search(second(b).start([0,0]))<0 && !W.measure({...b,streets:none}),"with the channel to one home closed, both solvers say it cannot be done");
let round=true; for (const [,b] of list) for (let k=0;k<8;k++) { const t=W.turned(b,k); if (W.write(W.read(W.write(t)))!==W.write(t) || W.measure(t).steps!==W.measure(b).steps) round=false; }
ok(round,"turned and mirrored boards keep their length");
process.exitCode=bad?1:0;
