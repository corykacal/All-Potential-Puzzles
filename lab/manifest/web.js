// A web of "who touches whom" becomes circles that touch in exactly that way.
//
//   fromEdges(names,edges)      any planar web, in the plane without crossings
//   randomBall(n,random)        a random web that closes around a ball
//   without(web,v)              the same web with one vertex taken away
//   solid(name)                 tetrahedron, cube, dodecahedron, football
//   ball(web)                   caps on a unit sphere, one per vertex
//   tray(web)                   discs in the plane, one per vertex
//
// A web is {names,around}. around[i] lists the neighbours of i in counter
// clockwise order, seen from outside. The Koebe-Andreev-Thurston theorem says
// the circles exist. The radii come from the iteration of Collins and
// Stephenson, which adjusts one circle at a time until its neighbours close up
// around it. On the ball the packing is moved until its touching points have
// their mean at the centre, which makes it as even as it can be.
"use strict";
const TAU=2*Math.PI,range=n=>Array.from({length:n},(_,i)=>i);
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2],cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const unit=a=>{ const l=Math.hypot(...a); return a.map(x=>x/l); };

// Faces of a web, each walked with the face on the left.
function faces(around) {
  const seen=new Set(),out=[];
  around.forEach((list,i)=>list.forEach(j=>{
    let a=i,b=j; const face=[];
    while (!seen.has(a+","+b)) {
      seen.add(a+","+b); face.push(a);
      const at=around[b],k=at.indexOf(a),c=at[(k-1+at.length)%at.length]; a=b; b=c;
    }
    if (face.length) out.push(face);
  }));
  return out;
}
function checkWeb({names,around}) {
  around.forEach((list,i)=>{
    if (new Set(list).size!==list.length || list.includes(i)) throw Error(names[i]+" touches a neighbour twice or itself");
    for (const j of list) if (!around[j].includes(i)) throw Error(names[i]+" and "+names[j]+" disagree about touching");
  });
  const V=names.length,E=around.reduce((n,a)=>n+a.length,0)/2,F=faces(around).length;
  const seen=new Set([0]),todo=[0]; while (todo.length) for (const j of around[todo.pop()]) if (!seen.has(j)) { seen.add(j); todo.push(j); }
  if (seen.size!==V) throw Error("The web falls into separate pieces. Lay them out one at a time");
  if (V-E+F!==2) throw Error("These neighbour orders do not lie flat");
  return {V,E,F};
}

// Demoucron, Malgrange and Pertuiset: grow a flat drawing one path at a time.
function embed(n,edges) {
  const adj=range(n).map(()=>new Set()); for (const [a,b] of edges) { adj[a].add(b); adj[b].add(a); }
  // Leaves and bridges are easy to add back, so split into blocks first.
  const order=[],low=[],num=Array(n).fill(0),blocks=[],stack=[]; let clock=0;
  (function visit(v,from) {
    num[v]=low[v]=++clock;
    for (const w of adj[v]) if (w!==from) {
      if (!num[w]) {
        stack.push([v,w]); visit(w,v); low[v]=Math.min(low[v],low[w]);
        if (low[w]>=num[v]) { const block=[]; let e; do { e=stack.pop(); block.push(e); } while (e[0]!==v || e[1]!==w); blocks.push(block); }
      } else if (num[w]<num[v]) { stack.push([v,w]); low[v]=Math.min(low[v],num[w]); }
    }
  })(0,-1);
  const around=range(n).map(()=>[]);
  for (const block of blocks) {
    const local=blockRotation(block); if (!local) return null;
    for (const [v,list] of local) around[v].push(...list);
  }
  return around;
}
function blockRotation(block) {
  const adj=new Map(),put=(a,b)=>{ if (!adj.has(a)) adj.set(a,new Set()); adj.get(a).add(b); };
  for (const [a,b] of block) { put(a,b); put(b,a); }
  if (block.length===1) return new Map([[block[0][0],[block[0][1]]],[block[0][1],[block[0][0]]]]);
  // Any cycle starts the drawing.
  const cycle=(()=>{
    const path=[block[0][0]],on=new Map([[path[0],0]]);
    for (;;) {
      const v=path.at(-1),prev=path.at(-2);
      let next=null; for (const w of adj.get(v)) if (w!==prev) { next=w; if (on.has(w)) break; }
      if (on.has(next)) return path.slice(on.get(next));
      on.set(next,path.length); path.push(next);
    }
  })();
  const key=(a,b)=>a<b?a+","+b:b+","+a,drawn=new Set(cycle.map((v,i)=>key(v,cycle[(i+1)%cycle.length]))),placed=new Set(cycle);
  let sides=[cycle.slice(),cycle.slice().reverse()];
  while (drawn.size<block.length) {
    // Bridges: single undrawn edges between placed vertices, or undrawn parts.
    const bridges=[],seen=new Set();
    for (const [a,b] of block) if (!drawn.has(key(a,b)) && placed.has(a) && placed.has(b)) bridges.push({feet:new Set([a,b]),path:[a,b]});
    for (const s of adj.keys()) if (!placed.has(s) && !seen.has(s)) {
      const part=new Set([s]),feet=new Set(),todo=[s];
      while (todo.length) for (const w of adj.get(todo.pop())) { if (placed.has(w)) feet.add(w); else if (!part.has(w)) { part.add(w); todo.push(w); } }
      part.forEach(v=>seen.add(v)); bridges.push({feet,part});
    }
    let pick=null;
    for (const b of bridges) {
      const fits=sides.filter(f=>[...b.feet].every(v=>f.includes(v)));
      if (!fits.length) return null;
      if (!pick || fits.length<pick.fits.length) pick={...b,fits};
    }
    let path=pick.path;
    if (!path) {
      const [a]=pick.feet,from=new Map(),todo=[];
      for (const w of adj.get(a)) if (pick.part.has(w)) { from.set(w,a); todo.push(w); }
      for (let k=0,end=null;end===null;k++) { const v=todo[k]; for (const w of adj.get(v)) {
        if (w!==a && pick.feet.has(w)) { path=[w]; for (let u=v;u!==a;u=from.get(u)) path.push(u); path.push(a); path.reverse(); end=w; break; }
        if (pick.part.has(w) && !from.has(w)) { from.set(w,v); todo.push(w); }
      } }
    }
    const face=pick.fits[0],a=face.indexOf(path[0]),b=face.indexOf(path.at(-1)),arc=(i,j)=>{ const o=[]; for (let k=i;;k=(k+1)%face.length) { o.push(face[k]); if (k===j) return o; } };
    const inner=path.slice(1,-1);
    sides=sides.filter(f=>f!==face); sides.push([...arc(a,b),...inner.slice().reverse()],[...arc(b,a),...inner]);
    path.forEach((v,i)=>{ placed.add(v); if (i) drawn.add(key(path[i-1],v)); });
  }
  // In the face on the left, the edge after v-u counter clockwise is v-w.
  const next=new Map();
  for (const f of sides) f.forEach((v,i)=>{ const u=f[(i-1+f.length)%f.length],w=f[(i+1)%f.length]; if (!next.has(v)) next.set(v,new Map()); next.get(v).set(w,u); });
  return new Map([...next].map(([v,m])=>{ const first=m.keys().next().value,list=[first]; for (let w=m.get(first);w!==first;w=m.get(w)) list.push(w); return [v,list]; }));
}
function fromEdges(names,edges) {
  const id=new Map(names.map((x,i)=>[x,i])),pairs=edges.map(([a,b])=>{ if (!id.has(a) || !id.has(b) || a===b) throw Error("Unknown pair "+a+", "+b); return [id.get(a),id.get(b)]; });
  const around=embed(names.length,pairs);
  if (!around) throw Error("This web cannot lie flat without crossings, so touching discs cannot carry it. Crossed bars can");
  const web={names,around}; checkWeb(web); return web;
}

function fromPoints(points,names=points.map((_,i)=>String(i+1))) {
  // The web of a convex solid with the given corners. Corners are vertices.
  const n=points.length,links=range(n).map(()=>new Set());
  for (let i=0;i<n;i++) for (let j=i+1;j<n;j++) for (let k=j+1;k<n;k++) {
    const m=cross(points[j].map((x,a)=>x-points[i][a]),points[k].map((x,a)=>x-points[i][a])); let up=0,down=0;
    points.forEach((p,a)=>{ if (a===i||a===j||a===k) return; const s=dot(m,p.map((x,b)=>x-points[i][b])); if (s>1e-9) up++; else if (s<-1e-9) down++; else { up++; down++; } });
    if (up && down) continue;
    for (const [a,b] of [[i,j],[j,k],[i,k]]) { links[a].add(b); links[b].add(a); }
  }
  return {names,around:links.map((set,i)=>{ const {e1,e2}=frame(unit(points[i])); return [...set].sort((a,b)=>Math.atan2(dot(points[a],e2),dot(points[a],e1))-Math.atan2(dot(points[b],e2),dot(points[b],e1))); })};
}
function randomBall(n,random,{least=3,most=6}={}) {
  for (let tries=0;tries<400;tries++) {
    let p=range(n).map(()=>unit(range(3).map(()=>{ let s=0; for (let i=0;i<6;i++) s+=random(); return s-3; })));
    for (let k=0;k<12;k++) p=p.map((a,i)=>{ const f=[0,0,0]; p.forEach((b,j)=>{ if (i===j) return; const d=a.map((x,c)=>x-b[c]),l=Math.hypot(...d)+.05; d.forEach((x,c)=>f[c]+=x/l**3); }); return unit(a.map((x,c)=>x+.12*f[c]/n)); });
    const web=fromPoints(p); if (web.around.every(a=>a.length>=least && a.length<=most)) { checkWeb(web); return web; }
  }
  throw Error("No even web of "+n+" pieces found");
}
const P=(1+Math.sqrt(5))/2,signs=[1,-1];
const cornersOf={
  tetrahedron:[[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],
  cube:[[0,0,1],[1,0,0],[0,1,0],[-1,0,0],[0,-1,0],[0,0,-1]],
  dodecahedron:signs.flatMap(a=>signs.flatMap(b=>[[0,a,b*P],[a,b*P,0],[b*P,0,a]]))
};
function solid(name) {
  if (name==="football") {
    // The six square and eight triangular faces of a cuboctahedron.
    const six=cornersOf.cube,eight=signs.flatMap(a=>signs.flatMap(b=>signs.map(c=>[a,b,c]))),all=[...six,...eight].map(unit);
    const web={names:all.map((_,i)=>String(i+1)),around:all.map((p,i)=>{ const {e1,e2}=frame(p); return range(14).filter(j=>(i<6)!==(j<6) && dot(p,all[j])>.5).sort((a,b)=>Math.atan2(dot(all[a],e2),dot(all[a],e1))-Math.atan2(dot(all[b],e2),dot(all[b],e1))); })};
    checkWeb(web); return web;
  }
  if (!cornersOf[name]) throw Error("No solid called "+name);
  const web=fromPoints(cornersOf[name]); checkWeb(web); return web;
}
function without({names,around},v) {
  const id=i=>i>v?i-1:i; return {names:names.filter((_,i)=>i!==v),around:around.filter((_,i)=>i!==v).map(a=>a.filter(j=>j!==v).map(id))};
}

// Every face with more than three corners gets a helper circle in the middle.
// It fills the hole and is thrown away later, so no false contact appears.
function fill(around,keep=null) {
  const out=around.map(a=>a.slice()),n=around.length;
  for (const face of faces(around)) {
    if (face.length<=3 || face===keep || (keep && face.length===keep.length && face.every((v,i)=>v===keep[i]))) continue;
    if (new Set(face).size!==face.length) throw Error("A part of this web hangs on one piece only. Lay it out separately");
    const h=out.length; out.push(face.slice());
    face.forEach((v,i)=>{ const before=face[(i-1+face.length)%face.length],at=out[v].indexOf(before); out[v].splice(at,0,h); });
  }
  return {around:out,real:n};
}
function radii(around,fixed) {
  const r=around.map((_,i)=>fixed.has(i)?fixed.get(i):1),inner=range(around.length).filter(i=>!fixed.has(i));
  const angle=(i)=>{ const a=around[i]; let s=0; for (let k=0;k<a.length;k++) { const x=r[i],y=r[a[k]],z=r[a[(k+1)%a.length]]; s+=2*Math.asin(Math.sqrt(y/(x+y)*z/(x+z))); } return s; };
  for (let round=0;round<20000;round++) {
    let worst=0;
    for (const i of inner) {
      const t=angle(i),k=around[i].length,b=Math.sin(t/2/k),v=b*r[i]/(1-b),d=Math.sin(Math.PI/k);
      worst=Math.max(worst,Math.abs(t-TAU)); r[i]=(1-d)/d*v;
    }
    if (worst<1e-12) break;
  }
  return r;
}
// Put the circles down one after another, starting from a corner of a face.
function place(around,r,outer) {
  const c=Array(around.length).fill(null),edge=new Set(outer),a=outer[0],b=around[a].find(j=>!edge.has(j))??around[a][0];
  c[a]=[0,0]; c[b]=[r[a]+r[b],0]; const todo=[a,b];
  while (todo.length) {
    const i=todo.shift(),list=around[i],n=list.length; let s=list.findIndex(j=>c[j]);
    for (let t=0,k=s;t<n;t++,k=(k+1)%n) {
      const j=list[k],w=list[(k+1)%n]; if (!c[j] || c[w] || (edge.has(i) && edge.has(j) && edge.has(w) && !around[j].includes(w))) continue;
      if (!around[j].includes(w)) continue;
      // j, w are next to each other around i. Skip the step across the outside.
      if (edge.has(i) && outer[(outer.indexOf(i)-1+outer.length)%outer.length]===w && outer[(outer.indexOf(i)+1)%outer.length]===j) continue;
      const x=r[i]+r[j],y=r[i]+r[w],z=r[j]+r[w],q=Math.acos((x*x+y*y-z*z)/(2*x*y)),p=Math.atan2(c[j][1]-c[i][1],c[j][0]-c[i][0])+q;
      c[w]=[c[i][0]+y*Math.cos(p),c[i][1]+y*Math.sin(p)]; todo.push(w);
    }
    if (todo.length===0 && c.some(x=>!x)) { const k=range(c.length).find(k=>c[k] && around[k].some(j=>!c[j]) && !place.done?.has(k)); if (k===undefined) break; (place.done||=new Set()).add(k); todo.push(k); }
  }
  place.done=null;
  return c;
}
function frame(n) { const e1=unit(cross(Math.abs(n[2])<.9?[0,0,1]:[0,1,0],n)); return {e1,e2:cross(n,e1)}; }

function ball(web) {
  checkWeb(web);
  const {around,real}=fill(web.around),all=faces(around),outer=all.reduce((a,f)=>f.length===3 && f.reduce((s,v)=>s+around[v].length,0)>a.reduce((s,v)=>s+around[v].length,0)?f:a);
  const r=radii(around,new Map(outer.map(v=>[v,1]))),c=place(around,r,outer);
  // Stereographic lift. A circle becomes a cap with unit axis n and a depth k:
  // the cap is {x: n.x>=k}. Kept as (n,k)/sqrt(1-k^2), a unit Lorentz vector.
  const mid=c.slice(0).filter((_,i)=>outer.includes(i)).reduce((a,p)=>[a[0]+p[0]/3,a[1]+p[1]/3],[0,0]),scale=1/Math.max(...outer.map(v=>Math.hypot(c[v][0]-mid[0],c[v][1]-mid[1])));
  let cap=c.map(([x,y],i)=>{ x=(x-mid[0])*scale; y=(y-mid[1])*scale; const s=r[i]*scale,q=x*x+y*y-s*s; return [x/s,y/s,(q-1)/2/s,(q+1)/2/s]; });
  const pairs=[]; web.around.forEach((a,i)=>a.forEach(j=>{ if (i<j) pairs.push([i,j]); }));
  const touch=()=>pairs.map(([i,j])=>{ const s=cap[i].map((x,k)=>x+cap[j][k]); return [s[0]/s[3],s[1]/s[3],s[2]/s[3]]; });
  for (let k=0;k<4000;k++) {
    const t=touch(),m=[0,1,2].map(a=>t.reduce((s,p)=>s+p[a],0)/t.length),l=Math.hypot(...m); if (l<1e-13) break;
    const v=m.map(x=>x*.9),b2=dot(v,v),g=1/Math.sqrt(1-b2);
    cap=cap.map(u=>{ const d=v[0]*u[0]+v[1]*u[1]+v[2]*u[2],f=(g-1)/b2*d-g*u[3]; return [u[0]+f*v[0],u[1]+f*v[1],u[2]+f*v[2],g*(u[3]-d)]; });
  }
  // u = (n,cos a)/sin a, so the last entry is cot a.
  const caps=cap.slice(0,real).map(u=>({axis:unit(u.slice(0,3)),size:Math.atan2(1,u[3])}));
  // Our plane was seen from above and the lift looks at it from the pole, so
  // the order around each cap may have flipped. Mirror if it did.
  const flip=(()=>{ const v=web.around.reduce((a,l,i)=>l.length>web.around[a].length?i:a,0),{e1,e2}=frame(caps[v].axis),l=web.around[v].map(j=>Math.atan2(dot(caps[j].axis,e2),dot(caps[j].axis,e1))); let turns=0; l.forEach((x,i)=>{ const d=((l[(i+1)%l.length]-x)%TAU+TAU)%TAU; turns+=d; }); return turns>TAU*1.5; })();
  if (flip) caps.forEach(c=>c.axis[2]*=-1);
  const out={kind:"ball",names:web.names,sites:caps}; finish(out,web); return out;
}
function tray(web,{edge=null}={}) {
  checkWeb(web);
  const all=faces(web.around),outer=(edge?all.find(f=>f.length===edge.length && edge.every(v=>f.includes(v))):all.reduce((a,f)=>f.length>a.length?f:a));
  if (new Set(outer).size!==outer.length) throw Error("The outside of this web passes one piece twice. Lay its parts out separately");
  const {around,real}=fill(web.around,outer),r=radii(around,new Map(outer.map(v=>[v,1]))),c=place(around,r,outer);
  const box=[0,1].map(a=>{ const lo=Math.min(...c.slice(0,real).map((p,i)=>p[a]-r[i])),hi=Math.max(...c.slice(0,real).map((p,i)=>p[a]+r[i])); return (lo+hi)/2; });
  const out={kind:"tray",names:web.names,sites:range(real).map(i=>({at:[c[i][0]-box[0],c[i][1]-box[1]],size:r[i]}))}; finish(out,web); return out;
}
// Measure every contact, and refuse a packing that is not what was asked for.
function finish(out,web) {
  const S=out.sites,far=(i,j)=>out.kind==="ball"?Math.acos(Math.max(-1,Math.min(1,dot(S[i].axis,S[j].axis)))):Math.hypot(S[i].at[0]-S[j].at[0],S[i].at[1]-S[j].at[1]);
  let miss=0,near=Infinity;
  for (let i=0;i<S.length;i++) for (let j=i+1;j<S.length;j++) { const gap=far(i,j)-S[i].size-S[j].size; if (web.around[i].includes(j)) miss=Math.max(miss,Math.abs(gap)); else near=Math.min(near,gap); }
  if (!(miss<1e-7)) throw Error("The circles miss each other by "+miss);
  if (near<-1e-7) throw Error("Two circles overlap by "+(-near)+" without being neighbours");
  out.spare=near;
  out.contacts=web.around.map((list,i)=>list.map(j=>{
    let angle; if (out.kind==="ball") { const {e1,e2}=frame(S[i].axis); angle=Math.atan2(dot(S[j].axis,e2),dot(S[j].axis,e1)); }
    else angle=Math.atan2(S[j].at[1]-S[i].at[1],S[j].at[0]-S[i].at[0]);
    return {to:j,angle:(angle+TAU)%TAU,far:far(i,j)};
  }));
  out.contacts.forEach((list,i)=>{ let turns=0; list.forEach((c,k)=>turns+=((list[(k+1)%list.length].angle-c.angle)%TAU+TAU)%TAU); if (list.length>2 && Math.abs(turns-TAU)>1e-6) throw Error("The neighbours of "+web.names[i]+" came out in another order"); });
}
module.exports={fromEdges,fromPoints,randomBall,solid,without,ball,tray,faces,checkWeb,frame,dot,cross,unit,TAU};
