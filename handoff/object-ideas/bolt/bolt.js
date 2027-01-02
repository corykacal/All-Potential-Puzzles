// Wavy nuts on a bolt whose left and right threads cross. node bolt.js shows the example, node bolt.js P H amp seconds seed searches
// A nut sits at a crossing (level h, column a), h+a even. Grooves join (h,a) to (h+1,a+1) and (h+1,a-1).
// Neighbouring nuts need a gap of at least 2+min(|turn between them|,amp). Level H is off the bolt.
"use strict";
const EXAMPLE={P:8,H:9,amp:2,on:"001010111101001101011101011101110011111111100011001010101001001000010000",start:14382};
const mod=(x,n)=>((x%n)+n)%n;
function make(P,H,amp) {
  const g=d=>{ d=mod(d,P); return 2+Math.min(d,P-d,amp); };
  const nodes=[],at={};
  for (let h=0;h<H;h++) for (let a=0;a<P;a++) if ((h+a)%2===0) { at[h+","+a]=nodes.length; nodes.push([h,a]); }
  const N=nodes.length,OFF=N,edges=[]; // OFF: nut removed
  nodes.forEach(([h,a],i)=>{ for (const s of [1,-1]) edges.push([i,h+1===H?OFF:at[(h+1)+","+mod(a+s,P)]]); });
  const fits=(i,j)=>j===OFF||(i!==OFF&&nodes[j][0]-nodes[i][0]>=g(nodes[j][1]-nodes[i][1]));
  const ok=Array.from({length:N+1},(_,i)=>Uint8Array.from({length:N+1},(_,j)=>fits(i,j)?1:0));
  return {P,H,amp,nodes,N,OFF,edges,ok};
}
function neighbours(m,on) {
  const nb=Array.from({length:m.N+1},()=>[]);
  m.edges.forEach(([i,j],k)=>{ if (on[k]) { nb[i].push(j); nb[j].push(i); } });
  return nb;
}
// Distance in turns (one nut moved any way it can) from "all off" to every state.
function solve(m,nb) {
  const n=m.N+1,dist=new Int16Array(n*n*n).fill(-1),from=new Int32Array(n*n*n).fill(-1);
  let layer=[m.OFF*(n*n+n+1)]; dist[layer[0]]=0; let d=0,count=1;
  const legal=(i,j,k)=>m.ok[i][j]&&m.ok[j][k];
  while (layer.length) {
    d++; const next=[];
    for (const s of layer) for (let q=0;q<3;q++) {
      const w=[n*n,n,1][q],x=[Math.floor(s/n/n),Math.floor(s/n)%n,s%n],seen=new Set([x[q]]),stack=[x[q]];
      while (stack.length) for (const y of nb[stack.pop()]) {
        if (seen.has(y)) continue;
        const z=x.slice(); z[q]=y; if (!legal(...z)) continue;
        seen.add(y); stack.push(y);
        const t=s+(y-x[q])*w; if (dist[t]<0) { dist[t]=d; from[t]=s; next.push(t); count++; }
      }
    }
    layer=next;
  }
  return {dist,from,count,n};
}
const split=(s,n)=>[Math.floor(s/n/n),Math.floor(s/n)%n,s%n];
function best(m,r) { // deepest start with the three nuts nested
  let b=[-1,0];
  for (let i=0;i<m.N;i++) for (let j=0;j<m.N;j++) { if (m.nodes[j][0]-m.nodes[i][0]!==2||m.nodes[j][1]!==m.nodes[i][1]) continue;
    for (let k=0;k<m.N;k++) if (m.nodes[k][0]-m.nodes[j][0]===2&&m.nodes[k][1]===m.nodes[j][1]) {
      const s=(i*r.n+j)*r.n+k; if (r.dist[s]>b[0]) b=[r.dist[s],s]; } }
  return b;
}
function random(seed) { let s=seed>>>0; return ()=>{ s=s+0x6D2B79F5|0; let t=Math.imul(s^s>>>15,1|s); t=t+Math.imul(t^t>>>7,61|t)^t; return ((t^t>>>14)>>>0)/4294967296; }; }
function search(m,seconds,rnd) {
  const E=m.edges.length,end=Date.now()+1000*seconds; let top={score:-1},tries=0;
  while (Date.now()<end) {
    let on=Uint8Array.from({length:E},()=>rnd()<.62?1:0),s=-1,stale=0,keep;
    while (stale<250&&Date.now()<end) {
      const t=on.slice(); for (let c=1+Math.floor(rnd()*3);c--;) t[Math.floor(rnd()*E)]^=1;
      tries++; const r=solve(m,neighbours(m,t)),b=best(m,r);
      if (b[0]>=s) { stale=b[0]>s?0:stale+1; s=b[0]; on=t; keep=b[1]; } else stale++;
    }
    if (s>top.score) top={score:s,on,start:keep};
  }
  return {...top,tries};
}
function report(m,top,rnd) {
  const nb=neighbours(m,top.on),r=solve(m,nb),show=s=>split(s,r.n).map(i=>i===m.OFF?"off":m.nodes[i].join("/")).join("  ");
  const path=[top.start]; while (r.from[path.at(-1)]>=0) path.push(r.from[path.at(-1)]);
  // Single groove steps, choices on the way, and random play.
  const steps=s=>{ const x=split(s,r.n),o=[]; for (let q=0;q<3;q++) for (const y of nb[x[q]]) { const z=x.slice(); z[q]=y; if (m.ok[z[0]][z[1]]&&m.ok[z[1]][z[2]]&&x[q]!==m.OFF) o.push((z[0]*r.n+z[1])*r.n+z[2]); } return o; };
  const goal=m.OFF*(r.n*r.n+r.n+1); let dist=new Map([[top.start,0]]),l=[top.start],topOff=null;
  for (const s of l) for (const t of steps(s)) if (!dist.has(t)) { dist.set(t,dist.get(s)+1); l.push(t); if (topOff===null&&t%r.n===m.OFF) topOff=dist.get(t); }
  let wins=0,runs=200; for (let i=0;i<runs;i++) { let s=top.start; for (let k=0;k<2000;k++) { const o=steps(s); s=o[Math.floor(rnd()*o.length)]; if (s===goal) { wins++; break; } } }
  const reach=l.length; let dec=0; path.forEach(s=>{ if (steps(s).length>2) dec++; });
  return {turns:top.score,steps:dist.get(goal),firstOffSteps:topOff,positions:reach,choicePoints:dec,randomWins2000:wins/runs,path:path.map(show)};
}
module.exports={make,neighbours,solve,search,report,random,split};

// Shapes in millimetres, for pictures: R bolt radius, U one groove step.
const R=25,COLS=p=>2*p.P,unit=p=>2*Math.PI*R/COLS(p),base=18;
const zOf=(p,v)=>base+(1.12+v)*unit(p);
function sheet(nu,nv,point,close=true) { // closed tube of points, capped by centre fans when asked
  const v=[],f=[]; for (let j=0;j<=nv;j++) for (let i=0;i<nu;i++) v.push(point(i/nu,j/nv));
  for (let j=0;j<nv;j++) for (let i=0;i<nu;i++) { const a=j*nu+i,b=j*nu+(i+1)%nu,c=a+nu,d=b+nu; f.push([a,b,d],[a,d,c]); }
  if (close) for (const j of [0,nv]) { const k=v.length,z=v[j*nu][2]; v.push([0,0,z]); for (let i=0;i<nu;i++) { const a=j*nu+i,b=j*nu+(i+1)%nu; f.push(j?[a,b,k]:[b,a,k]); } }
  return {v,f};
}
const hexR=(t,ap,cap)=>{ const s=Math.PI/3,x=mod(t+s/2,s)-s/2; return Math.min(ap/Math.cos(x),cap); };
function boltParts(p,on) {
  const m=make(p.P,p.H,p.amp),U=unit(p),C=COLS(p),seg=[];
  m.edges.forEach(([i],k)=>{ if (!+on[k]) return; const [h,a]=m.nodes[i],s=k%2?-1:1; for (const q of [0,p.P]) seg.push([a+q,h,s]); });
  const byH=Array.from({length:p.H+1},(_,h)=>seg.filter(e=>Math.abs(e[1]-h)<=1));
  const away=(u,v)=>{ let d=9; for (const [a,h,s] of byH[Math.max(0,Math.min(p.H,Math.floor(v)))]||[]) { const x=mod(u-a+C/2,C)-C/2,y=v-h,t=Math.max(0,Math.min(1,(x*s+y)/2)); d=Math.min(d,Math.hypot(x-s*t,y-t)); } return d; };
  const topV=p.H-.2,zt=zOf(p,topV),nu=960,nv=560,z0=base-1;
  const tube=sheet(nu,nv,(i,j)=>{ const z=z0+(zt-z0)*j,u=i*C,v=(z-base)/U-1.12,d=away(u,v);
    let r=R-Math.max(0,1.2-(zt-z)); if (v>-1) r-=4*Math.max(0,Math.min(1,(.33-d)/.1)); return [r*Math.cos(2*Math.PI*i),r*Math.sin(2*Math.PI*i),z]; });
  const low=f=>f.every(k=>Math.hypot(tube.v[k][0],tube.v[k][1])<R-.6&&k<nu*(nv+1));
  const head=sheet(240,8,(i,j)=>{ const z=j*base,e=Math.max(0,1.5-Math.min(z,base-z)); const r=hexR(2*Math.PI*i,38,42)-e; return [r*Math.cos(2*Math.PI*i),r*Math.sin(2*Math.PI*i),z]; });
  return [{name:"shaft",color:"#a9b7c8",v:tube.v,f:tube.f.filter(f=>!low(f))},{name:"grooves",color:"#33446f",v:tube.v,f:tube.f.filter(low)},{name:"head",color:"#33446f",...head}];
}
// Nut with its peg at the origin height, peg at angle 0. Flat bands at the pegs, a peak midway.
function nutParts(p,name,color) {
  const U=unit(p),C=COLS(p),gap=.25/U,wave=u=>{ const x=Math.abs(mod(u,p.P)-p.P/2); return p.amp-Math.min(x,p.amp); };
  const nu=16*C,rows=[-1,-.85,-.55,0,.55,.85,1],ri=R+.4,v=[],f=[],id=new Map();
  const hole=(i,j)=>{ if (j<2||j>3) return false; const u=(i+.5)/nu*C,x=mod(u+p.P/2,p.P)-p.P/2; return Math.abs(x)>.42&&Math.abs(x)<1.06; };
  const at=(i,j,o)=>{ i=mod(i,nu); const k=i+","+j+","+o; if (!id.has(k)) { const t=2*Math.PI*i/nu,edge=(j===0||j===6)?1:0,r=o?hexR(t,33,36.5)-edge*1.2:ri,z=(wave(i/nu*C)+rows[j]*(1-gap))*U; id.set(k,v.length); v.push([r*Math.cos(t),r*Math.sin(t),z]); } return id.get(k); };
  const quad=(a,b,c,d)=>f.push([a,b,c],[a,c,d]),full=(i,j)=>j>=0&&j<6&&!hole(mod(i,nu),j);
  for (let i=0;i<nu;i++) for (let j=0;j<6;j++) { if (!full(i,j)) continue;
    quad(at(i,j,1),at(i+1,j,1),at(i+1,j+1,1),at(i,j+1,1)); quad(at(i+1,j,0),at(i,j,0),at(i,j+1,0),at(i+1,j+1,0));
    if (!full(i,j-1)) quad(at(i,j,0),at(i+1,j,0),at(i+1,j,1),at(i,j,1)); if (!full(i,j+1)) quad(at(i,j+1,1),at(i+1,j+1,1),at(i+1,j+1,0),at(i,j+1,0));
    if (!full(i-1,j)) quad(at(i,j,0),at(i,j,1),at(i,j+1,1),at(i,j+1,0)); if (!full(i+1,j)) quad(at(i+1,j,1),at(i+1,j,0),at(i+1,j+1,0),at(i+1,j+1,1)); }
  const pegs=[0,1].map(q=>{ const s=sheet(28,6,(i,j)=>{ const t=2*Math.PI*i,[x,r]=[[21.4,2],[22,2.5],[33,2.5],[33,4],[35.6,4],[36.6,3],[36.6,2.9]][Math.round(j*6)]; return [x,r*Math.cos(t),r*Math.sin(t)]; },false);
    const k=s.v.length; s.v.push([36.6,0,0],[21.4,0,0]); for (let i=0;i<28;i++) s.f.push([6*28+i,6*28+(i+1)%28,k],[(i+1)%28,i,k+1]);
    return {name:name+" peg "+q,color:"#f4f6f8",v:q?s.v.map(([x,y,z])=>[-x,-y,z]):s.v,f:s.f}; });
  return [{name,color,v,f},...pegs];
}
const put=(parts,a,x,y,z,tip=0)=>parts.map(q=>({...q,v:q.v.map(([X,Y,Z])=>{ const c=Math.cos(a),s=Math.sin(a),[u,w]=[X*c-Y*s,X*s+Y*c],C=Math.cos(tip),S=Math.sin(tip); return [x+u,y+w*C-Z*S,z+w*S+Z*C]; })}));
function scene(p,win,turn=0,lie=[]) {
  const colors=["#ffc226","#e5402f","#2f62dc"],m=make(p.P,p.H,p.amp),x=split(p.start,m.N+1),U=unit(p),parts=put(boltParts(p,p.on),turn,0,0,0);
  colors.forEach((c,q)=>{ const n=nutParts(p,"nut "+q,c);
    if (win) parts.push(...put(n,...lie[q])); else { const [h,a]=m.nodes[x[q]]; parts.push(...put(n,2*Math.PI*a/COLS(p)+turn,0,0,zOf(p,h))); } });
  return parts;
}
Object.assign(module.exports,{scene,unit});
if (require.main===module) {
  if (process.argv.length<3) { // the bolt in the pictures
    const p=EXAMPLE,m=make(p.P,p.H,p.amp); console.log(report(m,{on:Array.from(p.on,Number),start:p.start,score:23},random(1))); return;
  }
  const [P=6,H=8,amp=3,sec=8,seed=1]=process.argv.slice(2).map(Number),m=make(P,H,amp),rnd=random(seed);
  const top=search(m,sec,rnd); console.log({P,H,amp,nodes:m.N,tries:top.tries},report(m,top,rnd));
  console.log(JSON.stringify({P,H,amp,on:Array.from(top.on).join(""),start:top.start}));
}
