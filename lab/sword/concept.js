// Sword in the Stone: seeded generator, exact grid solver.
//   node lab/sword/concept.js search SEED POLISH [MOVES]   find a deep puzzle, or one of MOVES moves, as JSON
//   node lab/sword/concept.js report FILE|JSON     depth, wrong turns, random play, off-grid check
// Pictured (31 moves): {"F":4193788,"G":8677865,"B":[0,5,4,0,7,0,5,4,5,4]}
// Easy (8 moves):      {"F":8093644,"G":3522540,"B":[0,4,4,4,0,4,4,7,5,4]}
// A stone has two open floors, K levels apart. Each floor is a 5x5 field with a window (bit set = open).
// A blade has L levels, tip first. Level i has a round core and two arms, 0 to 2 cells long.
// Pose: core cell x,y, quarter turn t, and p = the blade level inside the top floor.
// The blade is legal when its level fits each floor's window. The stone's walls stay clear of the arms.
"use strict";
const N=5,K=4,L=10,D=[[1,0],[0,1],[-1,0],[0,-1]];
const bit=(x,y)=>x<0||y<0||x>=N||y>=N?-1:1<<(y*N+x);
// Cells of arm pair a=3*right+left, at core c, turn t. -1 when it leaves the field.
const still=[],sweep=[];
for (let a=0;a<9;a++) { still[a]=[];sweep[a]=[];
  for (let s=0;s<100;s++) {
    const x=s%5,y=(s/5|0)%5,t=s/25|0,len=[a/3|0,a%3]; let m=bit(x,y),w=m;
    for (let k=0;k<2;k++) { const [dx,dy]=D[(t+2*k)%4],[ex,ey]=D[(t+2*k+1)%4];
      for (let i=1;i<=len[k];i++) { const b=bit(x+i*dx,y+i*dy); m=m<0||b<0?-1:m|b; }
      if (len[k]) for (let i=0;i<=len[k];i++) for (let j=0;j<=len[k];j++) { // turn by +90 degrees
        const X=x+i*dx+j*ex,Y=y+i*dy+j*ey,b=bit(X,Y); w=w<0||b<0?-1:w|b; }
    }
    still[a][s]=m; sweep[a][s]=w;
  } }
const ARMS=[0,1,3,4,4,2,5,6,7]; // arm pairs the search may cut, both-sided ones twice
const inside=(m,F)=>m>=0&&(m&~F)===0;
function rules({F,G,B}) {
  const fit=(s,p)=>p<0||inside(still[B[p]][s],F)&&(p<K||inside(still[B[p-K]][s],G));
  const turn=(s,p)=>p>=0&&inside(sweep[B[p]][s],F)&&(p<K||inside(sweep[B[p-K]][s],G)); // s to s+25
  // All results of one move: a slide or a lift of any length, or one quarter turn.
  const moves=v=>{ const out=[],s=v%100,p=v/100|0,x=s%5,y=(s/5|0)%5,t=s/25|0;
    for (const [dx,dy] of D) for (let i=1;;i++) { const X=x+i*dx,Y=y+i*dy;
      if (X<0||Y<0||X>=N||Y>=N) break; const q=t*25+Y*5+X; if (!fit(q,p)) break; out.push(p*100+q); }
    for (const d of [-1,1]) for (let q=p+d;q<L;q+=d) { if (q<0) { out.push(-1); break; } if (!fit(s,q)) break; out.push(q*100+s); }
    const up=(s+25)%100,dn=(s+75)%100;
    if (turn(s,p)&&fit(up,p)) out.push(p*100+up);
    if (turn(dn,p)&&fit(dn,p)) out.push(p*100+dn);
    return out; };
  return {fit,turn,moves};
}
function solve(P) { // distances to the win from every pose that can win
  const R=rules(P),dist=new Int16Array(100*L).fill(-1),next=new Int16Array(100*L).fill(-1); let wave=[],depth=1;
  for (let s=0;s<100;s++) for (let p=0;p<L&&R.fit(s,p);p++) { dist[p*100+s]=1; next[p*100+s]=-2; wave.push(p*100+s); }
  while (wave.length) { depth++; const w=[]; for (const v of wave) for (const u of R.moves(v))
    if (u>=0&&dist[u]<0) { dist[u]=depth; next[u]=v; w.push(u); } wave=w; }
  let start=-1; for (let v=100*(L-1);v<100*L;v++) if (dist[v]>(start<0?0:dist[start])) start=v;
  const path=[]; for (let v=start;v>=0;v=next[v]) path.push(v);
  return {dist,start,path,R};
}
const back=path=>{let n=0;for(let i=1;i<path.length;i++) if((path[i]/100|0)>(path[i-1]/100|0)) n++;return n;};
function rng(a) { return ()=>{a=a+0x6D2B79F5|0;let t=Math.imul(a^a>>>15,1|a);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296;}; }
// No loose islands: closed cells must reach the rim. Open cells must hang together.
function sound(F) {
  const flood=(seed,ok)=>{let m=seed&ok;for(;;){let n=m;for(let i=0;i<25;i++) if(m>>i&1) for(const [dx,dy] of D){const b=bit(i%5+dx,(i/5|0)+dy);if(b>0)n|=b&ok;}if(n===m)return m;m=n;}};
  let rim=0; for (let i=0;i<5;i++) rim|=bit(i,0)|bit(i,4)|bit(0,i)|bit(4,i);
  const shut=~F&0x1ffffff; return flood(rim,shut)===shut&&flood(F&-F,F)===F;
}
let goal=0; // wanted number of moves, 0 for as many as possible
// A blade looks like a sword when most levels have two arms and the tip is slim.
const look=P=>1.2*P.B.filter(a=>a>3&&a%3).length-3*P.B.slice(1,4).filter(a=>a>4||a===2).length;
const depth=s=>goal?40-4*Math.abs(s.dist[s.start]-goal):s.dist[s.start]+2*back(s.path);
function score(P) { const s=solve(P); return s.start<0?0:depth(s)+look(P); }
function search(seed,trials) {
  const r=rng(seed),n=k=>Math.floor(r()*k); let best=null,bs=-1,cur,cs;
  for (let i=0;i<trials;i++) {
    if (i%20000===0) { cur={F:0x1ffffff&~(1<<n(5)),G:0x1ffffff&~(1<<n(5)),B:Array.from({length:L},(_,j)=>j?ARMS[n(ARMS.length)]:0)}; cs=score(cur); }
    const P={F:cur.F,G:cur.G,B:[...cur.B]};
    for (let k=1+n(2);k--;) { const c=n(3); if (c===0) P.F^=1<<n(25); else if (c===1) P.G^=1<<n(25); else P.B[1+n(L-1)]=ARMS[n(ARMS.length)]; }
    if (!sound(P.F)||!sound(P.G)) continue;
    const s=score(P),T=2*(1-(i%20000)/20000)+.05;
    if (s>=cs||r()<Math.exp((s-cs)/T)) { cur=P; cs=s; if (s>bs) { bs=s; best=P; } }
  }
  return best;
}
function report(P) {
  const {dist,start,path,R}=solve(P),seen=new Set([start]),q=[start]; let edges=0;
  for (const v of q) for (const u of R.moves(v)) { edges++; if (u>=0&&!seen.has(u)) { seen.add(u); q.push(u); } }
  const r=rng(7),runs=[]; for (let k=0;k<400;k++) { let v=start,n=0; while (v>=0&&n<20000) { const m=R.moves(v); v=m[Math.floor(r()*m.length)]; n++; } runs.push(n); }
  runs.sort((a,b)=>a-b);
  const choice=path.map(v=>R.moves(v).length);
  return {moves:dist[start],pushBack:back(path),poses:seen.size,ends:q.filter(v=>R.moves(v).length===1).length,
    choices:(choice.reduce((a,b)=>a+b)/choice.length).toFixed(1),randomMedian:runs[200],randomWithin100:runs.filter(n=>n<=100).length/400,
    path:path.map(v=>`${v%5}${(v/5|0)%5}t${(v/25|0)%4}p${v/100|0}`).join(" ")};
}
// Off-grid check: slide in 1 mm steps, turn in 7.5 degree steps, print sizes with 0.45 mm gaps, blade upright.
// Travel in mm (a turn step counts 1) from start to win, beside the same measure for whole grid moves.
const memo=new Map();
function offgrid(P,g=1) { // g: step in mm, 1 or 2
  const {start,R}=solve(P),M=34/g+1|0,A=48/g,S=M*M*A,u=8,r=3.6,h=3.3,shut=F=>[...Array(49)].map((_,i)=>[i%7-1,(i/7|0)-1]).filter(([x,y])=>!(bit(x,y)>0&&F&bit(x,y)));
  const table=(a,F)=>{ const ok=new Uint8Array(S),e=[a/3|0,a%3].map(n=>n?Math.sqrt((n*u+3.9)**2-h*h):0),c0=(e[0]-e[1])/2,H=(e[0]+e[1])/2,Z=shut(F),q=u/2-.45;
    for (let t=0;t<A;t++) { const co=Math.cos(t*2*Math.PI/A),si=Math.sin(t*2*Math.PI/A),X=Math.abs(co)*H+Math.abs(si)*h,Y=Math.abs(si)*H+Math.abs(co)*h,Q=q*(Math.abs(co)+Math.abs(si));
      for (let i=0;i<M*M;i++) { const x=i%M*g-g,y=(i/M|0)*g-g; let free=true;
        for (const [cx,cy] of Z) { const dx=cx*u-x,dy=cy*u-y; if (Math.hypot(Math.max(0,Math.abs(dx)-q),Math.max(0,Math.abs(dy)-q))<r) { free=false; break; }
          if (!H) continue; const bx=dx-co*c0,by=dy-si*c0;
          if (Math.abs(bx)<X+q&&Math.abs(by)<Y+q&&Math.abs(bx*co+by*si)<H+Q&&Math.abs(by*co-bx*si)<h+Q) { free=false; break; } }
        if (free) ok[t*M*M+i]=1; } } return ok; };
  if (memo.size>400) memo.clear();
  const T=(a,F)=>{const k=[g,a,F].join(); if (!memo.has(k)) memo.set(k,table(a,F)); return memo.get(k);},fa=P.B.map(a=>T(a,P.F)),ga=P.B.map(a=>T(a,P.G));
  const ok=(s,p)=>fa[p][s]&&(p<K||ga[p-K][s]);
  const run=(from,near,kind)=>{ const seen=new Map([[from,0]]),pre=new Map(),B=[[from]]; for (let d=0;d<B.length;d++) for (const v of B[d]||[]) { if (v<0) { let n=0,last=-1,back=0; for (let w=v;pre.has(w);w=pre.get(w)) { const k=kind(w,pre.get(w)); if (k!==last) { n++; back+=k===3; } last=k; } return {mm:d,moves:n,back}; } if (seen.get(v)<d) continue;
      for (const [w,c] of near(v)) if (!(seen.get(w)<=d+c)) { seen.set(w,d+c); pre.set(w,v); (B[d+c]||(B[d+c]=[])).push(w); } } return {mm:Infinity}; };
  const fine=v=>{ const s=v%S,p=v/S|0,i=s%(M*M),t=s/(M*M)|0,x=i%M,y=i/M|0,out=[],go=(s2,p2,c)=>{ if (p2<0) out.push([-1,c]); else if (p2<L&&ok(s2,p2)) out.push([p2*S+s2,c]); };
    if (x) go(s-1,p,g); if (x<M-1) go(s+1,p,g); if (y) go(s-M,p,g); if (y<M-1) go(s+M,p,g);
    go((t+1)%A*M*M+i,p,g); go((t+A-1)%A*M*M+i,p,g); go(s,p-1,u); go(s,p+1,u); return out; };
  const coarse=v=>R.moves(v).map(w=>{ if (w<0) return [w,((v/100|0)+1)*u]; const a=v%100,b=w%100; return [w,(Math.abs((v/100|0)-(w/100|0))+Math.abs(a%5-b%5)+Math.abs((a/5|0)%5-(b/5|0)%5))*u+((a/25|0)===(b/25|0)?0:12)]; });
  const s=start%100,from=(start/100|0)*S+(s/25|0)*A/4*M*M+((s/5|0)%5*u/g+1)*M+s%5*u/g+1;
  // A move here is a stretch of pure sliding, pure turning, or pulling. 3 is pushing back in.
  const kind=n=>(w,v)=>{ const a=w<0?-1:w/n|0,b=v/n|0; return a<b?2:a>b?3:(n===S?(w%S/(M*M)|0)!==(v%S/(M*M)|0):(w%100/25|0)!==(v%100/25|0))?1:0; };
  return {grid:run(start,coarse,kind(100)),free:run(from,fine,kind(S))};
}
// Improve a grid puzzle by the off-grid measure, so that no shortcut between the grid places is left.
function polish(P,seed,trials) {
  const r=rng(seed),n=k=>Math.floor(r()*k),val=Q=>{ const s=solve(Q); if (s.start<0) return 0; const {free:f,grid:g}=offgrid(Q,2); if (!(f.mm<1e9)) return 0;
    return goal?5*depth(s)+200*Math.min(.95,f.mm/g.mm)+6*look(Q):f.mm+6*f.moves+12*f.back+6*look(Q); };
  let cur=P,cs=val(P),best=P,bs=cs;
  for (let i=0;i<trials;i++) { const Q={F:cur.F,G:cur.G,B:[...cur.B]};
    for (let k=1+n(2);k--;) { const c=n(3); if (c===0) Q.F^=1<<n(25); else if (c===1) Q.G^=1<<n(25); else Q.B[1+n(L-1)]=ARMS[n(ARMS.length)]; }
    if (!sound(Q.F)||!sound(Q.G)) continue;
    const s=val(Q),T=12*(1-i/trials)+.5; if (s>=cs||r()<Math.exp((s-cs)/T)) { cur=Q; cs=s; if (s>bs) { bs=s; best=Q; } } }
  return best; }
const show=F=>Array.from({length:5},(_,y)=>Array.from({length:5},(_,x)=>F>>(y*5+x)&1?".":"#").join("")).join(" ");
module.exports={N,K,L,D,solve,report,search,offgrid,rules,show};
if (require.main===module) { const [c,a,b]=process.argv.slice(2);
  if (c==="search") { goal=+process.argv[5]||0; const P=polish(search(+a,60000),+a,+b); console.log(JSON.stringify(P)); console.log(show(P.F),"|",show(P.G)); console.log(JSON.stringify({travel:offgrid(P),...report(P)})); }
  if (c==="report") { const P=JSON.parse(a[0]==="{"?a:require("node:fs").readFileSync(a)); console.log(show(P.F),"|",show(P.G)); console.log(JSON.stringify({...report(P),travel:offgrid(P)})); } }
