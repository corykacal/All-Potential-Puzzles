// One loose fence frame on a board. Ducks stand on the board and stay where they are until a wall
// of the frame reaches them. Then the wall takes them along, and a pushed duck pushes the next one.
// Goal: every duck on the pond, which is part of the board.
//   node flock.js F R ducks seed tries walls    searches frames and prints the best
// F: cells across the frame. R: places of the frame each way. Every wall grows from the rim of the
// frame, so the frame is one printed piece and no cell is closed off.
"use strict";
const D=[[1,0],[-1,0],[0,1],[0,-1]],names="RLDU";
function rng(s){return()=>{s=s+0x6D2B79F5|0;let t=Math.imul(s^s>>>15,1|s);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296;};}
// b: F,R, V[y][x] wall left of x, H[y][x] wall above y, ducks [[x,y]..] in the frame, f0, pond [[x,y]..] on the board
function solve(b,full){
  const {F,R}=b,C=F*F,k=b.ducks.length,N=R*R*C**k,pond=new Set(b.pond.map(([x,y])=>y*99+x));
  // free[d][c]: the cell a duck reaches inside the frame when the frame steps in direction d, or -1 at a wall
  const free=D.map(([dx,dy],d)=>Array.from({length:C},(_,c)=>{const x=c%F,y=c/F|0;
    return(d==0?b.V[y][x]:d==1?b.V[y][x+1]:d==2?b.H[y][x]:b.H[y+1][x])?-1:c-dx-dy*F;}));
  const dec=s=>{const o=[];for(let i=0;i<k;i++){o.push(s%C);s=s/C|0;}return[s%R,s/R|0,o];};
  const enc=(x,y,o)=>{o.sort((a,b)=>a-b);let s=y*R+x;for(let i=k-1;i>=0;i--)s=s*C+o[i];return s;};
  const step=(s,d)=>{const[x,y,o]=dec(s),u=x+D[d][0],v=y+D[d][1];if(u<0||v<0||u>=R||v>=R)return -1;
    const held=c=>{const t=free[d][c];return t<0||(o.includes(t)&&held(t));};
    return enc(u,v,o.map(c=>held(c)?c:free[d][c]));};
  const home=s=>{const[x,y,o]=dec(s);return o.every(c=>pond.has((y+(c/F|0))*99+x+c%F));};
  const start=enc(...b.f0,b.ducks.map(([x,y])=>y*F+x)),from=new Int32Array(N).fill(-1),q=[start];from[start]=-2;let goal=-1;
  for(let h=0;h<q.length;h++){const s=q[h];if(home(s)){if(goal<0){goal=s;if(!full)break;}continue;}
    for(let d=0;d<4;d++){const t=step(s,d);if(t>=0&&from[t]==-1){from[t]=s*4+d;q.push(t);}}}
  if(goal<0)return{len:-1,seen:q.length};
  const path=[];for(let s=goal;s!=start;s=from[s]>>2)path.unshift(from[s]&3);
  const r={len:path.length,turns:path.filter((d,i)=>!i||d!=path[i-1]).length,seen:q.length,path,start,goal,step,dec,home};
  if(full){const back=new Map(),togo=new Map(),w=[];for(const s of q){if(home(s)){togo.set(s,0);w.push(s);continue;}
      for(let d=0;d<4;d++){const t=step(s,d);if(t>=0&&t!=s)(back.get(t)||back.set(t,[]).get(t)).push(s);}}
    for(let h=0;h<w.length;h++)for(const p of back.get(w[h])||[])if(!togo.has(p)){togo.set(p,togo.get(w[h])+1);w.push(p);}r.togo=togo;}
  return r;}
function sound(b){const F=b.F,W=F+1,p=Array.from({length:W*W},(_,i)=>{const x=i%W,y=i/W|0;return x&&y&&x<F&&y<F?i:0;}),g=i=>p[i]==i?i:p[i]=g(p[i]);
  const use=[];for(let y=0;y<F;y++)for(let x=1;x<F;x++)if(b.V[y][x])use.push([y*W+x,y*W+W+x]);
  for(let y=1;y<F;y++)for(let x=0;x<F;x++)if(b.H[y][x])use.push([y*W+x,y*W+x+1]);
  for(const[a,c]of use){const u=g(a),v=g(c);if(u==v)return false;p[u>v?u:v]=Math.min(u,v);}
  return use.every(([a])=>g(a)==0)&&use.length;}
function search(F,R,k,seed,tries,most){const rand=rng(seed),m=R>>1,g=F+R-1,h=(g>>1)-1,V=Array.from({length:F},()=>[1,...Array(F-1).fill(0),1]),H=[Array(F).fill(1),...Array.from({length:F-1},()=>Array(F).fill(0)),Array(F).fill(1)];
  let b={F,R,V,H,f0:[m,m],ducks:[[0,0],[F-1,F-1],[F-1,0],[0,F-1]].slice(0,k),pond:k==3?[[h,h],[h+1,h],[h,h+1],[h+1,h+1]]:[[h,h],[h+1,h],[h,h+1],[h+1,h+1]]},s=-1e9,best,bs=-1e9;
  for(let t=0;t<tries;t++){const c={...b,V:b.V.map(a=>[...a]),H:b.H.map(a=>[...a])};
    for(let n=1+(rand()*3|0);n--;){const i=rand()*F|0,j=1+(rand()*(F-1)|0);if(rand()<.5)c.V[i][j]^=1;else c.H[j][i]^=1;}
    const n=sound(c);if(n===false||n>most)continue;const r=solve(c),z=r.len<0?-50+Math.log(r.seen):r.turns+.5*r.len;
    if(z>=s||rand()<Math.exp((z-s)/1.2)){b=c;s=z;}if(z>bs){bs=z;best=c;}}
  return best;}
function show(b,o=[]){let t="";for(let y=0;y<=b.F;y++){t+=b.H[y].map(h=>"+"+(h?"--":"  ")).join("")+"+\n";if(y<b.F)t+=b.V[y].map((v,x)=>(v?"|":" ")+(x<b.F?(o.includes(y*b.F+x)?"D ":"  "):"")).join("")+"\n";}return t;}
function play(r,rand,limit=2000,runs=200){let won=0,sum=0;for(let k=0;k<runs;k++){let s=r.start,n=0;while(n<limit&&!r.home(s)){const m=[0,1,2,3].map(d=>r.step(s,d)).filter(t=>t>=0);s=m[rand()*m.length|0];n++;}if(r.home(s)){won++;sum+=n;}}return{wins:won/runs,mean:won?sum/won|0:0};}
// Replays the shortest solution with round ducks in mm, small steps, overlaps pushed apart. cap: a floor
// dimple is ASSUMED to centre a duck that ends a step within cap mm; the dimple itself is not modelled.
//   node flock.js replay
const C=22; // mm per cell
function replay(b,r,{cap=0,mu,play,slip,base=8,belly=10.5,half=2,seed=1}){const rand=rng(seed);const segs=[];for(let y=0;y<b.F;y++)for(let x=0;x<=b.F;x++)if(b.V[y][x])segs.push([x*C,y*C,x*C,y*C+C]);for(let y=0;y<=b.F;y++)for(let x=0;x<b.F;x++)if(b.H[y][x])segs.push([x*C,y*C,x*C+C,y*C]);
 let s=r.start,f=[b.f0[0]*C,b.f0[1]*C];const d=b.ducks.map(([x,y])=>[f[0]+(x+.5)*C,f[1]+(y+.5)*C]);let worst=0;
 const fr=Math.atan(mu),h=.25;
 let mv=-1;for(const e of r.path){mv++;const[dx,dy]=D[e],tgt=[f[0]+dx*C,f[1]+dy*C],jit=[(rand()*2-1)*play,(rand()*2-1)*play];
  for(let k=1;k<=C/h;k++){const fx=f[0]+dx*h*k+jit[0]*Math.abs(dy),fy=f[1]+dy*h*k+jit[1]*Math.abs(dx);
   for(let it=0;it<400;it++){let any=0;const shove=(i,nx,ny,o)=>{any=Math.max(any,o);if(slip){const a=Math.atan2(ny,nx),m=Math.atan2(dy,dx);let g=m-a;g=Math.atan2(Math.sin(g),Math.cos(g));if(Math.abs(g)<1.55){const t=Math.sign(g)*Math.min(Math.abs(g),fr);const q=o/Math.cos(t);nx=Math.cos(a+t);ny=Math.sin(a+t);o=q;}}d[i][0]+=nx*o;d[i][1]+=ny*o;};
    for(let i=0;i<d.length;i++)for(const[x0,y0,x1,y1]of segs){const px=Math.max(fx+x0,Math.min(fx+x1,d[i][0])),py=Math.max(fy+y0,Math.min(fy+y1,d[i][1])),ux=d[i][0]-px,uy=d[i][1]-py,l=Math.hypot(ux,uy),o=base+half-l;if(o>1e-4)shove(i,ux/l,uy/l,o);}
    for(let i=0;i<d.length;i++)for(let j=0;j<i;j++){const ux=d[i][0]-d[j][0],uy=d[i][1]-d[j][1],l=Math.hypot(ux,uy),o=2*belly-l;if(o>1e-4){shove(i,ux/l,uy/l,o/2);shove(j,-ux/l,-uy/l,o/2);}}
    if(any<1e-3)break;if(it==399)return"jam "+mv+" "+"RLDU"[e]+" k"+k+" frame "+[fx,fy].map(q=>q.toFixed(1))+" ducks "+d.map(q=>[(q[0]-fx)/C,(q[1]-fy)/C].map(z=>z.toFixed(2)).join()).join(" ");}}
  f=tgt;s=r.step(s,e);for(const q of d){const c=q.map(v=>(Math.floor(v/C)+.5)*C),l=Math.hypot(q[0]-c[0],q[1]-c[1]);if(l<cap){q[0]=c[0];q[1]=c[1];}}const want=new Set(r.dec(s)[2]);
  for(const q of d){const x=(q[0]-f[0])/C-.5,y=(q[1]-f[1])/C-.5,c=Math.round(y)*b.F+Math.round(x);if(!want.delete(c))return"wrong cell";worst=Math.max(worst,Math.abs(x-Math.round(x))*C,Math.abs(y-Math.round(y))*C);}}
 return worst;}
module.exports={replay,solve,search,show,play,rng,D};
if(require.main===module&&process.argv[2]=="replay"){const b={"F":4,"R":3,"V":[[1,0,1,0,1],[1,0,0,0,1],[1,0,0,0,1],[1,0,1,0,1]],"H":[[1,1,1,1],[0,0,0,0],[1,1,1,0],[0,0,0,0],[1,1,1,1]],"f0":[1,1],"ducks":[[0,0],[3,3],[3,0],[0,3]],"pond":[[2,2],[3,2],[2,3],[3,3]]},r=solve(b);
  for(const cap of[0,3])for(const mu of[0,.3,.6])for(const play of[.3,.5]){let ok=0;for(let seed=1;seed<=5;seed++)ok+=typeof replay(b,r,{cap,mu,play,slip:mu?1:0,base:8.4,belly:10.6,seed})=="number";console.log(JSON.stringify({dimple:cap,friction:mu,play,right:ok+"/5"}));}
}else if(require.main===module){const[F,R,k,seed,tries,most]=process.argv.slice(2).map(Number),b=search(F,R,k,seed,tries,most),r=solve(b,true);
  console.log(show(b,b.ducks.map(([x,y])=>y*F+x)));if(r.len>=0){let s=r.start,worse=0;for(const d of r.path){if([0,1,2,3].some(e=>{const t=r.step(s,e);return t>=0&&(!r.togo.has(t)||r.togo.get(t)>=r.togo.get(s)+1);}))worse++;s=r.step(s,d);}
  console.log(show(b,r.dec(r.goal)[2]),r.dec(r.goal)[0],r.dec(r.goal)[1]);
  console.log(JSON.stringify({F,R,ducks:k,seed,steps:r.len,turns:r.turns,reach:r.seen,stuck:+(1-r.togo.size/r.seen).toFixed(3),wrongTurnsOffered:worse,path:r.path.map(d=>names[d]).join(""),random:play(r,rng(7))}));console.log(JSON.stringify(b));}}
