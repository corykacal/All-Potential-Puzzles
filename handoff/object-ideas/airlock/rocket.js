// Cargo hold of a rocket, one solid hull with a single opening two cells wide at the engine end.
// node rocket.js SEED TRIES : searches loads, prints the deepest. A move is one piece sliding straight, any distance.
// node rocket.js airlock : solves the pictured load again.
// Every piece may leave through the opening. Each load must empty completely, so it also goes in that way.
"use strict";
const hold=(process.env.HOLD||".##./####/####/####/####/####").split("/"),W=4,H=hold.length,OUT=99,[X0,X1]=[1,2];
const cell=(x,y)=>1<<(y*W+x);
let room=0;hold.forEach((r,y)=>[...r].forEach((c,x)=>{if(c==="#")room|=cell(x,y);}));
// Shapes at most two wide, so each can pass the opening. 0 is the astronaut.
const shapes=["##/##","##","#/#","#/#/#","##/#.","##/.#","#./##",".#/##","##/#./#.","##/.#/.#","#./#./##",".#/.#/##","#./##/.#",".#/##/#.","#./##/#.",".#/##/.#","##/#./##","##/.#/##"]
  .map(s=>{const c=[];s.split("/").forEach((r,y)=>[...r].forEach((k,x)=>k==="#"&&c.push([x,y])));return c;});
function rng(s){return()=>{s=s+0x6D2B79F5|0;let t=Math.imul(s^s>>>15,1|s);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
// mask[shape][place], 0 if it does not fit. steps: for each direction the next place.
const mask=shapes.map(c=>Array.from({length:W*H},(_,p)=>{let m=0;for(const[x,y]of c){const a=x+p%W,b=y+(p/W|0);if(a>=W||b>=H||!(room&cell(a,b)))return 0;m|=cell(a,b);}return m;}));
// Cells a piece sweeps on its way straight down and out, 0 if it is too far to one side.
const drop=shapes.map((c,k)=>Array.from({length:W*H},(_,p)=>{if(!mask[k][p])return 0;let m=0;for(const[x,y]of c){const a=x+p%W;if(a<X0||a>X1)return 0;for(let b=y+(p/W|0);b<H;b++)m|=cell(a,b);}return m;}));
const D=[1,-1,W,-W],names="RLDU";
function moves(kind,s){const out=[];let full=0;s.forEach((p,i)=>{if(p!==OUT)full|=mask[kind[i]][p];});
  s.forEach((p,i)=>{if(p===OUT)return;const k=kind[i],rest=full&~mask[k][p];
    if(drop[k][p]&&!(drop[k][p]&rest)){const t=s.slice();t[i]=OUT;out.push([t,i,"out"]);}
    for(let d=0;d<4;d++)for(let q=p,n=1;;n++){const a=q%W;if(d===0&&a===W-1||d===1&&a===0)break;q+=D[d];if(q<0||q>=W*H||!mask[k][q]||mask[k][q]&rest)break;
      const t=s.slice();t[i]=q;out.push([t,i,names[d]+n]);}});
  return out;}
const key=(kind,s)=>{const a=s.map((p,i)=>i?kind[i]*100+p:p);const h=a[0];return h+","+a.slice(1).sort((x,y)=>x-y).join();}; // equal pieces are alike
function solve(kind,s0,cap=40000,goal=s=>s[0]===OUT){const seen=new Map([[key(kind,s0),null]]);let layer=[s0],d=0;
  while(layer.length){d++;const nl=[];for(const s of layer){const ks=key(kind,s);for(const[t,i,how]of moves(kind,s)){const k=key(kind,t);if(seen.has(k))continue;seen.set(k,[ks,i,how,t]);
      if(goal(t)){const path=[];for(let q=k;seen.get(q);q=seen.get(q)[0])path.push(seen.get(q).slice(1));return{depth:d,states:seen.size,path:path.reverse()};}nl.push(t);}
    if(seen.size>cap)return{depth:0,states:seen.size};}layer=nl;}
  return{depth:-1,states:seen.size};}
function walk(kind,s,r,cap){for(let c=0;c<cap;c++){const m=moves(kind,s);if(!m.length)return cap;s=m[r()*m.length|0][0];if(s[0]===OUT)return c+1;}return cap;}
function fill(r,gaps){const kind=[0],s=[1];let full=mask[0][1];const size=()=>{let c=0;for(let m=room&~full;m;m&=m-1)c++;return c;};
  for(let t=0;t<400&&size()>gaps;t++){const k=1+(r()*(shapes.length-1)|0),p=r()*W*H|0,m=mask[k][p];if(m&&!(m&full)&&shapes[k].length<=size()-gaps){kind.push(k);s.push(p);full|=m;}}
  return size()===gaps&&kind.length<=8?[kind,s]:null;}
const turn=c=>{const t=c.map(([x,y])=>[y,-x]),a=Math.min(...t.map(q=>q[0])),b=Math.min(...t.map(q=>q[1]));return t.map(([x,y])=>[x-a,y-b]).sort((p,q)=>p[1]-q[1]||p[0]-q[0]);};
const turns=shapes.map(c=>{const o=new Map();let t=c;for(let i=0;i<4;i++){t=turn(t);const n=shapes.findIndex(u=>JSON.stringify(u)===JSON.stringify(t));if(n>=0)o.set(n,1);}return[...o.keys()];});
// Pieces may be turned outside. A piece lying across the opening never gets in, so those turns count as misfits and are left out.
function packings(kind){const found=new Map();(function put(i,full,k,s){if(i===kind.length){const q=key(k,s);if(!found.has(q))found.set(q,[k,s]);return;}
    for(const t of i?turns[kind[i]]:[0])for(let p=0;p<W*H;p++){if(!i&&p!==1||i>1&&kind[i]===kind[i-1]&&t*99+p<k[i-1]*99+s[i-1])continue;const m=mask[t][p];if(m&&!(m&full))put(i+1,full|m,[...k,t],[...s,p]);}})(0,0,[],[]);
  // The opening decides which of them can be made. All are counted, an even sample of 200 is tested.
  const list=[...found.values()],n=Math.min(200,list.length);let built=0;
  for(let i=0;i<n;i++)if(solve(...list[i*list.length/n|0],20000,t=>t.every(p=>p===OUT)).depth>0)built++;return{fits:list.length,tested:n,built};}
const show=(kind,s)=>{const g=[...Array(H)].map((_,y)=>[...hold[y]].map(c=>c==="#"?"_":" "));s.forEach((p,i)=>{if(p!==OUT)for(const[x,y]of shapes[kind[i]])g[y+(p/W|0)][x+p%W]="@ABCDEFGHI"[i];});return g.map(r=>r.join("")).join("\n");};
module.exports={packings,walk,mask,solve,show,moves,rng,shapes,W,H,OUT};
const airlock=[[0,4,11,2,1,2,1],[1,14,8,19,21,8,10]];
if(require.main===module&&process.argv[2]==="airlock"){const a=solve(...airlock);console.log(show(...airlock));console.log(a.depth+" slides, "+a.states+" positions");console.log(a.path.map(m=>"@ABCDEFGHI"[m[0]]+m[1]).join(" "));}
else if(require.main===module){const[seed,tries]=process.argv.slice(2).map(Number),r=rng(seed);let best=null,made=0,open=0,hist={};
  for(let t=0;t<tries;t++){const f=fill(r,+(process.env.GAPS||3));if(!f)continue;made++;const a=solve(...f);if(a.depth<1)continue;open++;hist[a.depth]=(hist[a.depth]||0)+1;if(!best||a.depth>best[1].depth)best=[f,a];}
  const[[k,s],a]=best,rr=rng(7),w=Array.from({length:101},()=>walk(k,s,rr,20000)).sort((x,y)=>x-y);
  const all=solve(k,s,150000,t=>t.every(p=>p===OUT));
  console.log(show(k,s));console.log(JSON.stringify({made,open,pieces:k.length,depth:a.depth,states:a.states,empty:all.depth,outsBefore:a.path.filter(m=>m[1]==="out").length-1,choices:+(a.path.reduce((c,m,i)=>c+moves(k,i?a.path[i-1][2]:s).length,0)/a.depth).toFixed(1),randomMedian:w[50],kind:k,s}),JSON.stringify(hist));
  if(process.env.FITS)console.log(JSON.stringify(packings(k)));
  console.log(a.path.map(m=>"@ABCDEFGHI"[m[0]]+m[1]).join(" "));}
