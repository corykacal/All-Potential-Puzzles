"use strict";
// Prototype 4: tier 1 (staged) -> prune -> tier 2 (exact, all optimal solutions, texture) annealing.
const G=require("./g2.js");const {S,P6,P3,MUL,DIG,HOT,OFF,BD,UP,DN,allowed,wall,walls,rng,pop,T,offs,adj,adjAt}=G;
const TOOTH=[0,1,2,4,3,5,6];
const ST={t1:0,ex:0,prunes:0,judge2:0};
const clone=h=>({solid:h.solid.slice(),teeth:h.teeth.map(t=>t.slice())});
// ---------- exact search over floor*S+state -------------
const DX=new Uint8Array(4*S).fill(255),CX=new Uint16Array(4*S),PX=new Int32Array(4*S),QX=new Int32Array(4*S);let qn=0;
const WIN=4*S; // code for "out"
const pk=new Int32Array(5);
function mark(d){pk[0]=0;for(let f=0;f<3;f++)pk[f+1]=(pk[f]+d[f])%6;pk[4]=(pk[3]+d[3])%6;}
// need[f] = offset that aligns floor f with the next
const need=new Uint8Array(4);
function settle(f,wc){while(f<4&&OFF[wc*4+f]===need[f])f++;return f;}
// run exact BFS; stop as soon as goal level is complete; limit: give up when dist>=limit not reached
function exact(h,d,limit=254){ST.ex++;for(let f=0;f<4;f++)need[f]=d[f];for(let k=0;k<qn;k++)DX[QX[k]]=255;qn=0;
  if(!walls(h)||settle(0,0))return -1;DX[0]=0;CX[0]=0;PX[0]=-1;QX[qn++]=0;let best=255,bestC=1e9,bestU=-1,bestS=0;
  for(let q=0;q<qn;q++){const u=QX[q],t=DX[u]+1;if(t>best||t>limit)break;const f=(u/S)|0,s=u-f*S,bc=s%27,wc=(s-bc)/27,c0=CX[u],hw=HOT[wc];
    for(let i=0;i<4;i++){const w=DIG[wc*4+i],ix=allowed[i*27+bc]*6+w,mv=(i===f||i===f+1);
      for(let dir=1;dir>=-1;dir-=2){const run=dir>0?UP[ix]:DN[ix];let ff=f;
        for(let k=1;k<=run;k++){const w2=(w+dir*k+12)%6,wc2=wc+(w2-w)*P6[i];if(ff>=i-1&&ff<=i)ff=settle(ff,wc2);
          if(ff===4){if(t<best||c0+k<bestC){best=t;bestC=c0+k;bestU=u;bestS=wc2*27+bc;}break;}
          const v=ff*S+wc2*27+bc;if(DX[v]===255){DX[v]=t;CX[v]=c0+k;PX[v]=u;QX[qn++]=v;}else if(DX[v]===t&&c0+k<CX[v]){CX[v]=c0+k;PX[v]=u;}}}}
    for(let j=0;j<3;j++){const b=BD[bc*3+j],p=P3[j];
      for(let b2=b+1,c=bc+p;b2<3&&!(hw&~wall[c]);b2++,c+=p){const v=u+c-bc,k=b2-b;if(DX[v]===255){DX[v]=t;CX[v]=c0+k;PX[v]=u;QX[qn++]=v;}else if(DX[v]===t&&c0+k<CX[v]){CX[v]=c0+k;PX[v]=u;}}
      for(let b2=b-1,c=bc-p;b2>=0&&!(hw&~wall[c]);b2--,c-=p){const v=u+c-bc,k=b-b2;if(DX[v]===255){DX[v]=t;CX[v]=c0+k;PX[v]=u;QX[qn++]=v;}else if(DX[v]===t&&c0+k<CX[v]){CX[v]=c0+k;PX[v]=u;}}}}
  exact.u=bestU;exact.s=bestS;exact.clicks=bestC;return best===255?-1:best;}
const dec=(s,f)=>{const bc=s%27,wc=(s-bc)/27;return [DIG[wc*4],DIG[wc*4+1],DIG[wc*4+2],DIG[wc*4+3],BD[bc*3],BD[bc*3+1],BD[bc*3+2],f];};
function path(){const o=[dec(exact.s,4)];for(let u=exact.u;u>=0;u=PX[u]){const f=(u/S)|0;o.push(dec(u-f*S,f));}return o.reverse();}
// all optimal solutions: range of moves per floor. Uses DX left by exact().
const lo=new Uint8Array(4*S),hi=new Uint8Array(4*S);
function each(u,cb){const f=(u/S)|0,s=u-f*S,bc=s%27,wc=(s-bc)/27,hw=HOT[wc];
  for(let i=0;i<4;i++){const w=DIG[wc*4+i],ix=allowed[i*27+bc]*6+w;for(let dir=1;dir>=-1;dir-=2){const run=dir>0?UP[ix]:DN[ix];let ff=f;
    for(let k=1;k<=run;k++){const w2=(w+dir*k+12)%6,wc2=wc+(w2-w)*P6[i];ff=settle(ff,wc2);if(ff===4){cb(WIN);break;}cb(ff*S+wc2*27+bc);}}}
  for(let j=0;j<3;j++){const b=BD[bc*3+j],p=P3[j];for(let b2=b+1,c=bc+p;b2<3&&!(hw&~wall[c]);b2++,c+=p)cb(u+c-bc);for(let b2=b-1,c=bc-p;b2>=0&&!(hw&~wall[c]);b2--,c-=p)cb(u+c-bc);}}
const good=new Uint8Array(4*S);
function floorRange(H){let end=qn;while(end>0&&DX[QX[end-1]]>=H)end--;let t,ok;
  const b=v=>{if(v===WIN){if(t===H-1)ok=1;}else if(DX[v]===t+1&&good[v])ok=1;};
  for(let q=end-1;q>=0;q--){const u=QX[q];t=DX[u];ok=0;each(u,b);good[u]=ok;}
  const mn=[99,99,99,99],mx=[0,0,0,0];lo.fill;let f,a,z;lo[0]=hi[0]=0;
  // initialise lo/hi lazily
  for(let q=1;q<end;q++){lo[QX[q]]=255;hi[QX[q]]=0;}
  const g=v=>{if(v===WIN){if(t===H-1){mn[f]=Math.min(mn[f],H-z);mx[f]=Math.max(mx[f],H-a);for(let x=f+1;x<4;x++)mn[x]=0;}return;}
    if(DX[v]!==t+1||!good[v])return;const nf=(v/S)|0;if(nf===f){if(a<lo[v])lo[v]=a;if(z>hi[v])hi[v]=z;}else{mn[f]=Math.min(mn[f],t+1-z);mx[f]=Math.max(mx[f],t+1-a);for(let x=f+1;x<nf;x++)mn[x]=0;if(t+1<lo[v])lo[v]=t+1;if(t+1>hi[v])hi[v]=t+1;}};
  for(let q=0;q<end;q++){const u=QX[q];if(!good[u])continue;t=DX[u];f=(u/S)|0;a=lo[u];z=hi[u];each(u,g);}
  for(let q=0;q<end;q++)good[QX[q]]=0;
  return {mn,mx};}
function texture(p){const mv=[],per=[0,0,0,0],share=[0,0,0,0,0,0,0];let one=0,retr=0,shut=0,rev=0,duet=0,l0=0,forced=0,run=0,opts=0;const seen=new Set(),last=[];
  const key=s=>s[0]+6*(s[1]+6*(s[2]+6*(s[3]+6*(s[4]+3*(s[5]+3*s[6])))));
  for(let i=1;i<p.length;i++){const a=p[i-1],b=p[i];let q=0;while(a[q]===b[q])q++;mv.push(q);share[q]++;per[a[7]]++;const k=Math.abs(a[q]-b[q]);if(k===1||(q<4&&k===5))one++;
    const ka=key(a),kb=key(b),e=ka<kb?ka*1e5+kb:kb*1e5+ka;if(seen.has(e))retr++;seen.add(e);if(last[q]&&last[q][0]===b[q]&&last[q][1]===a[q])shut++;last[q]=[a[q],b[q]];
    if(i>1&&mv[i-2]===q)rev++;while(new Set(mv.slice(l0,i)).size>2)l0++;duet=Math.max(duet,i-l0);
    let n=0;const wc=a[0]+6*a[1]+36*a[2]+216*a[3],bc=a[4]+3*a[5]+9*a[6];
    for(let x=0;x<7;x++){if(i>1&&x===mv[i-2]&&p[i-2][7]===a[7])continue;if(x<4){const ix=allowed[x*27+bc]*6+a[x];if(UP[ix]+DN[ix])n++;}else{const pp=P3[x-4];if(a[x]<2&&!(HOT[wc]&~wall[bc+pp])||a[x]>0&&!(HOT[wc]&~wall[bc-pp]))n++;}}
    opts+=n;run=n<2?run+1:0;forced=Math.max(forced,run);}
  return {mv,per,share,one,retr,shut,rev,duet,forced,opts:opts/mv.length};}
// ---------- tier 1 -------------
let M0=new Int32Array(G.CAP),M1=new Int32Array(G.CAP);const near=[new Uint8Array(6),new Uint8Array(6),new Uint8Array(6)];
function nearTable(r){const n=G.size;let A=M0,B=M1;for(let k=0;k<n;k++)A[k]=1<<offs[k*4+1]|64<<offs[k*4+2]|4096<<offs[k*4+3];
  for(let d=1;d<r;d++){for(let k=0;k<n;k++){let m=A[k];for(let e=adjAt[k],z=adjAt[k+1];e<z;e++)m|=A[adj[e]];B[k]=m;}const x=A;A=B;B=x;}
  for(let f=0;f<3;f++)near[f].fill(0);for(let k=0;k<n;k++){const m=A[k];near[0][offs[k*4]]|=m&63;near[1][offs[k*4+1]]|=m>>6&63;near[2][offs[k*4+2]]|=m>>12;}}
function tier1(h,sp,beam){ST.t1++;if(!walls(h))return {c:99};if(!G.build(sp.cap))return {c:60};nearTable(sp.r);
  const mid=(sp.lo+sp.hi)/8;let best={c:98};const d=[0,0,0,0],inc=[0,0,0,0];
  const miss=x=>x<sp.a?2*(sp.a-x):x>sp.b?(x-sp.b):0;
  function go(f,t0,c0){const Tf=T[f].slice(),ban=f?near[f-1][d[f-1]]:1;
    if(f===3){for(let o=0;o<6;o++){const x=Tf[o];if(x===255)continue;const a=x-t0,c=c0+miss(a)+(ban>>o&1?3:0)+Math.max(0,sp.lo-x)+Math.max(0,x-sp.hi);if(c<best.c){d[3]=o;inc[3]=a;best={c,d:d.slice(),inc:inc.slice(),tot:x,size:G.size};}}return;}
    const q=[];for(let o=f?0:1;o<6;o++){const x=Tf[o];if(x===255)continue;const a=x-t0,m=miss(a)+(f&&ban>>o&1?3:0);q.push([m+.01*Math.abs(a-mid),o,x,m]);}
    q.sort((a,b)=>a[0]-b[0]);
    for(let k=0;k<Math.min(beam[f],q.length);k++){const [,o,x,m]=q[k];if(c0+m>=best.c)break;d[f]=o;inc[f]=x-t0;G.stage(f+1,o);go(f+1,x,c0+m);if(best.c===0)return;}}
  go(0,0,0);return best;}
// separation with fixed chain after pruning
function broken(h,d,sp){walls(h);if(!G.build(2400))return 3;nearTable(sp.r);let n=0;for(let f=0;f<3;f++)n+=near[f][d[f]]>>d[f+1]&1;return n;}
function prune(h,d,H,ri){ST.prunes++;const f=[];for(let i=0;i<4;i++){for(let j=0;j<3;j++)for(let b=0;b<3;b++)if(h.teeth[i][j]>>b&1)f.push([0,i,j,b]);for(let s=0;s<6;s++)if(h.solid[i]>>s&1)f.push([1,i,s]);}
  for(let k=f.length-1;k>0;k--){const q=ri(k+1);[f[k],f[q]]=[f[q],f[k]];}
  h=clone(h);let cut=0;for(const x of f){if(x[0]===0)h.teeth[x[1]][x[2]]^=1<<x[3];else h.solid[x[1]]^=1<<x[2];const e=exact(h,d,H-1);if(e>=0&&e<H){if(x[0]===0)h.teeth[x[1]][x[2]]^=1<<x[3];else h.solid[x[1]]^=1<<x[2];}else cut++;}
  return h;}
const over=(x,m)=>Math.max(0,x-m);
function tier2(h,d,sp){ST.judge2++;const H=exact(h,d);const p=path(),R=floorRange(H),x=texture(p);let c=0;
  const sep=broken(h,d,sp);c+=3*sep;c+=4*over(sp.lo,H)+4*over(H,sp.hi);
  for(let f=0;f<4;f++)c+=2*over(sp.a,R.mn[f])+1.5*over(R.mx[f],Math.floor(.4*H));
  for(let j=0;j<3;j++)if(!h.teeth.some(t=>t[j]))c+=3;for(let i=0;i<4;i++)if(!h.solid[i]||h.teeth[i].every(t=>!t))c+=3;
  for(let q=0;q<7;q++)c+=1*over(sp.use,x.share[q]);
  c+=12*over(x.retr/H,sp.retr)+1*over(x.rev,sp.rev)+.6*over(x.forced,sp.forced)+6*over(x.shut/H,sp.shut)+5*over(x.one/H,sp.one)+1*over(sp.opts,x.opts);
  return {c,H,R,x,d,sep,clicks:exact.clicks,p};}
module.exports={ST,clone,exact,path,floorRange,texture,tier1,broken,prune,tier2,nearTable,near,TOOTH,mark,pk};
