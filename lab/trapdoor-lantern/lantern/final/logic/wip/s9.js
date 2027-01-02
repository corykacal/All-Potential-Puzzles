"use strict";
const G=require("./g2.js"),E=require("./g4.js"),E7=require("./b7.js"),S2=require("./s2.js"),DL=require("./del.js"),R=require("./rich.js"),S5=require("./s5.js"),X=require("./strict.js");const {rng,offs,node}=G,{rand,mutate}=S2,{B,LB,M,B3,L3,M3,over}=E7;
const TOOTH=[0,1,2,4,3,5,6];
let HOLE=0; // 12-bit mask of crossings that must stay empty in this round
function holes(r,ri,lo,hi){for(;;){let m=0;const n=lo+ri(hi-lo+1);while(G.pop(m)<n)m|=1<<ri(12);let ok=1;for(let i=0;i<4;i++)if(G.pop(m>>(3*i)&7)>1)ok=0;for(let j=0;j<3;j++)if(G.pop(m>>j&0o1111)>2)ok=0;if(ok)return m;}}
function cut(h){for(let i=0;i<4;i++)for(let j=0;j<3;j++)if(HOLE>>(3*i+j)&1)h.teeth[i][j]=0;return h;}
function mut(h,r,ri){const B={solid:h.solid.slice(),teeth:h.teeth.map(t=>t.slice())};for(let c=1+ri(2);c--;){const i=ri(4),x=r();
  if(x<.3){const g=B.solid[i]^1<<ri(6),n=G.pop(g);if(n>=1&&n<=5)B.solid[i]=g;}
  else if(x<.42){const g=B.solid[i],k=1+ri(5);B.solid[i]=(g<<k|g>>6-k)&63;}
  else B.teeth[i][ri(3)]=TOOTH[ri(7)];}S2.fix(B);return cut(B);}
const SPEC=[
 {n:"Easy",lo:8,hi:10,a:2,b:4,cap:400,r:2,use:0,retr:.1,rev:2,forced:2,shut:.4,one:.7,opts:2},
 {n:"Medium",lo:13,hi:16,a:2,b:6,cap:300,r:2,use:1,retr:.1,rev:1,forced:2,shut:.4,one:.6,opts:2},
 {n:"Hard",lo:20,hi:24,a:3,b:9,cap:300,r:3,use:1,retr:.1,rev:1,forced:2,shut:.4,one:.6,opts:2},
 {n:"Expert",lo:28,hi:34,a:4,b:12,cap:300,r:3,use:2,retr:.1,rev:1,forced:2,shut:.4,one:.6,opts:2}];
const ST={ev:0,leaf:0,prune:0,hit:0};
function grade(L,x,sp,late){const H=L.H;let c=4*over(sp.lo,H)+4*over(H,sp.hi);const cap=Math.floor(.4*H);for(let f=0;f<4;f++)c+=2*over(sp.a,L.mn[f])+1.5*over(L.mx[f],cap);
  for(let q=0;q<7;q++)c+=over(sp.use,x.share[q]);c+=12*over(x.retr/H,sp.retr)+over(x.rev,sp.rev)+6*over(x.shut/H,sp.shut)+5*over(x.one/H,sp.one);if(late)c+=.6*over(x.forced,sp.forced)+over(sp.opts,x.opts);return c;}
const ch=[0,0,0,0],TB=[0,1,2,3].map(()=>new Uint8Array(6));let SP,W,BE,best,LIM,leaves;
const miss=x=>x<SP.a?2*(SP.a-x):x>SP.b?(x-SP.b):0;
function level(f,base,c0){ // B[f+1] is ready and alignment f+1 chosen; pick alignment f. base = moves left on arrival at floor f+1
  const m=TB[f];m.set(f===2?M3[ch[3]]:M[f+1]);let tried=0;
  for(let q=0;q<BE[f];q++){let bo=-1,bv=1e9,bm=0;for(let o=f?0:1;o<6;o++){if(tried>>o&1||m[o]===255)continue;const n=m[o]-base,ms=miss(n)+(E7.near[f][o]>>ch[f+1]&1?3:0),v=ms+.01*Math.abs(n-W[f+1]);if(v<bv){bv=v;bo=o;bm=ms;}}
    if(bo<0||(c0+bm>0&&20+c0+bm>=best.c))return;tried|=1<<bo;ch[f]=bo;const nb=m[bo];
    if(f===2)E7.flow(2,bo,B3[ch[3]],L3[ch[3]]);else E7.flow(f,bo,B[f+1],LB[f+1]);
    if(f)level(f-1,nb,c0+bm);else starts(nb,c0+bm);if(best.c<=0)return;}}
function starts(base,c0){const n=G.size,B0=B[0];for(let k=0;k<n;k++){if(node[k]%27)continue;const T=B0[k];if(offs[k*4]===ch[0])continue;const c1=c0+miss(T-base)+over(SP.lo,T)+over(T,SP.hi);
    if(c1>0){if(20+c1<best.c)best={c:20+c1,start:node[k],ch:ch.slice()};continue;}
    if(leaves<=0)continue;leaves--;ST.leaf++;B[3].set(B3[ch[3]].subarray(0,n));const L=E7.leaf(k,ch),x=E7.texture(L.path),c=Math.min(19,grade(L,x,SP,0)+(SP.avoid?.75*X.novelty(L.path,SP.avoid,SP.ms||4):0));if(c<best.c)best={c,start:node[k],ch:ch.slice(),L,x,mn:L.mn};if(c===0)return;}}
function evaluate(h,sp,want,beam,lim,maxLeaf){ST.ev++;if(!G.walls(h)||!G.build(sp.cap))return null;E7.nearTable(sp.r);SP=sp;W=want;BE=beam;best={c:lim+1e-9};const b0=best;leaves=maxLeaf;
  // rank exit offsets by the best partner above them
  const q=[];for(let o=0;o<6;o++){if(!E7.seed3(o))continue;let v=99;for(let p=0;p<6;p++){const n=M3[o][p];if(n===255)continue;const ms=miss(n)+(E7.near[2][p]>>o&1?3:0)+.01*Math.abs(n-W[3]);if(ms<v)v=ms;}q.push([v,o]);}
  q.sort((a,b)=>a[0]-b[0]);for(let k=0;k<Math.min(beam[3],q.length);k++){ch[3]=q[k][1];level(2,0,0);if(best.c<=0)break;}
  return best===b0?null:best;}
function wish(sp,ri){const want=[0,0,0,0];for(let q=0;q<60;q++){const tot=sp.lo+ri(sp.hi-sp.lo+1),m=Math.floor(.4*tot);let left=tot;for(let f=0;f<3;f++){want[f]=sp.a+ri(m-sp.a+1);left-=want[f];}want[3]=left;if(left>=sp.a&&left<=m)break;}return want;}
// exact grade after pruning
function final(h,d,sp,ri){ST.prune++;const H=E.exact(h,d);return S5.full(h,d,sp,ri);}
function search(seed,lv,o){const sp={...SPEC[lv],...(o.sp||{})},r=rng(seed*7919+lv),ri=n=>Math.floor(r()*n);let used=0,top=null,rest=0;
  while(used<o.budget){rest++;let A=null,a={c:98};const want=wish(sp,ri);HOLE=o.h1?holes(r,ri,o.h0,o.h1):0;
    for(let st=0;st<o.stale&&used<o.budget;st++){used++;const B=a.c>=98?cut(rand(ri)):mut(A,r,ri),lim=a.c+(a.c>=20?o.heat1:o.heat2)*r()*r(),b=evaluate(B,sp,want,o.beam,lim,o.leaves);if(!b)continue;
      if(b.c<a.c)st=0;if(b.c<ST.low){ST.low=b.c;ST.L=b.L&&{H:b.L.H,mn:b.L.mn.join(),mx:b.L.mx.join(),x:b.x};}if(b.start){A=R.rebase(B,b.start);const wc=(b.start/27)|0,g=i=>G.DIG[wc*4+i];b.ch=b.ch.map((o,f)=>((f<3?o-g(f)+g(f+1):o-g(3))+12)%6);}else A=B;a=b;
      if(a.c<=0){ST.hit++;const y=final(A,a.ch,sp,ri);if(!top||y.c<top.c)top=y;if(y.c===0)return {...top,used,rest};A=y.h;a={c:Math.max(.01,y.c),ch:a.ch};}}}
  return {...top,used,rest};}
module.exports={SPEC,search,ST,evaluate};
if(require.main===module){const [lv,from,to,budget,stale,heat1,heat2,leaves]=process.argv.slice(2).map(Number),beam=(process.argv[10]||"1112").split("").map(Number),h0=+process.argv[11],h1=+process.argv[12],quiet=process.argv[13];let ok=0,tt=0;const all=[];
 for(let s=from;s<=to;s++){for(const k in ST)ST[k]=0;ST.low=99;const t=process.hrtime.bigint(),z=search(s,lv,{budget,stale,heat1,heat2,leaves,beam,h0,h1}),ms=Number(process.hrtime.bigint()-t)/1e6;tt+=ms;all.push(ms);if(!z.h){if(!quiet)console.log("s"+s,"NONE",ms.toFixed(0),JSON.stringify(ST));continue;}if(z.c===0)ok++;
  if(!quiet)console.log("s"+s,"cost",z.c.toFixed(2),"hands",z.H,"clicks",z.clicks,"floors",z.R.mn.map((a,i)=>a+"-"+z.R.mx[i]).join(" "),"sep",z.sep,"| retr",z.x.retr,"rev",z.x.rev,"forced",z.x.forced,"shut",z.x.shut,"one",z.x.one,"opts",z.x.opts.toFixed(1),"share",z.x.share.join(","),"|",ms.toFixed(0)+"ms","rest",z.rest,JSON.stringify(ST));}
 all.sort((a,b)=>a-b);console.log(SPEC[lv].n,process.argv.slice(5,13).join(" "),"ok",ok,"of",to-from+1,"mean",(tt/(to-from+1)).toFixed(0),"median",all[all.length>>1].toFixed(0),"max",all.at(-1).toFixed(0));}
