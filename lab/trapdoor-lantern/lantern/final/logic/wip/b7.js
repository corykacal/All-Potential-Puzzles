"use strict";
// Engine 7: solve backward from the exit, so one pass values every start on a piece of hardware.
const G=require("./g2.js");const {S,P6,P3,MUL,DIG,HOT,OFF,BD,UP,DN,allowed,wall,walls,rng,pop,offs,adj,adjAt,node,slot}=G;const CAP=G.CAP;
const B=[0,1,2,3].map(()=>new Uint8Array(CAP)),LB=[0,1,2,3].map(()=>new Uint16Array(CAP)),M=[0,1,2,3].map(()=>new Uint8Array(6));
const B3=[0,1,2,3,4,5].map(()=>new Uint8Array(CAP)),L3=[0,1,2,3,4,5].map(()=>new Uint16Array(CAP)),M3=[0,1,2,3,4,5].map(()=>new Uint8Array(6));
const ST={};
function seed3(o){const n=G.size,D=B3[o],L=L3[o],m=M3[o];m.fill(255);D.fill(255,0,n);let c=0;for(let k=0;k<n;k++)if(offs[k*4+3]===o){D[k]=0;L[c++]=k;}
  for(let h=0;h<c;h++){const u=L[h],t=D[u]+1,z=adjAt[u+1];for(let e=adjAt[u];e<z;e++){const v=adj[e];if(D[v]===255){D[v]=t;L[c++]=v;}}}
  if(c)for(let h=0;h<n;h++){const u=L[h],q=offs[u*4+2];if(m[q]===255)m[q]=D[u];}return c>0;}
// B[f] from B[f+1] through alignment f at offset o (src arrays passed for f=2)
function flow(f,o,src,Ls){const n=G.size,D=B[f],L=LB[f];D.fill(255,0,n);let c=0,h=0,p=0,t=0;
  while(offs[Ls[p]*4+f]!==o)p++; t=src[Ls[p]];
  for(;;t++){
    for(;p<n&&src[Ls[p]]===t;p++){const a=Ls[p];if(offs[a*4+f]!==o)continue;if(D[a]===255){D[a]=t;L[c++]=a;}
      const s=node[a],bc=s%27,wc=(s-bc)/27;
      for(let i=f;i<=f+1;i++){const w=DIG[wc*4+i],x=allowed[i*27+bc]*6+w,u=UP[x],v=DN[x];if(!u||!v)continue;const mul=MUL[i];let lo=0,hi=0;
        for(let k=1;k<=v;k++)if(src[slot[s+((w-k+6)%6-w)*mul]-1]===t-1){lo=1;break;}
        for(let k=1;k<=u;k++)if(src[slot[s+((w+k)%6-w)*mul]-1]===t-1){hi=1;break;}
        if(lo)for(let k=1;k<=u;k++){const y=slot[s+((w+k)%6-w)*mul]-1;if(D[y]===255){D[y]=t;L[c++]=y;}}
        if(hi)for(let k=1;k<=v;k++){const y=slot[s+((w-k+6)%6-w)*mul]-1;if(D[y]===255){D[y]=t;L[c++]=y;}}}}
    while(h<c&&D[L[h]]<t){const u=L[h++],z=adjAt[u+1];for(let e=adjAt[u];e<z;e++){const y=adj[e];if(D[y]===255){D[y]=t;L[c++]=y;}}}
    if(c===n)break;}
  if(f){const m=M[f];m.fill(255);for(let q=0;q<n;q++){const u=L[q],k=offs[u*4+f-1];if(m[k]===255)m[k]=D[u];}}}
// separation table: near[f][o] = offsets of alignment f+1 within r-1 moves of alignment f at o
const N0=new Int32Array(CAP),N1=new Int32Array(CAP),near=[0,1,2].map(()=>new Uint8Array(6));
function nearTable(r){const n=G.size;let A=N0,C=N1;for(let k=0;k<n;k++)A[k]=1<<offs[k*4+1]|64<<offs[k*4+2]|4096<<offs[k*4+3];
  for(let d=1;d<r;d++){for(let k=0;k<n;k++){let m=A[k];for(let e=adjAt[k],z=adjAt[k+1];e<z;e++)m|=A[adj[e]];C[k]=m;}const x=A;A=C;C=x;}
  for(let f=0;f<3;f++)near[f].fill(0);for(let k=0;k<n;k++){const m=A[k];near[0][offs[k*4]]|=m&63;near[1][offs[k*4+1]]|=m>>6&63;near[2][offs[k*4+2]]|=m>>12;}}
// forward pass over all optimal solutions from start k0 with chain ch. Returns floors range, ways, canonical path (fewest clicks)
const F4=4*CAP,cl=new Uint16Array(F4),pa=new Int32Array(F4),lo=new Uint8Array(F4),hi=new Uint8Array(F4),wy=new Float64Array(F4),seen=new Uint8Array(F4),qu=new Int32Array(F4);
function leaf(k0,ch){const R0=B[0][k0];let n=0,h=0;qu[n++]=k0;seen[k0]=1;cl[k0]=0;pa[k0]=-1;lo[k0]=hi[k0]=0;wy[k0]=1;const mn=[99,99,99,99],mx=[0,0,0,0];let gc=1e9,gu=-1,gs=0,ways=0;
  for(;h<n;h++){const u=qu[h],f=(u/CAP)|0,k=u-f*CAP,R=B[f][k],t1=R0-R+1,s=node[k],bc=s%27,wc=(s-bc)/27,hw=HOT[wc],c0=cl[u],a=lo[u],z=hi[u],w0=wy[u],Bf=B[f];
    const put=(v,nf,kk)=>{const id=nf*CAP+v;let x0=a,x1=z;if(nf!==f){if(t1-z<mn[f])mn[f]=t1-z;if(t1-a>mx[f])mx[f]=t1-a;for(let q=f+1;q<nf;q++)mn[q]=0;x0=x1=t1;}
      if(!seen[id]){seen[id]=1;qu[n++]=id;cl[id]=c0+kk;pa[id]=u;lo[id]=x0;hi[id]=x1;wy[id]=w0;}else{wy[id]+=w0;if(c0+kk<cl[id]){cl[id]=c0+kk;pa[id]=u;}if(x0<lo[id])lo[id]=x0;if(x1>hi[id])hi[id]=x1;}};
    for(let i=0;i<4;i++){const w=DIG[wc*4+i],x=allowed[i*27+bc]*6+w,mul=MUL[i],live=i===f||i===f+1;
      for(let dir=1;dir>=-1;dir-=2){const run=UP[x]===5?(live?11:5):dir>0?UP[x]:DN[x];let ff=f;for(let q=1;q<=run;q++){const w2=(w+dir*q+12)%6,s2=s+(w2-w)*mul;const v=slot[s2]-1;
          if(live){while(ff<4&&offs[v*4+ff]===ch[ff])ff++;if(ff===4){if(R===1){ways+=w0;if(t1-z<mn[f])mn[f]=t1-z;if(t1-a>mx[f])mx[f]=t1-a;for(let y=f+1;y<4;y++)mn[y]=0;if(c0+q<gc){gc=c0+q;gu=u;gs=s2;}}break;}}
          if(B[ff][v]===R-1&&(ff>f||q<6))put(v,ff,q);}}}
    for(let j=0;j<3;j++){const b=BD[bc*3+j],p=P3[j];for(let b2=b+1,c=bc+p;b2<3&&!(hw&~wall[c]);b2++,c+=p){const v=slot[s+c-bc]-1;if(Bf[v]===R-1)put(v,f,b2-b);}for(let b2=b-1,c=bc-p;b2>=0&&!(hw&~wall[c]);b2--,c-=p){const v=slot[s+c-bc]-1;if(Bf[v]===R-1)put(v,f,b-b2);}}}
  const path=[[gs,4]];for(let u=gu;u>=0;u=pa[u]){const f=(u/CAP)|0;path.push([node[u-f*CAP],f]);}path.reverse();for(let q=0;q<n;q++)seen[qu[q]]=0;
  return {H:R0,mn,mx,clicks:gc,ways,path};}
const over=(x,m)=>x>m?x-m:0;
function texture(p){ // p: list of [state, floor]
  const m=p.length-1,share=[0,0,0,0,0,0,0];let one=0,retr=0,shut=0,rev=0,forced=0,run=0,opts=0,prev=-1,pf=0;const from=[-1,-1,-1,-1,-1,-1,-1],edges=[];
  for(let q=0;q<m;q++){const s=p[q][0],t=p[q+1][0],f=p[q][1];const bs=s%27,ws=(s-bs)/27,bt=t%27,wt=(t-bt)/27;let part=-1,a=0,b=0;
    if(bs!==bt){for(let j=0;j<3;j++)if(BD[bs*3+j]!==BD[bt*3+j]){part=4+j;a=BD[bs*3+j];b=BD[bt*3+j];}}else for(let i=0;i<4;i++)if(DIG[ws*4+i]!==DIG[wt*4+i]){part=i;a=DIG[ws*4+i];b=DIG[wt*4+i];}
    if(part<0){part=prev;} // a full turn back to the same pose cannot be optimal
    share[part]++;const k=Math.abs(a-b);if(k===1||(part<4&&k===5))one++;const e=s<t?s*S+t:t*S+s;if(edges.includes(e))retr++;edges.push(e);if(from[part]===b)shut++;from[part]=a;if(part===prev)rev++;
    let n=0;const hw=HOT[ws];for(let i=0;i<4;i++){if(i===prev&&pf===f)continue;const x=allowed[i*27+bs]*6+DIG[ws*4+i];if(UP[x]+DN[x])n++;}
    for(let j=0;j<3;j++){if(4+j===prev&&pf===f)continue;const y=BD[bs*3+j];if(y<2&&!(hw&~wall[bs+P3[j]])||y>0&&!(hw&~wall[bs-P3[j]]))n++;}
    opts+=n;run=n<2?run+1:0;if(run>forced)forced=run;prev=part;pf=f;}
  return {share,one,retr,shut,rev,forced,opts:opts/m};}
module.exports={B,LB,M,B3,L3,M3,seed3,flow,nearTable,near,leaf,texture,over};
