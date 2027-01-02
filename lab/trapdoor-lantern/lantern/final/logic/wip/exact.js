"use strict";
// Exact hand BFS over (config, floor) with forced drops, ties broken by total clicks, plus play-texture numbers.
const F=require("./fast.js");const {S,P6,P3,WD,BD,HOT,UP,DN,Wm,Wall}=F;
const TOT=4*S,Dd=new Uint8Array(TOT).fill(255),C=new Uint16Array(TOT),par=new Int32Array(TOT),Q=new Int32Array(TOT);let Qn=0;
function solve(h,mk){ // mk: pocket[4], exit
  F.setWalls(h);for(let k=0;k<Qn;k++)Dd[Q[k]]=255;Qn=0;
  if(F.HOT[0]&~Wall[0])return null;
  const pk=[...mk.pocket,mk.exit];
  const settle=(f,wc)=>{while(f<4){const a=(pk[f]+WD[wc*4+f])%6,b=f<3?(pk[f+1]+WD[wc*4+f+1])%6:pk[4];if(a!==b)break;f++;}return f;};
  if(settle(0,0))return null;
  let best=255,goals=[];Dd[0]=0;C[0]=0;par[0]=-1;Q[Qn++]=0;
  for(let q=0;q<Qn;q++){const u=Q[q],t=Dd[u]+1;const f=(u/S)|0,s=u-f*S,bc=s%27,wc=(s-bc)/27;
    if(t>best)break; // finish level best-1
    const visit=(s2,f2,k,p,dir)=>{if(f2===4){if(best===255)best=t;if(t===best)goals.push([u,s2,C[u]+k,p,dir]);return;}
      const v=f2*S+s2;if(Dd[v]===255){Dd[v]=t;C[v]=C[u]+k;par[v]=u;Q[Qn++]=v;}else if(Dd[v]===t&&C[u]+k<C[v]){C[v]=C[u]+k;par[v]=u;}};
    for(let i=0;i<4;i++){const w=WD[wc*4+i],ix=Wm[i*27+bc]*6+w;
      for(let dir=1;dir>=-1;dir-=2){const run=dir>0?UP[ix]:DN[ix];let ff=f;for(let k=1;k<=run;k++){const w2=(w+dir*k+12)%6,wc2=wc+(w2-w)*P6[i];ff=settle(ff,wc2);visit(wc2*27+bc,ff,k,i,dir);if(ff===4)break;}}}
    for(let j=0;j<3;j++){const b=BD[bc*3+j];for(let dir=1;dir>=-1;dir-=2)for(let b2=b+dir,c=bc+dir*P3[j],k=1;b2>=0&&b2<3;b2+=dir,c+=dir*P3[j],k++){if(HOT[wc]&~Wall[c])break;visit(wc*27+c,f,k,4+j,dir);}}
  }
  if(best===255)return {hands:-1,size:Qn};
  goals.sort((a,b)=>a[2]-b[2]);const g=goals[0];
  const states=[];for(let v=g[0];v>=0;v=par[v])states.push(v);states.reverse();
  const dec=v=>{const f=(v/S)|0,s=v-f*S,bc=s%27,wc=(s-bc)/27;return [WD[wc*4],WD[wc*4+1],WD[wc*4+2],WD[wc*4+3],BD[bc*3],BD[bc*3+1],BD[bc*3+2],f];};
  const path=states.map(dec);const e=dec(g[1]);e[7]=4;path.push(e);
  return {hands:best,travel:g[2],path,seen:Qn};
}
// number of optimal solutions & range of moves per floor over all of them
function spread(h,mk){ // assumes solve() just ran for same h,mk
  const pk=[...mk.pocket,mk.exit];
  const settle=(f,wc)=>{while(f<4){const a=(pk[f]+WD[wc*4+f])%6,b=f<3?(pk[f+1]+WD[wc*4+f+1])%6:pk[4];if(a!==b)break;f++;}return f;};
  // backward set of states on optimal paths
  const nbr=(u,cb)=>{const f=(u/S)|0,s=u-f*S,bc=s%27,wc=(s-bc)/27;
    for(let i=0;i<4;i++){const w=WD[wc*4+i],ix=Wm[i*27+bc]*6+w;for(let dir=1;dir>=-1;dir-=2){const run=dir>0?UP[ix]:DN[ix];let ff=f;for(let k=1;k<=run;k++){const w2=(w+dir*k+12)%6,wc2=wc+(w2-w)*P6[i];ff=settle(ff,wc2);cb(wc2*27+bc,ff);if(ff===4)break;}}}
    for(let j=0;j<3;j++){const b=BD[bc*3+j];for(let dir=1;dir>=-1;dir-=2)for(let b2=b+dir,c=bc+dir*P3[j];b2>=0&&b2<3;b2+=dir,c+=dir*P3[j]){if(HOT[wc]&~Wall[c])break;cb(wc*27+c,f);}}};
  let best=255;const good=new Map();
  // levels
  const lv=[];for(let q=0;q<Qn;q++){const d=Dd[Q[q]];(lv[d]||(lv[d]=[])).push(Q[q]);}
  for(let d=0;d<lv.length&&best===255;d++)for(const u of lv[d])nbr(u,(s,f)=>{if(f===4)best=Math.min(best,d+1);});
  for(let d=best-1;d>=0;d--)for(const u of lv[d]){let ways=0;const seen=new Set();nbr(u,(s,f)=>{if(f===4){if(d===best-1&&!seen.has(-1)){seen.add(-1);ways++;}}else{const v=f*S+s;if(Dd[v]===d+1&&good.has(v)&&!seen.has(v)){seen.add(v);ways+=good.get(v);}}});if(ways)good.set(u,ways);}
  // forward: for each good state range of arrival times at its floor
  const lo=new Map([[0,0]]),hi=new Map([[0,0]]),mn=[99,99,99,99],mx=[0,0,0,0];
  const note=(f,x0,x1,t)=>{};
  for(let d=0;d<best;d++)for(const u of lv[d]){if(!good.has(u))continue;const f=(u/S)|0,a=lo.get(u),b=hi.get(u);
    nbr(u,(s,g)=>{const v=g*S+s;if(g<4&&!(Dd[v]===d+1&&good.has(v)))return;if(g===4&&d!==best-1)return;
      if(g===f){lo.set(v,Math.min(lo.has(v)?lo.get(v):999,a));hi.set(v,Math.max(hi.has(v)?hi.get(v):-1,b));}
      else{mn[f]=Math.min(mn[f],d+1-b);mx[f]=Math.max(mx[f],d+1-a);for(let x=f+1;x<g;x++){mn[x]=0;}if(g<4){lo.set(v,Math.min(lo.has(v)?lo.get(v):999,d+1));hi.set(v,Math.max(hi.has(v)?hi.get(v):-1,d+1));}}});}
  return {ways:good.get(0),mn,mx};
}
function texture(h,path){ // path incl. final
  const mv=[];for(let i=1;i<path.length;i++){const a=path[i-1],b=path[i];let p=0;while(p<7&&a[p]===b[p])p++;mv.push(p);}
  const key=s=>s.slice(0,7).join("");const edges=new Set();let retr=0,shut=0,rev=0,duet=0,lo=0;const last=[];
  const per=[0,0,0,0];
  for(let i=0;i<mv.length;i++){const a=path[i],b=path[i+1],p=mv[i];per[a[7]]++;
    const e=[key(a),key(b)].sort().join("-");if(edges.has(e))retr++;edges.add(e);
    if(last[p]&&last[p][0]===b[p]&&last[p][1]===a[p])shut++;last[p]=[a[p],b[p]];
    if(i&&mv[i-1]===p)rev++;
    while(new Set(mv.slice(lo,i+1)).size>2)lo++;duet=Math.max(duet,i-lo+1);}
  // options: number of parts that can move (other than the one just moved)
  let run=0,forced=0,opt=[];
  for(let i=0;i<mv.length;i++){const s=path[i];let n=0;const wc=s[0]+6*s[1]+36*s[2]+216*s[3],bc=s[4]+3*s[5]+9*s[6];
    for(let p=0;p<7;p++){if(i&&p===mv[i-1]&&path[i][7]===path[i-1][7])continue;let ok=0;if(p<4){const ix=Wm[p*27+bc]*6+s[p];ok=UP[ix]+DN[ix]>0;}else{const b=s[p];if(b<2&&!(HOT[wc]&~Wall[bc+P3[p-4]]))ok=1;if(b>0&&!(HOT[wc]&~Wall[bc-P3[p-4]]))ok=1;}n+=ok?1:0;}
    opt.push(n);run=n<2?run+1:0;forced=Math.max(forced,run);}
  return {per,retr,shut,rev,duet,forced,opt,share:[0,1,2,3,4,5,6].map(p=>mv.filter(x=>x===p).length),mv};
}
const markers=(d)=>{const pocket=[0];for(let f=0;f<3;f++)pocket.push((pocket[f]+d[f])%6);return {pocket,exit:(pocket[3]+d[3])%6};};
module.exports={solve,spread,texture,markers};
