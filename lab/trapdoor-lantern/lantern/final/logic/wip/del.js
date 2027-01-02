"use strict";
// Faster deletion test: "does the exit come closer than H once this feature is gone?" with an upper bound on what remains.
const G=require("./g2.js"),E=require("./g4.js");const {S,P6,P3,MUL,DIG,HOT,OFF,BD,UP,DN,allowed,wall,walls,BADW,node,slot,offs,adj,adjAt}=G;
const CAP=G.CAP,BK=[0,1,2,3].map(()=>new Uint8Array(CAP)),QB=new Uint16Array(CAP);
// remaining-moves upper bound on the current compact graph (call after G.build on the intact hardware)
function remain(d){const n=G.size;for(let f=3;f>=0;f--){const B=BK[f],up=f<3?BK[f+1]:null;B.fill(255,0,n);let head=0,tail=0;
    // seeds: aligned states with value of next floor; bucketed by increasing value
    let maxv=0;if(up)for(let k=0;k<n;k++)if(offs[k*4+f]===d[f]&&up[k]>maxv&&up[k]<255)maxv=up[k];
    for(let t=0;;t++){let any=false;if(t<=maxv)for(let k=0;k<n;k++)if(offs[k*4+f]===d[f]&&B[k]===255&&(up?up[k]:0)===t){B[k]=t;QB[tail++]=k;}
      while(head<tail&&B[QB[head]]<t){const u=QB[head++];for(let e=adjAt[u],z=adjAt[u+1];e<z;e++){const v=adj[e];if(B[v]===255){B[v]=t;QB[tail++]=v;}}}
      if(head===tail&&t>=maxv)break;}}
  return BK[0][0];}
const DY=new Uint8Array(4*S).fill(255),QY=new Int32Array(4*S);let yn=0;
const need=new Uint8Array(4);
// true if exit reachable in fewer than H hand moves with current walls
function shorter(d,H){const d0=d[0],d1=d[1],d2=d[2],d3=d[3];need[0]=d0;need[1]=d1;need[2]=d2;need[3]=d3;for(let k=0;k<yn;k++)DY[QY[k]]=255;yn=0;DY[0]=0;QY[yn++]=0;
  for(let q=0;q<yn;q++){const u=QY[q],t=DY[u]+1;if(t>=H)return false;const f=(u/S)|0,s=u-f*S,bc=s%27,wc=(s-bc)/27,hw=HOT[wc];
    for(let i=0;i<4;i++){const w=DIG[wc*4+i],ix=allowed[i*27+bc]*6+w,mul=MUL[i],live=i===f||i===f+1;
      for(let dir=1;dir>=-1;dir-=2){const run=dir>0?UP[ix]:DN[ix];let ff=f;
        for(let k=1;k<=run;k++){const s2=s+((w+dir*k+12)%6-w)*mul;if(live){const o=(s2/27|0)*4;while(ff<4&&OFF[o+ff]===need[ff])ff++;if(ff===4)return true;}
          const v=ff*S+s2;if(DY[v]===255){const id=slot[s2];if(id&&t+BK[ff][id-1]<H)return true;DY[v]=t;QY[yn++]=v;}}}}
    for(let j=0;j<3;j++){const b=BD[bc*3+j],p=P3[j];
      for(let b2=b+1,c=bc+p;b2<3&&!(hw&~wall[c]);b2++,c+=p){const v=u+c-bc;if(DY[v]===255){const id=slot[v-f*S];if(id&&t+BK[f][id-1]<H)return true;DY[v]=t;QY[yn++]=v;}}
      for(let b2=b-1,c=bc-p;b2>=0&&!(hw&~wall[c]);b2--,c-=p){const v=u+c-bc;if(DY[v]===255){const id=slot[v-f*S];if(id&&t+BK[f][id-1]<H)return true;DY[v]=t;QY[yn++]=v;}}}}
  return false;}
// wheel-i part of the walls after a change to wheel i only
function rewall(h,i){const t=h.teeth[i],g=h.solid[i]*3,sh=6*i,keep=~(63<<sh);for(let bc=0;bc<27;bc++){let bad=0;if(t[0]>>BD[bc*3]&1)bad|=BADW[g];if(t[1]>>BD[bc*3+1]&1)bad|=BADW[g+1];if(t[2]>>BD[bc*3+2]&1)bad|=BADW[g+2];const ok=63&~bad;allowed[i*27+bc]=ok;wall[bc]=wall[bc]&keep|ok<<sh;}}
function prune(h,d,H,ri){const f=[];for(let i=0;i<4;i++){for(let j=0;j<3;j++)for(let b=0;b<3;b++)if(h.teeth[i][j]>>b&1)f.push([0,i,j,b]);for(let s=0;s<6;s++)if(h.solid[i]>>s&1)f.push([1,i,s]);}
  for(let k=f.length-1;k>0;k--){const q=ri(k+1);const x=f[k];f[k]=f[q];f[q]=x;}
  h=E.clone(h);walls(h);if(!G.build(CAP))return null;const r=remain(d);let cut=0;
  for(const x of f){const i=x[1];if(x[0]===0)h.teeth[i][x[2]]^=1<<x[3];else h.solid[i]^=1<<x[2];rewall(h,i);
    if(shorter(d,H)){if(x[0]===0)h.teeth[i][x[2]]^=1<<x[3];else h.solid[i]^=1<<x[2];rewall(h,i);}else cut++;}
  return h;}
module.exports={prune,remain,shorter,rewall,BK};
