"use strict";
// Fast staged evaluator: hardware (rims, teeth) fixed, marker offsets d0,d1,d2,g chosen per stage.
const K=4,J=3,N=6,NB=27,NW=1296,S=NW*NB;
const P6=[1,6,36,216],P3=[1,3,9];
const WD=new Uint8Array(NW*4),HOT=new Int32Array(NW),BD=new Uint8Array(NB*3);
for(let c=0;c<NW;c++)for(let i=0;i<4;i++){const d=Math.floor(c/P6[i])%6;WD[c*4+i]=d;HOT[c]|=1<<(6*i+d);}
for(let c=0;c<NB;c++)for(let j=0;j<3;j++)BD[c*3+j]=Math.floor(c/P3[j])%3;
const UP=new Uint8Array(64*6),DN=new Uint8Array(64*6);
for(let m=0;m<64;m++)for(let w=0;w<6;w++){let k=0;while(k<11&&m>>((w+k+1)%6)&1)k++;UP[m*6+w]=k;k=0;while(k<11&&m>>((w-k-1+12)%6)&1)k++;DN[m*6+w]=k;}
function rng(seed){let s=seed>>>0;return()=>{s=s+0x6D2B79F5|0;let t=Math.imul(s^s>>>15,1|s);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296;};}
const pop=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
// allowed wheel positions for wheel i at each bar setting
function wheelMask(solid,teeth,out,i){for(let bc=0;bc<NB;bc++){let bad=0;for(let j=0;j<3;j++)if(teeth[j]>>BD[bc*3+j]&1){for(let w=0;w<6;w++)if(solid>>((2*j-w+6)%6)&1)bad|=1<<w;}out[i*NB+bc]=63&~bad;}}
const D=[0,1,2,3].map(()=>new Uint8Array(S).fill(255)),L=[0,1,2,3].map(()=>new Int32Array(S)),CNT=new Int32Array(4);
const Wm=new Uint8Array(4*NB),Wall=new Int32Array(NB);
const T=[0,1,2,3].map(()=>new Uint8Array(6));
function clear(f){const d=D[f],l=L[f];for(let k=0;k<CNT[f];k++)d[l[k]]=255;CNT[f]=0;}
function setWalls(h){for(let i=0;i<4;i++)wheelMask(h.solid[i],h.teeth[i],Wm,i);for(let bc=0;bc<NB;bc++)Wall[bc]=Wm[bc]|Wm[NB+bc]<<6|Wm[2*NB+bc]<<12|Wm[3*NB+bc]<<18;}
// expand plain config moves from state index range [a,b) of stage list with time t -> t+1
function off(f,wc){return f<3?(WD[wc*4+f]-WD[wc*4+f+1]+6)%6:WD[wc*4+3];}
// Stage f. f=0: source start=0 at time 0. Else sources from stage f-1 through offset d.
function stage(f,d,limit,dd=-1){clear(f);const Df=D[f],Lf=L[f],Tf=T[f];Tf.fill(255);let n=0,head=0,t;
  const put=(s,t)=>{if(Df[s]!==255)return;Df[s]=t;Lf[n++]=s;const o=off(f,(s/27)|0);if(Tf[o]===255)Tf[o]=t;};
  let Dp,Lp,np,hp=0,g=f-1,hpull=0,hq=0;const Dq=f>1?D[f-2]:null,Lq=f>1?L[f-2]:null,nq=f>1?CNT[f-2]:0;
  if(f===0){put(0,0);t=0;}
  else{Dp=D[g];Lp=L[g];np=CNT[g];t=T[g][d];
    // start at earliest aligned time; skip prev states earlier than t-1
    while(hp<np&&Dp[Lp[hp]]<t-1)hp++;hpull=hp;while(hpull<np&&Dp[Lp[hpull]]<t)hpull++;while(hq<nq&&Dq[Lq[hq]]<t-1)hq++;}
  for(;t<limit;t++){
    if(f>0){
      // states in prev stage with time t that are aligned drop now
      while(hpull<np&&Dp[Lp[hpull]]===t){const s=Lp[hpull++];if(off(g,(s/27)|0)===d)put(s,t);}
      // pass-through from prev states with time t-1 by wheels g,g+1
      while(hp<np&&Dp[Lp[hp]]===t-1){const s=Lp[hp++],bc=s%27,wc=(s-bc)/27;
        for(let i=g;i<=g+1;i++){const w=WD[wc*4+i],m=Wm[i*NB+bc],ix=m*6+w;const o0=off(g,wc);
          for(let dir=1;dir>=-1;dir-=2){const run=dir>0?UP[ix]:DN[ix];if(!run)continue;
            // steps until aligned: wheel g: o increases with w; wheel g+1: o decreases
            let need=((i===g?dir:-dir)>0?(d-o0+6):(o0-d+6))%6;if(need===0)need=6;
            for(let k=need;k<=run;k++){const w2=(w+dir*k+12)%6;put(s+(w2-w)*P6[i]*27,t);}}}}
    }
    // wheel g alone can take the gem from wheel g-1 and hand it to wheel f in one turn
    if(f>1)while(hq<nq&&Dq[Lq[hq]]===t-1){const s=Lq[hq++],bc=s%27,wc=(s-bc)/27,w=WD[wc*4+g],ix=Wm[g*NB+bc]*6+w,a0=off(g-1,wc),b0=off(g,wc);
      for(let dir=1;dir>=-1;dir-=2){const run=dir>0?UP[ix]:DN[ix];let got=0;for(let k=1;k<=run;k++){
        if(!got&&(a0-dir*k-dd+24)%6===0)got=1;if(got===1&&(b0+dir*k-d+24)%6===0)got=2;
        if(got===2){const w2=(w+dir*k+12)%6;put(s+(w2-w)*P6[g]*27,t);}}}}
    // expand own states with time t-1... they are list entries from head while time==t-1
    while(head<n&&Df[Lf[head]]===t-1){expand(Lf[head++]);}
    if(head>=n&&(f===0||(hp>=np&&hpull>=np&&hq>=nq)))break;
  }
  function expand(s){const bc=s%27,wc=(s-bc)/27,tt=Df[s]+1;
    for(let i=0;i<4;i++){const w=WD[wc*4+i],ix=Wm[i*NB+bc]*6+w,u=Math.min(5,UP[ix]),q=P6[i]*27;
      for(let k=1;k<=u;k++){const w2=(w+k)%6;put(s+(w2-w)*q,tt);}
      if(u<5){const v=DN[ix];for(let k=1;k<=v;k++){const w2=(w-k+6)%6;put(s+(w2-w)*q,tt);}}}
    const h=HOT[wc];
    for(let j=0;j<3;j++){const b=BD[bc*3+j],q=P3[j];
      for(let k=b+1,c=bc+q;k<3;k++,c+=q){if(h&~Wall[c])break;put(s+(c-bc),tt);}
      for(let k=b-1,c=bc-q;k>=0;k--,c-=q){if(h&~Wall[c])break;put(s+(c-bc),tt);}}
  }
  CNT[f]=n;return n;}
module.exports={K,J,N,NB,NW,S,P6,P3,WD,BD,HOT,UP,DN,rng,pop,wheelMask,D,L,CNT,Wm,Wall,T,setWalls,stage,off,clear};
