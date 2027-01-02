"use strict";
// Prototype 2: compact component graph + staged marker choice.
const NB=27,NW=1296,S=NW*NB,CAP=2400;
const P6=[1,6,36,216],P3=[1,3,9],MUL=P6.map(x=>x*27);
const DIG=new Uint8Array(NW*4),HOT=new Int32Array(NW),OFF=new Uint8Array(NW*4),BD=new Uint8Array(NB*3);
for(let c=0;c<NW;c++){for(let i=0;i<4;i++){const d=Math.floor(c/P6[i])%6;DIG[c*4+i]=d;HOT[c]|=1<<(6*i+d);}
  for(let f=0;f<4;f++)OFF[c*4+f]=f<3?(DIG[c*4+f]-DIG[c*4+f+1]+6)%6:DIG[c*4+3];}
for(let c=0;c<NB;c++)for(let j=0;j<3;j++)BD[c*3+j]=Math.floor(c/P3[j])%3;
const UP=new Uint8Array(384),DN=new Uint8Array(384),ARCN=new Uint8Array(384),ARCP=new Int8Array(384*5);
for(let m=0;m<64;m++)for(let w=0;w<6;w++){const x=m*6+w;let k=0;while(k<5&&m>>((w+k+1)%6)&1)k++;UP[x]=k;k=0;while(k<5&&m>>((w-k-1+12)%6)&1)k++;DN[x]=k;
  let n=0;const seen=new Set([w]);for(let q=1;q<=UP[x];q++){const v=(w+q)%6;if(!seen.has(v)){seen.add(v);ARCP[x*5+n++]=v-w;}}for(let q=1;q<=DN[x];q++){const v=(w-q+6)%6;if(!seen.has(v)){seen.add(v);ARCP[x*5+n++]=v-w;}}ARCN[x]=n;}
function rng(seed){let s=seed>>>0;return()=>{s=s+0x6D2B79F5|0;let t=Math.imul(s^s>>>15,1|s);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296;};}
const pop=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
// BADW[solid][j] = positions w at which the rim is solid beside bar j
const BADW=new Uint8Array(64*3);for(let g=0;g<64;g++)for(let j=0;j<3;j++)for(let w=0;w<6;w++)if(g>>((2*j-w+6)%6)&1)BADW[g*3+j]|=1<<w;
const allowed=new Uint8Array(4*NB),wall=new Int32Array(NB);
function walls(h){for(let bc=0;bc<NB;bc++){let all=0;for(let i=0;i<4;i++){const t=h.teeth[i],g=h.solid[i]*3;let bad=0;
    if(t[0]>>BD[bc*3]&1)bad|=BADW[g];if(t[1]>>BD[bc*3+1]&1)bad|=BADW[g+1];if(t[2]>>BD[bc*3+2]&1)bad|=BADW[g+2];
    const ok=63&~bad;allowed[i*NB+bc]=ok;all|=ok<<(6*i);}wall[bc]=all;}return !(HOT[0]&~wall[0]);}
const slot=new Uint16Array(S),node=new Int32Array(CAP),adjAt=new Int32Array(CAP+1),adj=new Uint16Array(CAP*26),offs=new Uint8Array(CAP*4);
const D=[0,1,2,3].map(()=>new Uint8Array(CAP)),L=[0,1,2,3].map(()=>new Uint16Array(CAP)),T=[0,1,2,3].map(()=>new Uint8Array(6));let size=0;
function build(limit){for(let k=0;k<size;k++)slot[node[k]]=0;size=1;node[0]=0;slot[0]=1;const D0=D[0];D0[0]=0;let e=0;
  for(let q=0;q<size;q++){const s=node[q],bc=s%27,wc=(s-bc)/27,h=HOT[wc],t=D0[q]+1;adjAt[q]=e;
    for(let i=0;i<4;i++){const x=allowed[i*NB+bc]*6+DIG[wc*4+i],n=ARCN[x],mul=MUL[i];
      for(let k=0;k<n;k++){const s2=s+ARCP[x*5+k]*mul;let id=slot[s2];if(!id){if(size===limit)return 0;node[size]=s2;D0[size]=t;id=slot[s2]=++size;}adj[e++]=id-1;}}
    for(let j=0;j<3;j++){const b=BD[bc*3+j],p=P3[j];
      for(let b2=b+1,c=bc+p;b2<3&&!(h&~wall[c]);b2++,c+=p){const s2=s+c-bc;let id=slot[s2];if(!id){if(size===limit)return 0;node[size]=s2;D0[size]=t;id=slot[s2]=++size;}adj[e++]=id-1;}
      for(let b2=b-1,c=bc-p;b2>=0&&!(h&~wall[c]);b2--,c-=p){const s2=s+c-bc;let id=slot[s2];if(!id){if(size===limit)return 0;node[size]=s2;D0[size]=t;id=slot[s2]=++size;}adj[e++]=id-1;}}
  }adjAt[size]=e;
  const T0=T[0];T0.fill(255);const L0=L[0];for(let q=0;q<size;q++){L0[q]=q;const wc=(node[q]/27)|0;for(let f=0;f<4;f++)offs[q*4+f]=OFF[wc*4+f];const o=offs[q*4];if(T0[o]===255)T0[o]=D0[q];}
  return size;}
// BFS for floor f, gem arriving through offset d of the floor above.
function stage(f,d){const g=f-1,Dg=D[g],Lg=L[g],Df=D[f],Lf=L[f],Tf=T[f];Tf.fill(255);for(let k=0;k<size;k++)Df[k]=255;
  let t=T[g][d],n=0,head=0,hp=0;while(Dg[Lg[hp]]<t)hp++;
  for(;;t++){
    for(;hp<size&&Dg[Lg[hp]]===t;hp++){const a=Lg[hp];if(offs[a*4+g]!==d)continue;if(Df[a]===255){Df[a]=t;Lf[n++]=a;}
      const s=node[a],bc=s%27,wc=(s-bc)/27;
      for(let i=g;i<=f;i++){const w=DIG[wc*4+i],x=allowed[i*NB+bc]*6+w,u=UP[x],v=DN[x],mul=MUL[i];if(!u||!v)continue;let lowSide=0,highSide=0;
        for(let k=1;k<=v;k++)if(Dg[slot[s+((w-k+6)%6-w)*mul]-1]===t-1){lowSide=1;break;}
        for(let k=1;k<=u;k++)if(Dg[slot[s+((w+k)%6-w)*mul]-1]===t-1){highSide=1;break;}
        if(lowSide)for(let k=1;k<=u;k++){const id=slot[s+((w+k)%6-w)*mul]-1;if(Df[id]===255){Df[id]=t;Lf[n++]=id;}}
        if(highSide)for(let k=1;k<=v;k++){const id=slot[s+((w-k+6)%6-w)*mul]-1;if(Df[id]===255){Df[id]=t;Lf[n++]=id;}}}}
    while(head<n&&Df[Lf[head]]<t){const u=Lf[head++];for(let e=adjAt[u],z=adjAt[u+1];e<z;e++){const id=adj[e];if(Df[id]===255){Df[id]=t;Lf[n++]=id;}}}
    // the heads processed above have time t-1
    if(n===size)break;
  }
  for(let k=0;k<size;k++){const id=Lf[k],o=offs[id*4+f];if(Tf[o]===255)Tf[o]=Df[id];}
}
module.exports={BADW,NB,NW,S,CAP,P6,P3,MUL,DIG,HOT,OFF,BD,UP,DN,rng,pop,allowed,wall,walls,build,stage,D,L,T,node,slot,offs,adj,adjAt,get size(){return size;}};
