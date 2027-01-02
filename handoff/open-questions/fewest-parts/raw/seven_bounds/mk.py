s=open('glob.cpp').read()
a=s.index("void rec(int top){"); b=s.index("int main(")
new=r'''
int ordc[3],mn[3],later[4],dueC[3],cntC[3]; bool findmin; int minfound; int budget;
void fin(){ if(int(tri.size())!=F||nused!=needOrd)return; vector<array<int,3>> s; for(auto&t:tri){array<int,3>x={t.a,t.b,t.c};sort(x.begin(),x.end());s.push_back(x);} sort(s.begin(),s.end()); if(!sols.insert(s).second)return; if(rk(tri,2147483647LL)!=F||rk(tri,7)==F)return; auto c=canon(s); if(classes.insert(c).second)rep[c]=tri;}
void rec(int top,int ci){ if(aborted||(findmin&&minfound))return; if(++nodes>capn&&capn){aborted=true;return;}
 int c=ordc[ci];
 if(!dueC[c]&&!nopen){ if(findmin){minfound=1;return;} if(ci==2){fin();return;} cntC[ci]=tri.size(); rec(top,ci+1); return;}
 int maxT=findmin?budget:F-later[ci+1]; int L=maxT-(int)tri.size(); if(L<=0||dueC[c]+nopen>3*L)return;
 int bn=99,ba=0,bb=0,lim=min(top+1,V); bool anyopen=nopen>0;
 for(int a=0;a<top&&bn>0;a++)for(int b=0;b<top&&bn>0;b++)if(a!=b){
  if(isH[a][b]){ if(anyopen&&0)continue; if(due[a][b][c]){int k=0;for(int w=0;w<lim;w++)if(w!=a&&w!=b&&can(b,w,c)&&can(w,a,c)){array<int,3>x={a,b,w};sort(x.begin(),x.end());if(!have.count(x))k++;} int tot=k+((lim>top)?V-lim:0); if(tot<due[a][b][c])return; if(anyopen){continue;} if(k<bn){bn=k;ba=a;bb=b;}}}
  else if(opn[a][b]){int k=0;for(int w=0;w<lim;w++)if(w!=a&&w!=b&&can(b,w,c)&&can(w,a,c))k++; if(k<bn){bn=k;ba=a;bb=b;}}}
 if(bn==0||bn==99)return; int a=ba,b=bb; 
 auto sd=[&](int p,int q){int k=side(p,q,c); if(k==0)dueC[c]--; return k;}; auto us=[&](int p,int q,int k){unside(p,q,c,k); if(k==0)dueC[c]++;};
 int k0=sd(a,b);
 for(int w=0;w<lim;w++)if(w!=a&&w!=b){array<int,3>x={a,b,w};sort(x.begin(),x.end()); if(have.count(x))continue; int k1=sd(b,w); if(k1<0)continue; int k2=sd(w,a); if(k2<0){us(b,w,k1);continue;} tri.push_back({a,b,w,c});have.insert(x); rec(max(top,w+1),ci); have.erase(x);tri.pop_back(); us(w,a,k2);us(b,w,k1);}
 us(a,b,k0);
}
bool prep(u64 cap){ // minima per colour, order by slack-free first
 int lo[3]; u64 save=capn; capn=0; findmin=true; for(int c=0;c<3;c++){ dueC[c]=0; for(int a=0;a<h;a++)for(int b=0;b<h;b++)if(isH[a][b])dueC[c]+=due[a][b][c]; }
 int so=needOrd; needOrd=1000; for(int c=0;c<3;c++){ ordc[0]=c; lo[c]=99; if(!dueC[c]){lo[c]=0;continue;} for(budget=1;budget<=F;budget++){ if((budget-dueC[c])%2)continue; minfound=0; rec(h,0); if(minfound){lo[c]=budget;break;} } }
 needOrd=so; findmin=false; capn=save; nodes=0; int o[3]={0,1,2}; sort(o,o+3,[&](int x,int y){return lo[x]>lo[y];}); later[3]=0; for(int i=2;i>=0;i--){ordc[i]=o[i];later[i]=later[i+1]+lo[o[i]];} for(int i=0;i<3;i++)mn[i]=lo[ordc[i]]; return later[0]<=F; }
'''
s=s[:a]+new+s[b:]
s=s.replace("rec(h);","if(!prep(0)){printf(\"flow %d h%d m%d least %d+%d+%d\\n\",me,h,m,mn[0],mn[1],mn[2]);continue;} rec(h,0);")
s=s.replace('if(classes.size()||aborted) {printf("flow %d h%d m%d nodes','{printf("flow %d h%d m%d least %d+%d+%d nodes').replace("me,h,m,nodes,aborted","me,h,m,mn[0],mn[1],mn[2],nodes,aborted")
open('pat.cpp','w').write(s)
