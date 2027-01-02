// Clover. Lazy play: how many mixes a fixed rhythm solves. Run: clover_rhythm 1 4  (rule as above, outer posts per leaf)
// CLOVER (18 pegs, leaves of six): does mindless play solve it? mode 1 arches by height (peg<=leaf passes), 2 exclusive shapes, 0 none
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; const int P=3,J=2; int M=4,n,mode,g; int O[3][8],R[3][2]; vector<int> L0[3],L1; int d1[3]; mt19937 rng(3);
struct S{V a;int par;};
static bool pass(int p,int d){return mode==0||(mode==1?p<=d:p==d);}
static void rot(S&s,int dir){ V b=s.a; for(int i=0;i<P;i++){int to; if(s.par==0)to=dir>0?i:(i+P-1)%P; else to=dir>0?(i+1)%P:i; for(int k=0;k<J;k++)b[R[to][k]]=s.a[R[i][k]];} s.a=b; s.par^=1; }
static bool push1(S&s,int i,int dir){ const V&L=s.par?L1:L0[i]; int N=L.size(); if(s.par){for(int z=0;z<P;z++){int e=d1[z]; int p=dir>0?s.a[L[(e-1+N)%N]]:s.a[L[e%N]]; if(!pass(p,z))return false;}} else {int p=dir>0?s.a[L[(g-1+N)%N]]:s.a[L[g%N]]; if(!pass(p,i))return false;} V t(N); for(int k=0;k<N;k++)t[(k+dir+N)%N]=s.a[L[k]]; for(int k=0;k<N;k++)s.a[L[k]]=t[k]; return true; }
static int bad(const S&s){int z=0; for(int i=0;i<P;i++){for(int k=0;k<M;k++)z+=s.a[O[i][k]]!=i; } if(!s.par)for(int i=0;i<P;i++)for(int k=0;k<J;k++)z+=s.a[R[i][k]]!=i; else z+=0; return z;}
static bool won(const S&s){return s.par==0&&bad(s)==0;}
int main(int c,char**v){ mode=atoi(v[1]); M=atoi(v[2]); g=0; int q=0; for(int i=0;i<P;i++)for(int k=0;k<M;k++)O[i][k]=q++; for(int i=0;i<P;i++)for(int k=0;k<J;k++)R[i][k]=q++; n=q; for(int i=0;i<P;i++){for(int k=0;k<M;k++)L0[i].push_back(O[i][k]); for(int k=J-1;k>=0;k--)L0[i].push_back(R[i][k]);} for(int i=0;i<P;i++){d1[i]=L1.size()+g; for(int k=0;k<M;k++)L1.push_back(O[i][k]); for(int k=0;k<J;k++)L1.push_back(R[i][k]);}
  V goal(n); for(int i=0;i<P;i++){for(int k=0;k<M;k++)goal[O[i][k]]=i; for(int k=0;k<J;k++)goal[R[i][k]]=i;}
  // fixed rhythms: push the three leaves till they clack, turn, push the big loop till it clacks, turn, repeat
  double bb=0; string bd; double bfew=99; string bf; for(int dl=1;dl>=-1;dl-=2)for(int db=1;db>=-1;db-=2)for(int r1=1;r1>=-1;r1-=2)for(int r2=1;r2>=-1;r2-=2){ int ok=0; double tot=0,few=0; const int T=300; rng.seed(11); for(int z=0;z<T;z++){ S s{goal,0}; shuffle(s.a.begin(),s.a.end(),rng); int m=0,best=99; while(m<400&&!won(s)){ auto run=[&](int i,int dir){ int N=s.par?L1.size():L0[i].size(); S t=s,bs=s; int b0=999; bool stuck=false,any=false; for(int k=1;k<N;k++){ if(!push1(t,i,dir)){stuck=true;break;} any=true; if(won(t)){bs=t;b0=-1;break;} int b=bad(t); if(b<b0){b0=b;bs=t;} } if(any){ s=(b0==-1)?bs:(stuck?t:bs); m++; } };
        if(!s.par){ for(int i=0;i<P&&!won(s);i++)run(i,dl); best=min(best,bad(s)); if(won(s))break; rot(s,r1); m++; } else { run(0,db); rot(s,r2); m++; best=min(best,bad(s)); } }
      if(won(s)){ok++;tot+=m;} few+=best; } double f=100.0*ok/T; if(f>bb){bb=f; char w[80]; snprintf(w,80,"leaf%+d big%+d turns%+d%+d mean %.0f",dl,db,r1,r2,tot/max(ok,1)); bd=w;} if(few/T<bfew){bfew=few/T; char w[80]; snprintf(w,80,"leaf%+d big%+d turns%+d%+d",dl,db,r1,r2); bf=w;} }
  printf("mode %d, %d pegs: best fixed rhythm solves %.1f%% (%s); fewest wrong pegs any rhythm averages %.1f (%s)\n",mode,n,bb,bd.c_str(),bfew,bf.c_str()); }
