// anneal a piece S (type X); type Z is S with x,z swapped.
#include <bits/stdc++.h>
using namespace std;
typedef array<int,3> V;
mt19937_64 rng;
int h,p,q; int X0,X1,Y0,Y1,Z0,Z1;
struct D{V d; bool swapq; bool block;}; // X piece moved by d versus lower piece (swapped if swapq)
vector<D> ds;
const int G=64; // grid offset 32
static unsigned char g[G][G][G];
inline bool in(int x,int y,int z){ if((unsigned)(x+32)>=64||(unsigned)(y+32)>=64||(unsigned)(z+32)>=64) return false; return g[x+32][y+32][z+32];}
vector<int> cnt; vector<V> S;
// overlap count of d: #{s in S: s+d in L} where L=S or swap(S)
inline V Ti(V c,bool one){ return one? V{-c[2],c[1],c[0]} : V{-c[0],c[1],-c[2]}; } // inverse: r or r^2
inline V Tf(V c,bool one){ return one? V{c[2],c[1],-c[0]} : V{-c[0],c[1],-c[2]}; } // lower piece = r^-1 or r^-2
void delta(V c,int sign){
  for(size_t i=0;i<ds.size();i++){ V d=ds[i].d; bool o=ds[i].swapq; int n=0;
    V e=Ti({c[0]+d[0],c[1]+d[1],c[2]+d[2]},o); n+=in(e[0],e[1],e[2]);
    V l=Tf(c,o); V u={l[0]-d[0],l[1]-d[1],l[2]-d[2]}; n+=in(u[0],u[1],u[2]); if(u==c) n+=1;
    cnt[i]+=sign*n; }
}
int comps(){ int n=S.size(); if(!n) return 0; static int seen[G][G][G]; static int stamp=0; stamp++; int k=0; vector<V> st;
  for(auto&s:S){ if(seen[s[0]+32][s[1]+32][s[2]+32]==stamp) continue; k++; st.push_back(s); seen[s[0]+32][s[1]+32][s[2]+32]=stamp;
    while(st.size()){ V c=st.back(); st.pop_back(); for(int a=0;a<3;a++) for(int e=-1;e<=1;e+=2){ V b=c; b[a]+=e; if(in(b[0],b[1],b[2])&&seen[b[0]+32][b[1]+32][b[2]+32]!=stamp){seen[b[0]+32][b[1]+32][b[2]+32]=stamp; st.push_back(b);} } } }
  return k; }
double wf=3,wb=3,wc=3;
double energy(){ double e=S.size(); for(size_t i=0;i<ds.size();i++){ if(ds[i].block){ if(!cnt[i]) e+=wb; } else e+=wf*cnt[i]; } int k=comps(); e+=wc*(k>0?k-1:0); return e; }
bool valid(){ for(size_t i=0;i<ds.size();i++){ if(ds[i].block? !cnt[i]:cnt[i]) return false;} return comps()==1; }
int main(int argc,char**argv){
  unsigned seed=atoi(argv[1]); double secs=atof(argv[2]); rng.seed(seed); int H=argc>3?atoi(argv[3]):0; int R=argc>4?atoi(argv[4]):7;
  auto t0=chrono::steady_clock::now(); int best=999; 
  auto U=[&](int a,int b){return a+(int)(rng()%(b-a+1));};
  auto F=[&](){return (rng()>>11)*(1.0/9007199254740992.0);};
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){
    h=H?H:U(1,3); if(argc>6){p=atoi(argv[5]);q=atoi(argv[6]);} else {p=U(-1,1); q=U(-1,1);} X0=-R/2;X1=X0+R-1;Z0=-R/2;Z1=Z0+R-1;Y0=0;Y1=3*h-1;
    ds.clear(); 
    auto add=[&](V d,bool s,bool b){ds.push_back({d,s,b});};
    for(int a=0;a<=4+R;a++) add({p+a,h,q},true,false);
    for(int a=0;a<=4;a++){ add({p+a,h+1,q},true,true); add({p+a,h-1,q},true,true); add({p+a,h,q+1},true,true); add({p+a,h,q-1},true,true);} add({p-1,h,q},true,true);
    auto P=[&](int a,int b,bool bl){ add({p+q+a,2*h,q-p-b},false,bl); };
    P(0,0,0); for(int b=0;b<=4;b++){P(1,b,0);P(3,b,0);} P(2,4,0); for(int a=4;a<=4+R;a++)P(a,0,0);
    for(int b=1;b<=4;b++){P(0,b,1);P(4,b,1);} for(int b=0;b<=3;b++)P(2,b,1); for(int a=1;a<=3;a++)P(a,5,1);
    cnt.assign(ds.size(),0); memset(g,0,sizeof g); S.clear();
    auto put=[&](V c){ delta(c,1); g[c[0]+32][c[1]+32][c[2]+32]=1; S.push_back(c);};
    auto del=[&](int i){ V c=S[i]; g[c[0]+32][c[1]+32][c[2]+32]=0; delta(c,-1); S[i]=S.back(); S.pop_back();};
    vector<V> init; if(argc>7){ ifstream f(argv[7]); int a,b,c; while(f>>a>>b>>c) init.push_back({a,b,c}); for(auto&c:init) put(c);} int n0=init.size()?0:20; while((int)S.size()<n0){ V c={U(X0,X1),U(Y0,Y1),U(Z0,Z1)}; if(!in(c[0],c[1],c[2])) put(c);} 
    double e=energy(); const int IT=3000000; double T0=argc>7?0.75:3,T1=0.2; int lb=999;
    for(int it=0;it<IT;it++){ if(init.size()){ if(it==0){wf=wb=3.2;wc=3;e=energy();} } else if(it%5000==0){ double f=(double)it/IT; wf=wb=wc= f<0.4?3.0: 3.0+9*(f-0.4); e=energy();} else if(0){ double f=(double)it/IT; wf=2+3*f; wb=2+4*f; wc=2+5*f; e=energy(); } double f0=(double)it/IT; double T=f0<0.4? T0*pow(0.5/T0,f0/0.4) : (f0<0.7?0.5+ (f0-0.4)*1.2 : 0.86*pow(0.2/0.86,(f0-0.7)/0.3)); int r=rng()%3; 
      if(r==0){ V c; if(rng()%3 && S.size()){ c=S[rng()%S.size()]; c[rng()%3]+=(rng()&1)?1:-1; } else c={U(X0,X1),U(Y0,Y1),U(Z0,Z1)};
        if(c[0]<X0||c[0]>X1||c[1]<Y0||c[1]>Y1||c[2]<Z0||c[2]>Z1||in(c[0],c[1],c[2])) continue; put(c); double e2=energy(); if(e2<=e||F()<exp((e-e2)/T)) e=e2; else del(S.size()-1); }
      else if(r==1){ if(S.size()<2) continue; int i=rng()%S.size(); V c=S[i]; del(i); double e2=energy(); if(e2<=e||F()<exp((e-e2)/T)) e=e2; else put(c); }
      else { if(S.size()<2) continue; int i=rng()%S.size(); V c=S[i]; V d; if(rng()%2){ d=S[rng()%S.size()]; d[rng()%3]+=(rng()&1)?1:-1;} else d={U(X0,X1),U(Y0,Y1),U(Z0,Z1)};
        if(d[0]<X0||d[0]>X1||d[1]<Y0||d[1]>Y1||d[2]<Z0||d[2]>Z1||in(d[0],d[1],d[2])) continue; del(i); put(d); double e2=energy(); if(e2<=e||F()<exp((e-e2)/T)) e=e2; else { del(S.size()-1); put(c);} }
      if((int)S.size()<lb && e==(double)S.size() && valid()){ lb=S.size(); if(lb<best){ best=lb; printf("size %d h %d p %d q %d seed %u :",lb,h,p,q,seed); for(auto&s:S) printf(" (%d,%d,%d)",s[0],s[1],s[2]); puts(""); fflush(stdout);} }
    }
    fprintf(stderr,"h%d p%d q%d e=%.1f n=%zu lb=%d\n",h,p,q,e,S.size(),lb);
  }
}
