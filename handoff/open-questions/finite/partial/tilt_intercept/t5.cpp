#include "lim.h"
// boards where equal rounds look insufficient by structure; compare with longer loops
bool hard(const Board&B){ // T[a] = set of mov masks of a-blocked cells in D_a
  set<int> T[3]; for(int x=0;x<B.N;x++) if(x!=B.goal){ int m=0; for(int a=0;a<3;a++) if(B.mv[x][a]!=x) m|=1<<a; for(int a=0;a<3;a++) if((B.def[x]>>a&1)&&!(m>>a&1)) T[a].insert(m); }
  for(int b=0;b<3;b++){ int a=(b+1)%3,c=(b+2)%3; int A=1<<a,Bb=1<<b,C=1<<c; if(T[b].size()==1&&T[b].count(A|C)&&T[a].count(C)&&T[c].count(A)&&(T[a].count(Bb)||T[c].count(Bb))) return true; } return false; }
int main(int c,char**v){ int seed=atoi(v[1]); double secs=atof(v[2]); int mode=atoi(v[3]); mt19937 g(seed); auto t0=chrono::steady_clock::now(); long n=0,h=0,lost=0,found=0; map<int,long> hc;
 vector<vector<int>> ext=loops3; // all words up to length 6 using no equal cyclic neighbours except doubles allowed, up to rotation
 set<vector<int>> seen; for(int L=4;L<=(mode>1?6:5);L++){ int tot=pow(3,L)+.5; for(int q=0;q<tot;q++){ vector<int> w; int y=q; for(int i=0;i<L;i++){w.push_back(y%3);y/=3;} int s=0; for(int a:w) s|=1<<a; if(s!=7) continue; ext.push_back(w);} }
 // loops3 rotations too
 int dims[6][3]={{3,3,3},{4,4,3},{4,4,4},{5,4,3},{3,4,5},{3,3,5}}; double ps[6]={.6,.5,.42,.48,.45,.55};
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){ int q=g()%6; double p=ps[q]*(0.8+0.5*(g()%100)/100.0); Board B=rnd(g,dims[q][0],dims[q][1],dims[q][2],p); n++; if(B.N>34||!hard(B)) continue; h++; auto R=limitC(B,7,false,loops3,12,300000); if(R.C<0){lost++;continue;} hc[R.C]++; if(R.C==3) continue; auto E=limitC(B,7,false,ext,12,200000,R.C-4); if(E.C==-1){lost++;continue;} if(E.C>0&&E.C<R.C){ found++; printf("FOUND N=%d R=%d C_reg=%d ext=%d %s | %s | %s\n",B.N,B.longest(),R.C,E.C,E.w.c_str(),R.w.c_str(),B.show().c_str()); fflush(stdout);} }
 printf("seed %d boards %ld hard %ld lost %ld found %ld\nC:",seed,n,h,lost,found); for(auto&x:hc) printf(" %d:%ld",x.first,x.second); puts(""); }
