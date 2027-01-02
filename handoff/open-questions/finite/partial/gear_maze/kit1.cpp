#include "gear.h"
int main(){ Tray y; u32 P[6]; int lv,seed,h; static Solver S; while(cin>>lv>>seed>>h){ readTray(cin,y,P); int got=S.solve(y,P); auto st=settings(y); map<int,int> H; for(auto&j:st){ u32 Q[6]; for(int k=0;k<y.n;k++) Q[k]=rotl(P[k],j[k],y.t[k]); H[S.solve(y,Q)]++; }
  printf("%d/%d gen %d got %d%s",lv,seed,h,got,h==got?"":" MISMATCH"); printf(" teeth"); for(int k=0;k<y.n;k++) printf(" %d(%d)",y.t[k],__builtin_popcount(P[k])); printf(" settings %zu:",st.size()); for(auto&p:H) printf(" %d:%d",p.first,p.second); puts(""); } }
