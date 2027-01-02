#include "nr.h"
// exact window over ALL shortest scripts of one rule: chk n "13 24 1,5,10"
int main(int c,char**v){ int n=atoi(v[1]); Boards b(n); Eval e(b); Rule r(n); stringstream ss(v[2]); string g; while(ss>>g){ int m=0; stringstream t(g); string x; while(getline(t,x,',')) m|=1<<(stoi(x)-1); r.add(m);} double N=e.bfs(r,b.start,b.goal); printf("L=%d N=%.0f",e.L,N); if(N>1&&N<40000){ vector<vector<signed char>> W; e.words(b.start,b.goal,W); Width R(W,true),F(W,false); printf(" reorder=%d replace=%d",R.width(),F.width()); } puts(""); }
