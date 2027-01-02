#include "tc.h"
int main(int c,char**v){ int seed=atoi(v[1]),n=atoi(v[2]),a=atoi(v[3]),b=atoi(v[4]),d=atoi(v[5]); double p=atof(v[6]); int km=atoi(v[7]); mt19937 g(seed); map<string,int> hist;
 { Board B; for(auto p:vector<array<int,4>>{{0,0,0},{0,1,0},{0,0,1},{0,1,1},{1,1,1},{0,0,2},{1,0,2},{2,0,2},{1,1,2},{2,1,2},{2,2,2}}) B.c.push_back(p); printf("retreat %d R=%d\n",B.build(),B.longest()); for(int k=0;k<9;k++){auto r=exact(B,k),q=exact(B,k,true); printf("k%d %d %s %ld | %d %s\n",k,r.L,r.w.c_str(),r.nodes,q.L,q.w.c_str());} }
 for(int i=0;i<n;i++){ Board B=rnd(g,a,b,d,p); string s,sp; int last=0; for(int k=0;k<=km;k++){ auto r=exact(B,k); auto q=exact(B,k,true); s+=to_string(r.L-3*k)+" "; sp+=to_string(q.L-3*k)+" "; } hist[s+"| "+sp]++; if(hist[s+"| "+sp]==1) printf("N=%d R=%d %s| %s %s\n",B.N,B.longest(),s.c_str(),sp.c_str(),B.show().c_str()),fflush(stdout); }
 for(auto&h:hist) printf("%d  %s\n",h.second,h.first.c_str()); }
