#include "two.hpp"
#include "quad.hpp"
int main(){ // labels: e0 a1'1 a1''2 b1 3 a2 4 a3'5 a3''6 b3 7 b4 8
  enum{e,A1,A1o,B1,A2,A3,A3o,B3,B4}; int n=9;
  auto m=[&](initializer_list<int> l){int r=0; for(int x:l)r|=1<<x; return r;};
  int ea[3][2][2]={{{e,A1},{A2,A3}},{{e,A2},{A1,A3}},{{e,A3},{A1,A2}}}; int eb[3][2][2]={{{e,B1},{B3,B4}},{{e,B3},{B1,B4}},{{e,B4},{B1,B3}}};
  for(int x=0;x<3;x++)for(int y=0;y<3;y++)for(int opt=0;opt<4;opt++){ vector<int> w; auto R=[&](initializer_list<int>l){w.push_back(m(l));}; auto C=[&](initializer_list<int>l){w.push_back(-m(l));};
    // start at e_A
    for(int k=0;k<2;k++)C({ea[x][k][0],ea[x][k][1]}); R({A1}); C({A1,A1o}); R({A1o}); C({A1o}); R({A1o,B1}); R({A1,e}); C({B1}); R({B1}); for(int k=0;k<2;k++)C({eb[y][k][0],eb[y][k][1]}); R({e,A2}); C({A2});
    if(opt&1)R({A2,A3}); else {R({A2});R({A3});} C({A3,A3o}); R({A3o}); C({A3o}); R({A3o,B3}); R({A3,e}); C({B3}); if(opt&2)R({B3,B4}); else {R({B3});R({B4});} C({B4}); R({B4,e});
    vector<pair<int,int>> G,H; for(int z:w){int a=abs(z); if(__builtin_popcount(a)==2){int i=__builtin_ctz(a),j=__builtin_ctz(a&(a-1)); (z>0?G:H).push_back({i,j});}}
    int c=w.size(); Quad q; q.init(n); for(auto&z:G)q.eg(z.first,z.second); for(auto&z:H)q.eh(z.first,z.second); int p=q.price(); printf("x%d y%d opt%d valid %d cost %d G%zu H%zu two %d%s\n",x,y,opt,valid(n,w),c,G.size(),H.size(),p,p>c?" COUNTEREXAMPLE":""); fflush(stdout);}
}
