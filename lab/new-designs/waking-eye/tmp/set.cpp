#define LIB
#include "e.cpp"
typedef pair<U,U> Lid;
Ev pr(Lid a,Lid b){U m[4]={a.first,a.second,b.second,b.first}; return eval(m);}
int main(){ vector<U> g; for(U m=0;m<1024;m++)if(joined(m))g.push_back(m); Lid A={0x179,0x18d},B={0x13b,0x345}; printf("AA %d AB %d BB %d\n",pr(A,A).push,pr(A,B).push,pr(B,B).push);
 vector<pair<Lid,array<int,3>>> C; for(U x:g)for(U y:g){Lid c={x,y}; int o=__builtin_popcount(x)+__builtin_popcount(y); if(o>12||o<8)continue; int a=pr(A,c).push,b=pr(B,c).push,s=pr(c,c).push; if(a>=6&&b>=6&&s>=5)C.push_back({c,{a,b,s}});} printf("cands %zu\n",C.size()); 
 RNG r(1); double best=-1; for(int t=0;t<3000000;t++){auto&c=C[r()%C.size()],&d=C[r()%C.size()]; multiset<int> S={c.second[0],c.second[1],c.second[2],d.second[0],d.second[1],d.second[2],20}; int dis=set<int>(S.begin(),S.end()).size(); double s=dis*2+max({c.second[0],c.second[1],c.second[2],d.second[0],d.second[1],d.second[2]})*.3; if(s<=best-3)continue; int cd=pr(c.first,d.first).push; if(cd<6)continue; S.insert(cd); set<int>Q(S.begin(),S.end()); s=Q.size()*2+*Q.rbegin()*.3; if(s>best){best=s; printf("%.1f C %03x %03x D %03x %03x | AC %d BC %d CC %d AD %d BD %d DD %d CD %d\n",s,c.first.first,c.first.second,d.first.first,d.first.second,c.second[0],c.second[1],c.second[2],d.second[0],d.second[1],d.second[2],cd);} } }
