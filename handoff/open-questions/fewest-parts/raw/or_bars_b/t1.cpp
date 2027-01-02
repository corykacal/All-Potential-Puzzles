#include "tree.cpp"
int main(int c,char**v){ // t1 e maxk : plain tree from K_{a,b}, a+b=4+e, only type I splits
  int e=atoi(v[1]),mk=atoi(v[2]); set<Key> cur; for(int a=1;a<=(4+e)/2;a++)cur.insert(canon(bip(a,4+e-a)));
  for(int k=3;k<=mk&&!cur.empty();k++){ set<Key> nx; long t=clock(); nodes=0; long leaves=0;
    for(auto&K:cur){ G g=fromkey(K); Split s(g,0); s.go(0,[&](const G&h){leaves++; if(minimal(h)) nx.insert(canon(h));}); }
    map<vector<int>,int> sh; for(auto&K:nx){G g=fromkey(K); sh[vector<int>(g.len,g.len+g.k)]++;}
    printf("k=%d T=%d: %zu minimal frames, %ld leaves, %ld nodes, %.1fs;",k,2*k+e,nx.size(),leaves,nodes,(clock()-t)/1e6); for(auto&[s,n]:sh){printf(" ");for(int x:s)printf("%d",x);printf(":%d",n);} puts(""); fflush(stdout);
    if(!nx.empty()){ show(fromkey(*nx.begin())); } if(c>3){ FILE*f=fopen((string(v[3])+to_string(k)).c_str(),"w"); for(auto&K:nx)show(fromkey(K),f); fclose(f);} cur=nx; } }
