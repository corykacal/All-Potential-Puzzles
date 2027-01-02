#include <bits/stdc++.h>
using namespace std; typedef uint32_t u; typedef uint64_t ull;
// perms of bits for symmetry group of 5-cube : byte tables
static u T[3840][4][256];
int pop(u x){return __builtin_popcount(x);}
bool cf(u A,int n){ for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int v=0;v<(1<<n);v++){ if(v&((1<<a)|(1<<b)|(1<<c)))continue; int s=0; for(int m=0;m<8;m++){int w=v|((m&1)<<a)|(((m>>1)&1)<<b)|(((m>>2)&1)<<c); s+=(A>>w)&1;} if(s==7)return false;} return true;}
int comp[5][32];
bool interosc(u A){ // label of i-edge at v: comp[i][v]
  for(int i=0;i<5;i++){ for(int v=0;v<32;v++)comp[i][v]=-1; int c=0;
    for(int v=0;v<32;v++) if((A>>v&1)&&(A>>(v^(1<<i))&1)&&comp[i][v]<0){ vector<int> st{v}; comp[i][v]=c; while(st.size()){int x=st.back();st.pop_back(); for(int k=0;k<5;k++){int y=x^(1<<k); if((A>>y&1)&&(A>>(y^(1<<i))&1)&&comp[i][y]<0){comp[i][y]=c;st.push_back(y);}}} c++; } }
  for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){ set<pair<int,int>> cr,os; for(int v=0;v<32;v++) if(comp[i][v]>=0&&comp[j][v]>=0){ if(A>>(v^(1<<i)^(1<<j))&1)cr.insert({comp[i][v],comp[j][v]}); else os.insert({comp[i][v],comp[j][v]}); } for(auto&p:os)if(cr.count(p))return true; }
  return false;}
u canon(u A){u b=~0u; for(int g=0;g<3840;g++){u x=T[g][0][A&255]|T[g][1][A>>8&255]|T[g][2][A>>16&255]|T[g][3][A>>24]; if(x<b)b=x;} return b;}
int main(){
  int g=0; vector<int> p{0,1,2,3,4}; do{ for(int s=0;s<32;s++,g++){ int mp[32]; for(int v=0;v<32;v++){int w=0; for(int k=0;k<5;k++) if(v>>k&1) w|=1<<p[k]; mp[v]=w^s;} for(int b=0;b<4;b++)for(int m=0;m<256;m++){u r=0; for(int k=0;k<8;k++)if(m>>k&1) r|=1u<<mp[8*b+k]; T[g][b][m]=r;} } }while(next_permutation(p.begin(),p.end()));
  vector<u> C; vector<u> F(65536),H(65536); 
  for(u A=0;A<65536;A++){ u f=0,t=0;int id=0; for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)for(int v=0;v<16;v++){ if(v&((1<<a)|(1<<b)))continue; int s=(A>>v&1)+(A>>(v|1<<a)&1)+(A>>(v|1<<b)&1)+(A>>(v|1<<a|1<<b)&1); if(s==4)f|=1u<<id; if(s==3)t|=1u<<id; id++;} F[A]=f;H[A]=t; if(cf(A,4))C.push_back(A);}
  // reps of 4-rules
  map<u,int> reps; { vector<int> q{0,1,2,3}; vector<vector<int>> gs; do for(int s=0;s<16;s++){vector<int> m(16); for(int v=0;v<16;v++){int w=0;for(int k=0;k<4;k++)if(v>>k&1)w|=1<<q[k]; m[v]=w^s;} gs.push_back(m);} while(next_permutation(q.begin(),q.end()));
   for(u A:C){ u b=~0u; for(auto&m:gs){u r=0;for(int v=0;v<16;v++)if(A>>v&1)r|=1u<<m[v]; b=min(b,r);} reps[b]++; } }
  fprintf(stderr,"cf4 %zu reps %zu\n",C.size(),reps.size());
  ull lab=0,io=0; unordered_set<u> all,bad; unordered_set<u> seenraw;
  vector<u> L;
  for(auto&r:reps){ u a=r.first; for(u b:C){ if((F[a]&H[b])|(H[a]&F[b]))continue; lab+=r.second; L.push_back(a|b<<16);} }
  fprintf(stderr,"labelled %llu, list %zu\n",lab,L.size());
  FILE*f=fopen("cf5_classes.bin","wb"),*h=fopen("nonspecial.txt","w");
  for(u A:L){ u c=canon(A); if(all.insert(c).second){ fwrite(&c,4,1,f); if(interosc(c)){fprintf(h,"%u\n",c);io++;} } }
  fprintf(stderr,"classes %zu interosc %llu\n",all.size(),io);
}
