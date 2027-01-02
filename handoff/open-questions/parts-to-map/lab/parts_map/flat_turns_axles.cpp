// Connected sets of positions of n parts that each have one freedom, a circle cut into K closed arcs.
// Only some pairs of parts can meet. For each such pair a table says which pairs of arcs are open.
// Theorem and proof: research/universal/flat_turns_map.md, section "Parts on fixed axles".
//   stdin: n K, number of pairs, then for each pair i j and K*K digits, then number of asked states, each n arcs
//   stdout: for each asked state the number of its set (-1 when closed), and the sizes of the sets
#include <cstdio>
#include <vector>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
int main() {
  int n,K,P; cin>>n>>K>>P; struct Pr { int i,j; string t; }; vector<Pr> p(P); vector<vector<int>> of(n);
  for (int k=0;k<P;k++) { cin>>p[k].i>>p[k].j>>p[k].t; of[p[k].i].push_back(k); of[p[k].j].push_back(k); }
  vector<uint64_t> w(n+1,1); for (int i=0;i<n;i++) w[i+1]=w[i]*K;
  vector<bool> seen(w[n],false); int A; cin>>A; vector<vector<int>> ask(A,vector<int>(n)); for (auto&a:ask) for (int&v:a) cin>>v;
  auto open=[&](const int*s,int k){ return p[k].t[s[p[k].i]*K+s[p[k].j]]=='1'; };
  // Arcs and parts are small, so a stack of 64-bit numbers holds the flood. Sets are flooded one by one.
  vector<int> id(A,-2); vector<uint64_t> size, st; 
  auto code=[&](const int*s){ uint64_t c=0; for (int i=0;i<n;i++) c+=w[i]*s[i]; return c; };
  vector<pair<uint64_t,int>> where; for (int a=0;a<A;a++) where.push_back({code(ask[a].data()),a});
  vector<vector<int>> at; // asked states by code, looked up through a small hash
  size_t H=1; while (H<4u*A+16) H*=2; at.resize(H); for (auto&q:where) at[(q.first*0x9E3779B97F4A7C15ull)>>40&(H-1)].push_back(q.second);
  for (int a=0;a<A;a++) { if (id[a]!=-2) continue; bool ok=true; for (int k=0;k<P;k++) ok=ok&&open(ask[a].data(),k); if (!ok) { id[a]=-1; continue; }
    int me=size.size(); size.push_back(0); uint64_t c=code(ask[a].data()); seen[c]=true; st.push_back(c);
    while (!st.empty()) { c=st.back(); st.pop_back(); size[me]++; for (int q:at[(c*0x9E3779B97F4A7C15ull)>>40&(H-1)]) if (code(ask[q].data())==c) id[q]=me;
      int s[16]; uint64_t r=c; for (int i=0;i<n;i++) { s[i]=r%K; r/=K; }
      for (int i=0;i<n;i++) { int o=s[i]; for (int d=-1;d<=1;d+=2) { int v=(o+d+K)%K; uint64_t e=c+w[i]*v-w[i]*o; if (seen[e]) continue; s[i]=v; bool f=true; for (int k:of[i]) if (!open(s,k)) { f=false; break; } if (f) { seen[e]=true; st.push_back(e); } } s[i]=o; } } }
  for (int a=0;a<A;a++) printf("%d ",id[a]); printf("\n"); for (auto v:size) printf("%llu ",(unsigned long long)v); printf("\n");
}
