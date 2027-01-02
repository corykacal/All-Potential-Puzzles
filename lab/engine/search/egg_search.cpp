// Egg. Depth and shortest solutions for one set of slice widths. Run: egg_search 6 1122 1122  (steps round, pointed widths, blunt widths)
// Egg analysis: depth in turns, flips needed, shortest-solution count, random-play hitting time, distinct (pebble) state count
#include <bits/stdc++.h>
using namespace std; int U=6; typedef string S;
inline char enc(int t,int s,int o){ return char(1+t+2*(s+8*o)); } inline int ty(char c){return (c-1)&1;} inline int sz(char c){return ((c-1)>>1)&7;} inline int of(char c){return ((c-1)>>1)>>3;}
S build(const string&a,const string&b){ S s; for(char x:a) for(int o=0;o<x-'0';o++) s+=enc(0,x-'0',o); for(char x:b) for(int o=0;o<x-'0';o++) s+=enc(1,x-'0',o); return s; }
S rot(const S&s,int L,int k){ S r=s; for(int i=0;i<U;i++) r[L*U+(i+k)%U]=s[L*U+i]; return r; }
bool can(const S&s){ int h=U/2; return of(s[0])==0&&of(s[h])==0&&of(s[U])==0&&of(s[U+h])==0; }
S flip(const S&s){ S r=s; int h=U/2; for(int i=0;i<h;i++){ char a=s[i],b=s[U+i]; r[U+h-1-i]=enc(ty(a),sz(a),sz(a)-1-of(a)); r[h-1-i]=enc(ty(b),sz(b),sz(b)-1-of(b)); } return r; }
bool solved(const S&s){ bool a=true,b=true; for(int i=0;i<U;i++){ if(ty(s[i])!=0||ty(s[U+i])!=1)a=false; if(ty(s[i])!=1||ty(s[U+i])!=0)b=false;} return a||b; }
string show(const S&s){ string z; for(int L=0;L<2;L++){ for(int i=0;i<U;i++){ char c=s[L*U+i]; if(of(c)==0) z+='|'; z+=ty(c)?'b':'T'; } z+=(L==0?"  /  ":""); } return z; }
int main(int c,char**v){ U=atoi(v[1]); S s0=build(v[2],v[3]); unordered_map<S,int> id; vector<S> st; auto add=[&](const S&s){ auto it=id.find(s); if(it!=id.end()) return it->second; int k=st.size(); id[s]=k; st.push_back(s); return k; }; add(s0); vector<vector<int>> nb; for(size_t i=0;i<st.size();i++){ S s=st[i]; vector<int> n; for(int k=1;k<U;k++){ n.push_back(add(rot(s,0,k))); } for(int k=1;k<U;k++) n.push_back(add(rot(s,1,k))); if(can(s)) n.push_back(add(flip(s))); nb.push_back(n); }
 int N=st.size(); vector<int> d(N,-1),q; vector<double> w(N,0); for(int i=0;i<N;i++) if(solved(st[i])){d[i]=0;w[i]=1;q.push_back(i);} int goals=q.size(); for(size_t h=0;h<q.size();h++){ int a=q[h]; for(int b:nb[a]){ if(d[b]<0){d[b]=d[a]+1;q.push_back(b);} if(d[b]==d[a]+1) w[b]+=w[a]; } } int m=d[q.back()]; map<int,int> L; for(int x:d) L[x]++; printf("U=%d %s/%s states %d goal states %d depth %d  layers:",U,v[2],v[3],N,goals,m); for(auto&p:L) printf(" %d:%d",p.first,p.second); puts(""); int s=-1; for(int i=0;i<N;i++) if(d[i]==m&&(s<0||w[i]<w[s])) s=i; printf("fewest shortest solutions at max depth: %.0f\n",w[s]);
 // random play: alternate? uniform over single clicks + flip
 vector<double> T(N,0),T2(N,0); for(int it=0;it<6000;it++){ double df=0; for(int i=0;i<N;i++){ if(!d[i]){T2[i]=0;continue;} double a=0; int n=0; int idx[4]={0,U-2,U-1,2*U-3}; for(int j:idx){ a+=T[nb[i][j]]; n++; } if((int)nb[i].size()>2*(U-1)){ a+=T[nb[i].back()]; n++; } T2[i]=1+a/n; df=max(df,fabs(T2[i]-T[i])); } swap(T,T2); if(df<1e-2) break; } printf("random clicks expected from hardest start: %.0f\n",T[s]);
 int cur=s,step=0,fl=0; while(true){ printf("%2d %s%s\n",step++,show(st[cur]).c_str(),d[cur]?"":"  WHOLE"); if(!d[cur]) break; for(int b:nb[cur]) if(d[b]==d[cur]-1){ cur=b; break; } } }
