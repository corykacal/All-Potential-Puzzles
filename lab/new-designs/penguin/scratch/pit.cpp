// Random belly boards: one heavy 2x2, others 1x2,2x1,1x1. BFS in slides (any path of one piece = 1 move).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int W,H; vector<string> B; vector<int> cellid; 
struct P{int w,h;}; 
int main(int c,char**v){ int shape=atoi(v[1]); int secs=atoi(v[2]); int seed=atoi(v[3]); int maxp=atoi(v[4]); int ones=atoi(v[5]);
 vector<vector<string>> S={{"####","####","####",".##."},{".####.","######","######","..##.."},{"####","####","####","####",".##."},{".####.","######","######",".####.","..##.."},{"####","####","####",".##.",".##."},{".####.","######","######","..##..","..##.."},{".##.","####","####","####",".##."}};int mb=atoi(v[6]);
 B=S[shape];H=B.size();W=B[0].size(); int N=W*H; u64 bad=0;int cells=0; for(int i=0;i<N;i++){ if(B[i/W][i%W]!='#')bad|=1ull<<i; else cells++;}
 mt19937 g(seed); auto t0=chrono::steady_clock::now(); int best=0; long tried=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){ tried++;
  // types:0 gold,1 1x2 horizontal(w2h1),2 vertical,3 single
  int pw[4]={2,2,1,1},ph[4]={2,1,2,1}; auto mask=[&](int t,int p){u64 m=0;for(int y=0;y<ph[t];y++)for(int x=0;x<pw[t];x++)m|=1ull<<(p+y*W+x);return m;};
  auto ok=[&](int t,int p){int x=p%W,y=p/W;return x+pw[t]<=W&&y+ph[t]<=H&&!(mask(t,p)&bad);};
  int gx=(W-2)/2; vector<pair<int,int>> ps; ps.push_back({0,gx}); u64 occ=mask(0,gx)|bad; int blanks=mb+g()%2; 
  int free=cells-4; vector<int> order(N);iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),g); int no1=0;
  for(int p:order){ if(free<=blanks)break; if(occ>>p&1)continue; int t=1+g()%(ones?3:2); if(t==3&&no1>=ones)t=1+g()%2; if(t<3&&free-2<blanks)continue; if(!ok(t,p)||(mask(t,p)&occ))continue; if(t==3)no1++; ps.push_back({t,p});occ|=mask(t,p);free-=pw[t]*ph[t];}
  if(free>mb+1||free<mb||(int)ps.size()>maxp)continue; sort(ps.begin(),ps.end());
  int n=ps.size(); vector<int> ty(n);for(int i=0;i<n;i++)ty[i]=ps[i].first; typedef vector<unsigned char> St; St s(n);for(int i=0;i<n;i++)s[i]=ps[i].second;
  auto key=[&](const St&a){string k(a.begin(),a.end());int i=1;while(i<n){int j=i;while(j<n&&ty[j]==ty[i])j++;sort(k.begin()+i,k.begin()+j);i=j;}return k;};
  unordered_map<string,int> D; vector<St> q; q.push_back(s);D[key(s)]=0; int goal=(H-2)*W+gx; int ans=-1; size_t h=0; 
  while(h<q.size()&&ans<0&&q.size()<150000){ St a=q[h++]; int d=D[key(a)]; u64 o=bad; for(int i=0;i<n;i++)o|=mask(ty[i],a[i]);
    for(int i=0;i<n&&ans<0;i++){u64 r=o&~mask(ty[i],a[i]); u64 seen=1ull<<a[i]; vector<int> st={a[i]}; while(st.size()){int p=st.back();st.pop_back(); int x=p%W,y=p/W; int nb[4]={x>0?p-1:-1,x<W-1?p+1:-1,y>0?p-W:-1,y<H-1?p+W:-1}; for(int k=0;k<4;k++)if(nb[k]>=0&&!(seen>>nb[k]&1)&&ok(ty[i],nb[k])&&!(mask(ty[i],nb[k])&r)){seen|=1ull<<nb[k];st.push_back(nb[k]);St b=a;b[i]=nb[k];auto kk=key(b);if(!D.count(kk)){D[kk]=d+1;q.push_back(b);if(i==0&&nb[k]==goal){ans=d+1;break;}}}}}
  }
  if(ans>best){best=ans; printf("moves %d pieces %d blanks %d states>=%zu\n",ans,n,free,q.size()); vector<string> G=B; for(int i=0;i<n;i++){u64 m=mask(ty[i],s[i]);for(int p=0;p<N;p++)if(m>>p&1)G[p/W][p%W]=i==0?'G':char('a'+i-1);} for(auto&r:G){for(char&ch:r)if(ch=='#')ch='_';printf("   %s\n",r.c_str());} fflush(stdout);}
 }
 printf("tried %ld\n",tried);}
