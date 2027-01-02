// Shortest fixed list of one-step tilts that passes the exit in every m x n maze (CEGAR + BFS with pair bounds)
// usage: uni m n mode treesonly maxstates    mode: 0 corner->opposite corner, 1 corner->every cell, 2 every start->every cell, 3 corner->adjacent corner along row (NE), 4 corner-> SW
#include <bits/stdc++.h>
using namespace std;
typedef unsigned char u8; typedef unsigned long long u64;
int m,n,N,E; int dr[4]={0,0,1,-1},dc[4]={1,-1,0,0}; const char*L="RLDU";
struct T{int mz; u8 s,g;};
vector<array<u8,4>> nxtOf(int mz){ // edges: horizontal first
  vector<array<u8,4>> t(N); int e=0; 
  for(int i=0;i<N;i++)for(int d=0;d<4;d++)t[i][d]=i;
  for(int r=0;r<m;r++)for(int c=0;c+1<n;c++,e++)if(mz>>e&1){t[r*n+c][0]=r*n+c+1;t[r*n+c+1][1]=r*n+c;}
  for(int r=0;r+1<m;r++)for(int c=0;c<n;c++,e++)if(mz>>e&1){t[r*n+c][2]=r*n+c+n;t[r*n+c+n][3]=r*n+c;}
  return t;}
bool isforest(int mz){vector<int>p(N);iota(p.begin(),p.end(),0);function<int(int)>f=[&](int x){return p[x]==x?x:p[x]=f(p[x]);};int e=0;
  for(int r=0;r<m;r++)for(int c=0;c+1<n;c++,e++)if(mz>>e&1){int a=f(r*n+c),b=f(r*n+c+1);if(a==b)return false;p[a]=b;}
  for(int r=0;r+1<m;r++)for(int c=0;c<n;c++,e++)if(mz>>e&1){int a=f(r*n+c),b=f(r*n+c+n);if(a==b)return false;p[a]=b;}
  return true;}
int main(int c,char**v){m=atoi(v[1]);n=atoi(v[2]);int mode=atoi(v[3]);int trees=atoi(v[4]);size_t cap=atoll(v[5]);N=m*n;E=m*(n-1)+(m-1)*n;
  vector<T> all; vector<vector<array<u8,4>>> tb(1<<E);
  for(int z=0;z<(1<<E);z++){ if(trees&&!isforest(z))continue; tb[z]=nxtOf(z);
    vector<int> comp(N,-1);int k=0;for(int i=0;i<N;i++)if(comp[i]<0){vector<int>st{i};comp[i]=k;while(st.size()){int x=st.back();st.pop_back();for(int d=0;d<4;d++){int y=tb[z][x][d];if(comp[y]<0){comp[y]=k;st.push_back(y);}}}k++;}
    for(int s=0;s<N;s++)for(int g=0;g<N;g++)if(s!=g&&comp[s]==comp[g]){
      bool ok= mode==0?(s==0&&g==N-1):mode==1?(s==0):mode==2?true:mode==3?(s==0&&g==n-1):(s==0&&g==N-n);
      if(!ok)continue;
      // skip if unreachable cells irrelevant: normalise: keep only mazes where all edges outside comp(s) are closed
      bool norm=true;for(int x=0;x<N&&norm;x++)if(comp[x]!=comp[s])for(int d=0;d<4;d++)if(tb[z][x][d]!=x)norm=false;
      if(norm)all.push_back({z,(u8)s,(u8)g});}}
  fprintf(stderr,"cases %zu\n",all.size());
  vector<T> K; mt19937 rng(1);
  auto run=[&](const string&w,const T&t){int p=t.s;for(char ch:w){p=tb[t.mz][p][(int)ch];if(p==t.g)return true;}return false;};
  string best;
  int iter=0;
  while(true){ iter++;
    // solve K exactly
    int k=K.size(); string w; bool done=false;
    if(k){
      typedef string S; S s0(k,0);for(int i=0;i<k;i++)s0[i]=K[i].s;
      // pair tables
      const int INF=255; vector<vector<u8>> pt; vector<pair<int,int>> pr;
      for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){pr.push_back({i,j});vector<u8>D(N*N,INF);D[K[i].g*N+K[j].g]=0;
        bool ch=true;auto st=[&](int q,int p,int d){return p==K[q].g?p:(int)tb[K[q].mz][p][d];};
        // reverse BFS by iteration
        for(int lev=0;ch;lev++){ch=false;for(int a=0;a<N;a++)for(int b=0;b<N;b++)if(D[a*N+b]==INF)for(int d=0;d<4;d++)if(D[st(i,a,d)*N+st(j,b,d)]==lev){D[a*N+b]=lev+1;ch=true;break;}}
        pt.push_back(D);}
      if(k==1){pr.push_back({0,0});vector<u8>D(N*N,INF);D[K[0].g*N+K[0].g]=0;bool ch=true;for(int lev=0;ch;lev++){ch=false;for(int a=0;a<N;a++)if(D[a*N+a]==INF)for(int d=0;d<4;d++){int q=tb[K[0].mz][a][d];if(D[q*N+q]==lev){D[a*N+a]=lev+1;ch=true;break;}}}pt.push_back(D);}
      auto h=[&](const S&s){int b=0;for(size_t q=0;q<pr.size();q++){int x=pt[q][(u8)s[pr[q].first]*N+(u8)s[pr[q].second]];if(x>b)b=x;}return b;};
      // A* by f-layers: buckets
      unordered_map<S,pair<u8,u8>> seen; // g, move
      vector<vector<S>> B(400); seen.reserve(1<<20);
      B[h(s0)].push_back(s0);seen[s0]={0,9};
      for(int f=0;f<400&&!done;f++){ for(size_t i=0;i<B[f].size();i++){S s=B[f][i];int g=seen[s].first;
          if(h(s)+g<f)continue; // closed with better f
          bool fin=true;for(int q=0;q<k;q++)if((u8)s[q]!=K[q].g){fin=false;break;}
          if(fin){ // reconstruct by predecessor search using stored parent move is not invertible; store via forward map
            done=true; best=s; 
            // reconstruct: BFS backwards over seen: find chain
            string path; S cur=s; int cg=g; 
            // build list of states by g
            vector<vector<const S*>> by(g+1);for(auto&x:seen)if(x.second.first<=g)by[x.second.first].push_back(&x.first);
            for(int t=g-1;t>=0;t--){bool ok=false;for(auto*ps:by[t]){for(int d=0;d<4&&!ok;d++){S r=*ps;for(int q=0;q<k;q++)if((u8)r[q]!=K[q].g)r[q]=tb[K[q].mz][(u8)r[q]][d];if(r==cur){path.push_back(d);cur=*ps;ok=true;}}if(ok)break;}if(!ok){fprintf(stderr,"recon fail\n");return 1;}}
            reverse(path.begin(),path.end());w=path;break;}
          for(int d=0;d<4;d++){S r=s;for(int q=0;q<k;q++)if((u8)r[q]!=K[q].g)r[q]=tb[K[q].mz][(u8)r[q]][d];if(r==s)continue;
            auto it=seen.find(r);if(it!=seen.end()&&it->second.first<=g+1)continue;seen[r]={(u8)(g+1),(u8)d};B[max(f,g+1+h(r))].push_back(r);}
          if(seen.size()>cap){printf("CAP lower bound %d with %d cases\n",f,k);return 0;}
        } vector<S>().swap(B[f]);}
      fprintf(stderr,"iter %d k=%d len=%zu states=%zu\n",iter,k,w.size(),seen.size());
    }
    // find failing cases
    vector<int> bad;for(size_t i=0;i<all.size();i++)if(!run(w,all[i]))bad.push_back(i);
    if(bad.empty()){printf("OPTIMAL m=%d n=%d mode=%d trees=%d length=%zu cases=%zu core=%d word=",m,n,mode,trees,w.size(),all.size(),k);for(char ch:w)putchar(L[(int)ch]);puts("");return 0;}
    // choose the failing case that is worst for the word: max remaining distance
    int bi=-1,bd=-1;for(int q=0;q<400;q++){int i=bad[rng()%bad.size()];const T&t=all[i];int p=t.s;for(char ch:w)p=tb[t.mz][p][(int)ch];
      vector<int>D(N,-1);D[p]=0;deque<int>Q{p};while(Q.size()){int x=Q.front();Q.pop_front();for(int d=0;d<4;d++){int y=tb[t.mz][x][d];if(D[y]<0){D[y]=D[x]+1;Q.push_back(y);}}}
      if(D[t.g]>bd){bd=D[t.g];bi=i;}}
    K.push_back(all[bi]);
  }}
