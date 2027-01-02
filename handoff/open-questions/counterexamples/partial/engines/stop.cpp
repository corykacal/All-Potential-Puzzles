// Stopper, from the written rules. Room 3x3x3, lid layer z=3 with a hole, air above.
// usage: stop TEXT joint(0/1). Prints finished boxes on paper, how many can be built, and fewest pushes of given one.
#include <bits/stdc++.h>
using namespace std; typedef array<int,3> C; typedef vector<C> B;
B norm(B b){C m={99,99,99};for(auto&c:b)for(int i=0;i<3;i++)m[i]=min(m[i],c[i]);for(auto&c:b)for(int i=0;i<3;i++)c[i]-=m[i];sort(b.begin(),b.end());return b;}
set<B> orient(B b){set<B>s;vector<B>q={norm(b)};s.insert(q[0]);for(size_t h=0;h<q.size();h++)for(int k=0;k<2;k++){B t=q[h];for(auto&c:t)c=k?C{c[0],-c[2],c[1]}:C{-c[1],c[0],c[2]};t=norm(t);if(s.insert(t).second)q.push_back(t);}return s;}
bool hole[3][3];
bool solid(int x,int y,int z){if(z>3)return false;if(z<0||x<0||y<0||x>2||y>2)return true;return z==3&&!hole[x][y];}
int solve(const vector<B>&P,int joint,long&states){int K=P.size();typedef array<signed char,12> S;
  const int OUT=50;S s0{};unordered_map<unsigned long long,int>d;auto key=[&](const S&s){unsigned long long k=0;for(int i=0;i<3*K;i++)k=k*32+(s[i]==OUT?31:s[i]+12);return k;};
  deque<S>q={s0};d[key(s0)]=0;
  auto free=[&](const S&s,int mask){ // moving blocks (mask) vs walls and others
    static thread_local unsigned char g[15][15][24];memset(g,0,sizeof g);
    for(int i=0;i<K;i++)if(s[3*i]!=OUT&&!(mask>>i&1))for(auto&c:P[i]){g[c[0]+s[3*i]+6][c[1]+s[3*i+1]+6][c[2]+s[3*i+2]]=1;}
    for(int i=0;i<K;i++)if(mask>>i&1)for(auto&c:P[i]){int x=c[0]+s[3*i],y=c[1]+s[3*i+1],z=c[2]+s[3*i+2];if(solid(x,y,z))return false;if(x<-6||y<-6||x>8||y>8||z>23)return false;if(g[x+6][y+6][z])return false;}
    return true;};
  const int D[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
  while(q.size()){S s=q.front();q.pop_front();int e=d[key(s)];bool all=true;for(int i=0;i<K;i++)all&=s[3*i]==OUT;if(all){states=d.size();return e;}
    for(int m=1;m<1<<K;m++){if(!joint&&(m&(m-1)))continue;bool bad=false;for(int i=0;i<K;i++)if((m>>i&1)&&s[3*i]==OUT)bad=true;if(bad)continue;
      for(int k=0;k<6;k++){S t=s;for(int n=1;n<10;n++){for(int i=0;i<K;i++)if(m>>i&1)for(int j=0;j<3;j++)t[3*i+j]+=D[k][j];
          bool far=false;if(k<4)for(int i=0;i<K;i++)if(m>>i&1)if(abs(t[3*i+(k>>1)])>4)far=true;if(far||!free(t,m))break;
          bool out=true;for(int i=0;i<K;i++)if(m>>i&1)for(auto&c:P[i])if(c[2]+t[3*i+2]<=7)out=false; // wholly above everything else
          S u=t;if(k==4&&out)for(int i=0;i<K;i++)if(m>>i&1)u[3*i]=u[3*i+1]=u[3*i+2]=OUT;
          bool hi=false;for(int i=0;i<K;i++)if(m>>i&1)for(auto&c:P[i])if(c[2]+t[3*i+2]>11)hi=true;
          if(d.emplace(key(u),e+1).second)q.push_back(u);if(out&&k==4)break;if(hi)break;}}}
    if(d.size()>3000000){states=-1;return -2;}}
  states=d.size();return -1;}
int main(int c,char**v){string T=v[1];int joint=atoi(v[2]);map<char,B>m;int cells=0;for(int i=0;i<36;i++)if(T[i]!='.'){m[T[i]].push_back({i%3,i/3%3,i/9});cells++;if(i>=27)hole[i%3][i/3%3]=1;}
  vector<B>P;for(auto&p:m)P.push_back(p.second);int K=P.size();
  // enumerate finished boxes
  vector<set<B>>O;for(auto&b:P)O.push_back(orient(b));set<vector<B>>fin;vector<B>cur(K);long occ=0;long H=0;for(int x=0;x<3;x++)for(int y=0;y<3;y++)if(hole[x][y])H|=1L<<(27+x+3*y);
  function<void(int,long)>rec=[&](int i,long o){if(i==K){if((o&H)==H)fin.insert(cur);return;}for(auto&b:O[i])for(int x=0;x<3;x++)for(int y=0;y<3;y++)for(int z=0;z<4;z++){long w=0;bool ok=true;B t=b;for(auto&c:t){c[0]+=x;c[1]+=y;c[2]+=z;if(c[2]>3||solid(c[0],c[1],c[2])){ok=false;break;}w|=1L<<(c[0]+3*c[1]+9*c[2]);}if(!ok||(w&o))continue;cur[i]=t;rec(i+1,o|w);}};
  rec(0,0);int built=0;int own=-9;long st,mx=0;int cap=0;for(auto&f:fin){int r=solve(f,joint,st);mx=max(mx,st);if(r==-2)cap++;if(r>=0)built++;if(f==P)own=r;}
  printf("%s joint=%d paper %zu built %d capped %d own %d states<=%ld\n",T.c_str(),joint,fin.size(),built,cap,own,mx);}
