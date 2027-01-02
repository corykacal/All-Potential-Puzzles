// sealed box X*Y*Z, full roll, door in the outer wall. maximise silent list / open solution, no traps.
// usage: toy X Y Z seconds seed   (exhaustive if edges<=12)
#include <bits/stdc++.h>
using namespace std; int X,Y,Z,N,E,nd; typedef unsigned u32; typedef unsigned long long u64;
const char*L="RLDUFB"; vector<array<int,3>> ed; mt19937_64 rng;
int id(int x,int y,int z){return (z*Y+y)*X+x;}
struct Box{u64 w; int g,d;};
struct R{int open,sil,cl,di;};
int nx[30][6],ds[30][6],ro[30][6];
bool setup(const Box&b,int&open){for(int i=0;i<=N;i++)for(int d=0;d<6;d++)nx[i][d]=i;for(int e=0;e<E;e++)if(b.w>>e&1){nx[ed[e][0]][ed[e][2]]=ed[e][1];nx[ed[e][1]][ed[e][2]^1]=ed[e][0];}
 nx[b.g][b.d]=N; for(int i=0;i<=N;i++)for(int d=0;d<nd;d++){int x=i,k=0;while(nx[x][d]!=x&&x!=N)x=nx[x][d],k++;ro[i][d]=x;ds[i][d]=k;}
 vector<int>D(N+1,-1);D[N]=0;int got=1;for(int lev=1;;lev++){bool ch=false;for(int i=0;i<N;i++)if(D[i]<0)for(int d=0;d<nd;d++)if(D[ro[i][d]]==lev-1){D[i]=lev;got++;ch=true;break;}if(!ch){open=lev-1;break;}}
 return got==N+1;}
int silent(int cap,string*w=0){unordered_map<u32,pair<u32,char>> seen;u32 f=(1u<<N)-1;vector<u32>cur{f};seen[f]={0,0};int k=0;while(cur.size()){vector<u32>n2;for(u32 B:cur)for(int d=0;d<nd;d++){u32 r=0;for(u32 b=B;b;b&=b-1){int t=ro[__builtin_ctz(b)][d];if(t!=N)r|=1u<<t;}if(seen.count(r))continue;seen[r]={B,(char)d};if(!r){if(w){u32 x=r;while(x!=f){w->push_back(L[(int)seen[x].second]);x=seen[x].first;}reverse(w->begin(),w->end());}return k+1;}n2.push_back(r);}cur=n2;k++;if((int)seen.size()>cap)return -k;}return -99;}
int sound(bool dist){ // least worst case, sets reachable
 u32 f=(1u<<N)-1;unordered_map<u32,int> at;vector<u32>S{f};at[f]=0;vector<vector<vector<int>>> sp;
 for(size_t h=0;h<S.size();h++){if(S.size()>400000)return -1;sp.emplace_back(nd);u32 B=S[h];if(!B)continue;for(int d=0;d<nd;d++){u32 im[30]={0};for(u32 b=B;b;b&=b-1){int i=__builtin_ctz(b);if(ro[i][d]==N)continue;im[dist?ds[i][d]:ds[i][d]>0]|=1u<<ro[i][d];}for(int q=0;q<30;q++)if(im[q]){auto it=at.find(im[q]);int p;if(it==at.end()){p=S.size();at[im[q]]=p;S.push_back(im[q]);}else p=it->second;sp[h][d].push_back(p);}}}
 vector<int>D(S.size(),999);for(int lev=0;;lev++){vector<int>add;for(size_t h=0;h<S.size();h++)if(D[h]==999)for(int d=0;d<nd;d++){bool ok=true;for(int p:sp[h][d])if(D[p]>=lev){ok=false;break;}if(ok){add.push_back(h);break;}}if(add.empty()&&lev>0)return -2;for(int h:add)D[h]=lev+1;if(D[0]<999)return D[0];}}
string pic(const Box&b){ostringstream o;for(int z=0;z<Z;z++){for(int y=0;y<Y;y++){string a,c;for(int x=0;x<X;x++){int i=id(x,y,z);bool up=Z>1&&z+1<Z&&nx[i][4]!=i;a+=i==b.g?(up?'&':'G'):(up?'^':'o');a+=(x+1<X&&nx[i][0]!=i)?'-':' ';c+=(y+1<Y&&nx[i][2]!=i)?"| ":"  ";}o<<"  "<<a<<"\n";if(y+1<Y)o<<"  "<<c<<"\n";}o<<"\n";}return o.str();}
int main(int c,char**v){X=atoi(v[1]);Y=atoi(v[2]);Z=atoi(v[3]);double sec=atof(v[4]);rng.seed(atoi(v[5]));N=X*Y*Z;nd=Z>1?6:4;
 for(int z=0;z<Z;z++)for(int y=0;y<Y;y++)for(int x=0;x<X;x++){if(x+1<X)ed.push_back({id(x,y,z),id(x+1,y,z),0});if(y+1<Y)ed.push_back({id(x,y,z),id(x,y+1,z),2});if(z+1<Z)ed.push_back({id(x,y,z),id(x,y,z+1),4});}E=ed.size();
 vector<pair<int,int>> doors;for(int z=0;z<Z;z++)for(int y=0;y<Y;y++)for(int x=0;x<X;x++){int i=id(x,y,z);if(x==X-1)doors.push_back({i,0});if(x==0)doors.push_back({i,1});if(y==Y-1)doors.push_back({i,2});if(y==0)doors.push_back({i,3});if(Z>1){if(z==Z-1)doors.push_back({i,4});if(z==0)doors.push_back({i,5});}}
 auto report=[&](const Box&b){int o;setup(b,o);string w;int s=silent(3000000,&w);int cl=sound(false),di=sound(true);printf("box %dx%dx%d seed %llu door cell %d side %c open %d silent %d click %d distance %d list %s\n%s",X,Y,Z,(unsigned long long)b.w,b.g,L[b.d],o,s,cl,di,w.c_str(),pic(b).c_str());fflush(stdout);};
 if(E<=12){map<int,pair<int,Box>> best;long good=0,tot=0;pair<double,Box> br{0,{}};for(u64 w=0;w<(1ull<<E);w++)for(auto&d:doors){Box b{w,d.first,d.second};int o;tot++;if(!setup(b,o))continue;good++;int s=silent(1<<30);auto&p=best[o];if(s>p.first)p={s,b};}
  printf("boxes %ld without trap %ld\n",tot,good);for(auto&x:best){report(x.second.second);}return 0;}
 double goal=c>6?atof(v[6]):0;(void)goal;
 auto score=[&](const Box&b)->double{int o;if(!setup(b,o))return -1;int s=silent(200000);if(s<0)return -s+0.5;return s+ (goal?-goal*o:0);};
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};double top=-1e9;
 while(el()<sec){Box b;double s;do{b.w=0;for(int e=0;e<E;e++)if(rng()%100<55)b.w|=1ull<<e;auto d=doors[rng()%doors.size()];b.g=d.first;b.d=d.second;s=score(b);}while(s==-1);
  double T=1.0;int lim=4000;for(int it=0;it<lim&&el()<sec;it++){Box q=b;int k=1+rng()%3;while(k--)q.w^=1ull<<(rng()%E);if(rng()%10==0){auto d=doors[rng()%doors.size()];q.g=d.first;q.d=d.second;}double r=score(q);if(r==-1)continue;T=1.0*(1-it/(double)lim)+0.01;if(r>=s||exp((r-s)/T)*1e9>rng()%1000000000){b=q;s=r;if(s>top){top=s;report(b);}}}}
}
