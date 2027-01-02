// every maze with k cells (any shape, any inner walls) up to symmetry: tilts to know the place, and smallest traps.
// usage: cells k dim
#include <bits/stdc++.h>
using namespace std; int K,DM; typedef array<int,3> P; 
int dv[6][3]={{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}};
set<vector<P>> animals; vector<array<int,6>> syms; 
vector<P> norm(vector<P> a){P lo=a[0];for(auto&p:a)for(int i=0;i<3;i++)lo[i]=min(lo[i],p[i]);for(auto&p:a)for(int i=0;i<3;i++)p[i]-=lo[i];sort(a.begin(),a.end());return a;}
vector<P> canon(const vector<P>&a){vector<P> best;int perm[3]={0,1,2};do{if(DM==2&&perm[2]!=2)continue;for(int s=0;s<(1<<DM);s++){vector<P>b=a;for(size_t i=0;i<a.size();i++)for(int j=0;j<3;j++)b[i][j]=(s>>j&1?-1:1)*a[i][perm[j]];b=norm(b);if(best.empty()||b<best)best=b;}}while(next_permutation(perm,perm+3));return best;}
typedef vector<array<int,6>> Tab; int nd;
unsigned char Dp[3][1<<12];
template<class T> int solve(const Tab&nx,const Tab&an,int top,bool know,unsigned char*D){int F=1<<K;static vector<array<vector<int>,6>> sp;sp.resize(F);memset(D,255,F);
 // only reachable sets are needed: lazy closure from top
 vector<int> L; static vector<int> mark; static int stamp=0; mark.resize(1<<12); stamp++; L.push_back(top);mark[top]=stamp;
 for(size_t h=0;h<L.size();h++){int B=L[h];if(know?__builtin_popcount(B)<=1:B==0){D[B]=0;continue;}
  for(int d=0;d<nd;d++){int key[16],img[16],k=0;for(int b=B;b;b&=b-1){int i=__builtin_ctz(b);if(nx[i][d]<0)continue;int a=an[i][d],q=0;for(;q<k&&key[q]!=a;q++);if(q==k){key[k]=a;img[k++]=0;}img[q]|=1<<nx[i][d];}
   sp[B][d].assign(img,img+k);for(int q=0;q<k;q++)if(mark[img[q]]!=stamp){mark[img[q]]=stamp;L.push_back(img[q]);}}}
 bool ch=true;for(int lev=1;ch;lev++){ch=false;vector<int>add;for(int B:L)if(D[B]==255)for(int d=0;d<nd;d++){bool ok=true;for(int x:sp[B][d])if(D[x]>lev-1){ok=false;break;}if(ok){add.push_back(B);break;}}for(int B:add)D[B]=lev;ch=!add.empty();}
 return D[top];}
int main(int c,char**v){K=atoi(v[1]);DM=atoi(v[2]);bool traps=c>3;bool stops=c>4;nd=2*DM;set<vector<P>> cur{{P{0,0,0}}};
 for(int k=1;k<K;k++){set<vector<P>> nw;for(auto&a:cur)for(auto&p:a)for(int d=0;d<nd;d++){P q{p[0]+dv[d][0],p[1]+dv[d][1],p[2]+dv[d][2]};if(find(a.begin(),a.end(),q)!=a.end())continue;auto b=a;b.push_back(q);nw.insert(canon(b));}cur=nw;}
 long cnt=0;map<array<int,3>,pair<long,string>> T1,T2,TR;int full=(1<<K)-1;
 for(auto&a:cur){map<P,int> id;for(int i=0;i<K;i++)id[a[i]]=i;vector<array<int,3>> ed;for(int i=0;i<K;i++)for(int d=0;d<nd;d+=2){P q{a[i][0]+dv[d][0],a[i][1]+dv[d][1],a[i][2]+dv[d][2]};auto it=id.find(q);if(it!=id.end())ed.push_back({i,it->second,d});}
  for(int z=0;z<(1<<ed.size());z++){ if(__builtin_popcount(z)<K-1)continue; Tab t(K);for(int i=0;i<K;i++)for(int d=0;d<6;d++)t[i][d]=i;for(size_t e=0;e<ed.size();e++)if(z>>e&1){t[ed[e][0]][ed[e][2]]=ed[e][1];t[ed[e][1]][ed[e][2]+1]=ed[e][0];}
   int seen=1;vector<int>st{0};while(st.size()){int x=st.back();st.pop_back();for(int d=0;d<nd;d++)if(!(seen>>t[x][d]&1)){seen|=1<<t[x][d];st.push_back(t[x][d]);}}if(seen!=full)continue;cnt++;
   auto show=[&](int g){string s;int mx[3]={0,0,0};for(auto&p:a)for(int i=0;i<3;i++)mx[i]=max(mx[i],p[i]);ostringstream o;for(int zz=0;zz<=mx[2];zz++){o<<"  level "<<zz<<"\n";for(int y=0;y<=mx[1];y++){string r1,r2;for(int x=0;x<=mx[0];x++){auto it=id.find(P{x,y,zz});if(it==id.end()){r1+="# ";r2+="  ";}else{int i=it->second;r1+=(i==g?'G':'o');r1+=(t[i][0]!=i?'-':' ');r2+=(t[i][2]!=i?'|':' ');r2+=' ';if(DM==3&&t[i][4]!=i)r1[r1.size()-2]=(i==g?'G':'^');}}o<<"    "<<r1<<"\n";if(y<mx[1])o<<"    "<<r2<<"\n";}}return o.str();};
   Tab z0(K),f(K),ro(K),ds(K),rf(K);for(int i=0;i<K;i++)for(int d=0;d<nd;d++){z0[i][d]=0;f[i][d]=t[i][d]!=i;int x=i,k=0;while(t[x][d]!=x)x=t[x][d],k++;ro[i][d]=x;ds[i][d]=k;rf[i][d]=k>0;}
   if(!traps){
   {array<int,3>r={solve<int>(t,z0,full,true,Dp[0]),solve<int>(t,f,full,true,Dp[0]),0};auto&p=T1[r];if(!p.first++)p.second=show(-1);}
   {array<int,3>r={solve<int>(ro,z0,full,true,Dp[0]),solve<int>(ro,rf,full,true,Dp[0]),solve<int>(ro,ds,full,true,Dp[0])};auto&p=T2[r];if(!p.first++)p.second=show(-1);}
   } else for(int g=0;g<K;g++)for(int over=0;over<2;over++){Tab q=ro;for(int i=0;i<K;i++)for(int d=0;d<nd;d++){if(i==g){q[i][d]=-1;continue;}if(over){int x=i;while(t[x][d]!=x){x=t[x][d];if(x==g){q[i][d]=-1;break;}}}else if(ro[i][d]==g)q[i][d]=-1;}
     int W=1<<g;bool ch=true;while(ch){ch=false;for(int i=0;i<K;i++)if(!(W>>i&1))for(int d=0;d<nd;d++)if(q[i][d]<0||(W>>q[i][d]&1)){W|=1<<i;ch=true;break;}}
     int S=W&~(1<<g);if(S==(full&~(1<<g))||!S)continue; if(stops){int R=0;for(int j=0;j<K;j++)if(j!=g)for(int d=0;d<nd;d++)if(q[j][d]>=0&&q[j][d]!=j)R|=1<<q[j][d];S&=R;if(!S)continue;}
     const Tab*an[3]={&z0,&rf,&ds};
     if(solve<int>(q,z0,S,false,Dp[0])!=255)continue;
     {array<int,3>r={0,0,over};auto&p=TR[r];if(!p.first++)p.second=show(g);}
     int b1=99,b2=99,x1=0,x2=0;
     for(int X=S;X;X=(X-1)&S){int pc=__builtin_popcount(X);if(pc>=b1&&pc>=b2)continue; if(solve<int>(q,z0,X,false,Dp[0])!=255)continue; bool cl=solve<int>(q,rf,X,false,Dp[1])!=255; if(cl){if(pc<b1)b1=pc,x1=X;} else if(pc<b2&&solve<int>(q,ds,X,false,Dp[2])!=255)b2=pc,x2=X;}
     if(b1<99){array<int,3>r={1,b1,over};auto&p=TR[r];if(!p.first++){p.second=show(g)+" starts";for(int i=0;i<K;i++)if(x1>>i&1)p.second+=" ("+to_string(a[i][0])+","+to_string(a[i][1])+")";p.second+="\n";}}
     if(b2<99){array<int,3>r={2,b2,over};auto&p=TR[r];if(!p.first++){p.second=show(g)+" starts";for(int i=0;i<K;i++)if(x2>>i&1)p.second+=" ("+to_string(a[i][0])+","+to_string(a[i][1])+")";p.second+="\n";}}}
  }}
 printf("== %d cells dim %d shapes %zu mazes %ld\n",K,DM,cur.size(),cnt);
 for(auto&x:T1)printf("one step silent %d click %d : %ld\n%s",x.first[0],x.first[1],x.second.first,(x.first[0]>=x.first[1]+2||x.first==T1.rbegin()->first)?x.second.second.c_str():"");
 for(auto&x:T2)printf("full roll silent %d click %d dist %d : %ld\n%s",x.first[0],x.first[1],x.first[2],x.second.first,(x.first[0]>=x.first[1]+2||x.first[1]>x.first[2])?x.second.second.c_str():"");
 for(auto&x:TR)printf("trap kind %d (0 silent fails, 1 click saves, 2 distance saves) starts %d over=%d : %ld\n%s",x.first[0],x.first[1],x.first[2],x.second.first,x.second.second.c_str());
}
