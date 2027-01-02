// lift2 n seed out < "profilemask count" lines: builds a chain partition with exactly the given profile counts.
// Ranks are added outward from the middle. At each rank a maximum flow chooses, inside every group of chains
// with the same ranks so far, which chains take the rank. Exit 1 if a flow is not full.
// On a failed rank it steps back one or more ranks and tries again with new random choices.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32;
int n; mt19937_64 R;
static void sub(u32 top,int k,vector<u32>&o){
  int b[32],c=0;for(u32 t=top;t;t&=t-1)b[c++]=t&-t; if(k>c)return; if(!k){o.push_back(0);return;}
  int id[32];for(int i=0;i<k;i++)id[i]=i; while(1){u32 s=0;for(int i=0;i<k;i++)s|=b[id[i]];o.push_back(s);int i=k-1;while(i>=0&&id[i]==c-k+i)i--;if(i<0)break;id[i]++;for(int j=i+1;j<k;j++)id[j]=id[j-1]+1;}
}
int main(int a,char**v){ n=atoi(v[1]);R.seed(atoi(v[2]));u32 F=(1u<<n)-1;int m=n/2;
 map<u32,long> prof;{long p,c;while(scanf("%ld %ld",&p,&c)==2)prof[p]+=c;}
 vector<u32> mid;sub(F,m,mid);size_t W=mid.size();vector<u32> own(1u<<n,~0u),end=mid,built(W,1u<<(m-1)),pos(1u<<n);
 for(size_t i=0;i<W;i++)own[mid[i]]=i;
 vector<int> order;for(int r=m-1;r;r--)order.push_back(r);for(int r=m+1;r<=n;r++)order.push_back(r);
 u32 known=1u<<(m-1); // ranks decided so far
 vector<vector<u32>> he(order.size()),hb(order.size());vector<u32> hk(order.size());int fails=0,limit=a>4?atoi(v[4]):60;
 for(int oi=0;oi<(int)order.size();oi++){int r=order[oi]; if(r==m+1)end=mid; u32 bit=1u<<(r-1);he[oi]=end;hb[oi]=built;hk[oi]=known;
  map<u32,long> need;long tot=0;for(auto&q:prof)if(q.first&bit){need[q.first&known]+=q.second;tot+=q.second;}known|=bit;
  map<u32,int> gid;vector<long> cap;for(auto&q:need){gid[q.first]=cap.size();cap.push_back(q.second);}
  vector<vector<u32>> mem(cap.size());for(size_t i=0;i<W;i++){auto g=gid.find(built[i]);if(g!=gid.end())mem[g->second].push_back(i);}
  vector<u32> sets;sub(F,r,sets);shuffle(sets.begin(),sets.end(),R);if((long)sets.size()!=tot){fprintf(stderr,"rank %d count %ld\n",r,tot);return 2;}
  for(size_t i=0;i<sets.size();i++)pos[sets[i]]=i;
  vector<u32> ch;vector<int> grp;for(size_t g=0;g<mem.size();g++){if((long)mem[g].size()<cap[g]){fputs("group\n",stderr);return 2;}shuffle(mem[g].begin(),mem[g].end(),R);size_t t=min<size_t>(mem[g].size(),4*cap[g]+300);for(size_t i=0;i<t;i++){ch.push_back(mem[g][i]);grp.push_back(g);}}
  // adjacency from sets to chains
  size_t A=sets.size(),B=ch.size(),G=cap.size();vector<u32> e;vector<size_t> st(B+1);vector<u32> deg(A+1,0);
  for(size_t i=0;i<B;i++){st[i]=e.size();u32 x=end[ch[i]];if(r<m)sub(x,r,e);else{size_t z=e.size();sub(F^x,n-r,e);for(;z<e.size();z++)e[z]^=F;}}st[B]=e.size();
  for(u32 s:e)deg[pos[s]+1]++;for(size_t i=0;i<A;i++)deg[i+1]+=deg[i];vector<u32> ad(e.size());{vector<u32> f(deg.begin(),deg.end()-1);for(size_t i=0;i<B;i++)for(size_t q=st[i];q<st[i+1];q++)ad[f[pos[e[q]]]++]=i;}
  for(size_t i=0;i<A;i++)shuffle(ad.begin()+deg[i],ad.begin()+deg[i+1],R);
  vector<u32>().swap(e);
  vector<int> ms(A,-1),mc(B,-1);vector<vector<u32>> used(G);vector<int> up(B,-1);
  auto take=[&](int c){int g=grp[c];up[c]=used[g].size();used[g].push_back(c);};
  auto drop=[&](int c){int g=grp[c];int z=used[g].back();used[g][up[c]]=z;up[z]=up[c];used[g].pop_back();up[c]=-1;};
  size_t M=0;
  for(size_t s=0;s<A;s++)for(size_t q=deg[s];q<deg[s+1];q++){int c=ad[q];if(mc[c]<0&&(long)used[grp[c]].size()<cap[grp[c]]){mc[c]=s;ms[s]=c;take(c);M++;break;}}
  // single source augmentation with lazily cleared marks
  vector<int> sv(A,0),cv(B,0),gv(G,0),pc(B),pg(G),ps(A);int stamp=0;
  // ps[s]: chain that s is released from, pc[c]: set from which chain c was reached, pg[g]: free chain that opened group g
  vector<char> viaGroup(A);
  for(size_t s0=0;s0<A;s0++)if(ms[s0]<0){stamp++;vector<u32> Q{(u32)s0};sv[s0]=stamp;ps[s0]=-1;int fin=-1;
    for(size_t h=0;h<Q.size()&&fin<0;h++){u32 s=Q[h];for(size_t q=deg[s];q<deg[s+1];q++){int c=ad[q];if(cv[c]==stamp)continue;cv[c]=stamp;pc[c]=s;
      if(mc[c]>=0){int t=mc[c];if(sv[t]!=stamp){sv[t]=stamp;ps[t]=c;viaGroup[t]=0;Q.push_back(t);}}
      else{int g=grp[c];if((long)used[g].size()<cap[g]){fin=c;break;}if(gv[g]!=stamp){gv[g]=stamp;pg[g]=c;for(u32 d:used[g]){int t=mc[d];if(sv[t]!=stamp){sv[t]=stamp;ps[t]=d;viaGroup[t]=1;Q.push_back(t);}}}}}}
    if(fin<0){continue;}
    int c=fin;take(c);
    while(1){int s=pc[c];int old=ps[s]; // s moves from old to c
      bool vg=old>=0&&viaGroup[s]; mc[c]=s;ms[s]=c; if(old<0)break;
      if(vg){mc[old]=-1;drop(old);c=pg[grp[old]];take(c);}else c=old;}
    M++;}
  if(M<A){if(++fails>limit){fprintf(stderr,"rank %d: %zu of %zu\n",r,M,A);return 1;}
   int back=min<int>(oi,1+R()%(1+fails%4));oi-=back;end=he[oi];built=hb[oi];known=hk[oi];oi--;continue;}
  for(size_t s=0;s<A;s++){u32 i=ch[ms[s]];own[sets[s]]=i;end[i]=sets[s];built[i]|=bit;}
 }
 map<u32,long> got;for(u32 b:built)got[b]++;for(auto it=prof.begin();it!=prof.end();)if(!it->second)it=prof.erase(it);else ++it;
 if(got!=prof){fputs("profile mismatch\n",stderr);return 3;}
 FILE*f=fopen(v[3],"wb");fwrite(own.data(),4,own.size(),f);fclose(f);fprintf(stderr,"retries %d\n",fails);return 0;}
