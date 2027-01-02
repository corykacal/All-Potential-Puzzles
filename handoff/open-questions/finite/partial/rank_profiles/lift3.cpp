// lift3 n seed out [retries] < "profilemask count" lines (bit r-1 of a mask stands for rank r)
// Builds a partition of the nonempty subsets of n labels into chains with exactly the given profile counts.
// Ranks below the middle are threaded upward: every set starts a chain or receives the chain of a smaller set,
// by one matching per rank. Ranks above the middle are then added one by one: a flow chooses, among the chains with
// the same ranks so far, which of them take the next rank. A failed rank is repeated after stepping back.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32; typedef vector<u32> V;
int n; mt19937_64 R;
static void sub(u32 top,int k,V&o){
  int b[32],c=0;for(u32 t=top;t;t&=t-1)b[c++]=t&-t; if(k>c)return; if(!k){o.push_back(0);return;}
  int id[32];for(int i=0;i<k;i++)id[i]=i;
  while(1){u32 s=0;for(int i=0;i<k;i++)s|=b[id[i]];o.push_back(s);int i=k-1;while(i>=0&&id[i]==c-k+i)i--;if(i<0)break;id[i]++;for(int j=i+1;j<k;j++)id[j]=id[j-1]+1;}
}
// Match every left vertex to a right vertex, at most cap[g] right vertices of each group. adj of left i: ad[st[i]..st[i+1]).
static size_t match(size_t A,size_t B,const vector<size_t>&st,const V&ad,const vector<int>&grp,const vector<long>&cap,vector<int>&ms){
  size_t G=cap.size();ms.assign(A,-1);vector<int> mc(B,-1),up(B,-1);vector<V> used(G);
  auto take=[&](int c){int g=grp[c];up[c]=used[g].size();used[g].push_back(c);};
  auto drop=[&](int c){int g=grp[c];int z=used[g].back();used[g][up[c]]=z;up[z]=up[c];used[g].pop_back();up[c]=-1;};
  size_t M=0;
  for(size_t s=0;s<A;s++)for(size_t q=st[s];q<st[s+1];q++){int c=ad[q];if(mc[c]<0&&(long)used[grp[c]].size()<cap[grp[c]]){mc[c]=s;ms[s]=c;take(c);M++;break;}}
  vector<int> sv(A,0),cv(B,0),gv(G,0),pc(B),pg(G),ps(A);vector<char> via(A);int stamp=0;
  for(size_t s0=0;s0<A;s0++)if(ms[s0]<0){stamp++;V Q{(u32)s0};sv[s0]=stamp;ps[s0]=-1;int fin=-1;
    for(size_t h=0;h<Q.size()&&fin<0;h++){u32 s=Q[h];for(size_t q=st[s];q<st[s+1];q++){int c=ad[q];if(cv[c]==stamp)continue;cv[c]=stamp;pc[c]=s;
      if(mc[c]>=0){int t=mc[c];if(sv[t]!=stamp){sv[t]=stamp;ps[t]=c;via[t]=0;Q.push_back(t);}}
      else{int g=grp[c];if((long)used[g].size()<cap[g]){fin=c;break;}
        if(gv[g]!=stamp){gv[g]=stamp;pg[g]=c;for(u32 d:used[g]){int t=mc[d];if(sv[t]!=stamp){sv[t]=stamp;ps[t]=d;via[t]=1;Q.push_back(t);}}}}}}
    if(fin<0)continue;
    int c=fin;take(c);
    while(1){int s=pc[c],old=ps[s];bool vg=old>=0&&via[s];mc[c]=s;ms[s]=c;if(old<0)break;
      if(vg){mc[old]=-1;drop(old);c=pg[grp[old]];take(c);}else c=old;}
    M++;}
  return M;
}
int main(int a,char**v){ n=atoi(v[1]);R.seed(atoi(v[2]));int limit=a>4?atoi(v[4]):60,fails=0;u32 F=(1u<<n)-1;int m=n/2;u32 low=(1u<<m)-1;
 map<u32,long> prof;{long p,c;while(scanf("%ld %ld",&p,&c)==2)if(c)prof[p]+=c;}
 vector<V> L(n+1);for(int r=1;r<=n;r++)sub(F,r,L[r]);size_t W=L[m].size();V pos(1u<<n);for(auto&l:L)for(size_t i=0;i<l.size();i++)pos[l[i]]=i;
 map<u32,long> down;for(auto&q:prof)down[q.first&low]+=q.second;
 // phase 1: lab[x] = ranks below and at the middle of the chain through x, nxt[x] = next set on it
 V lab(1u<<n,0),nxt(1u<<n,0);vector<V> wait(n+1);
 for(int s=1;s<=m;s++){ 
   for(u32 x:L[s])lab[x]=0;
   V in;if(s>1)for(int r=1;r<s;r++)for(u32 x:L[r])if(lab[x]>>(s-1)&1&&!((lab[x]&((1u<<(s-1))-1))>>r))in.push_back(x);
   if(!in.empty()){shuffle(in.begin(),in.end(),R);vector<size_t> st{0};V ad;for(u32 x:in){int k=__builtin_popcount(x);size_t z=ad.size();sub(F^x,s-k,ad);for(size_t q=z;q<ad.size();q++)ad[q]=pos[ad[q]|x];shuffle(ad.begin()+z,ad.end(),R);st.push_back(ad.size());}
     vector<int> ms;size_t M=match(in.size(),L[s].size(),st,ad,vector<int>(L[s].size(),0),{(long)L[s].size()},ms);
     if(M<in.size()){if(++fails>limit){fprintf(stderr,"threading rank %d: %zu of %zu\n",s,M,in.size());return 1;}s=max(0,s-1-(int)(R()%(1+fails%4)));continue;}
     for(size_t i=0;i<in.size();i++){u32 y=L[s][ms[i]];nxt[in[i]]=y;lab[y]=lab[in[i]];}}
   V st;for(auto&q:down)if(__builtin_ctz(q.first)==s-1)st.insert(st.end(),q.second,q.first);shuffle(st.begin(),st.end(),R);
   size_t z=0;for(u32 x:L[s])if(!lab[x]){if(z==st.size()){fputs("counts\n",stderr);return 2;}lab[x]=st[z++];}
   if(z!=st.size()){fputs("counts\n",stderr);return 2;}
 }
 V own(1u<<n,~0u),end=L[m],built(W);for(size_t i=0;i<W;i++){own[L[m][i]]=i;built[i]=lab[L[m][i]];}
 for(int r=m-1;r;r--)for(u32 x:L[r])own[x]=own[nxt[x]];
 vector<V> he(n+1),hb(n+1);
 for(int r=m+1;r<=n;r++){u32 bit=1u<<(r-1),known=bit-1;he[r]=end;hb[r]=built;
  map<u32,long> need;for(auto&q:prof)if(q.first&bit)need[q.first&known]+=q.second;
  map<u32,int> gid;vector<long> cap;for(auto&q:need){gid[q.first]=cap.size();cap.push_back(q.second);}
  vector<V> mem(cap.size());for(size_t i=0;i<W;i++){auto g=gid.find(built[i]);if(g!=gid.end())mem[g->second].push_back(i);}
  V sets=L[r];shuffle(sets.begin(),sets.end(),R);V at(1u<<n);for(size_t i=0;i<sets.size();i++)at[sets[i]]=i;
  V ch;vector<int> grp;for(size_t g=0;g<mem.size();g++){if((long)mem[g].size()<cap[g]){fputs("group\n",stderr);return 2;}shuffle(mem[g].begin(),mem[g].end(),R);size_t t=min<size_t>(mem[g].size(),4*cap[g]+300);for(size_t i=0;i<t;i++){ch.push_back(mem[g][i]);grp.push_back(g);}}
  size_t A=sets.size(),B=ch.size();V e;vector<size_t> sb(B+1),st(A+1,0);
  for(size_t i=0;i<B;i++){sb[i]=e.size();u32 x=end[ch[i]];sub(F^x,n-r,e);for(size_t z=sb[i];z<e.size();z++)e[z]^=F;}sb[B]=e.size();
  for(u32 s:e)st[at[s]+1]++;
  for(size_t i=0;i<A;i++)st[i+1]+=st[i];
  V ad(e.size());{vector<size_t> f(st.begin(),st.end()-1);for(size_t i=0;i<B;i++)for(size_t q=sb[i];q<sb[i+1];q++)ad[f[at[e[q]]]++]=i;}
  V().swap(e);for(size_t i=0;i<A;i++)shuffle(ad.begin()+st[i],ad.begin()+st[i+1],R);
  vector<int> ms;size_t M=match(A,B,st,ad,grp,cap,ms);
  if(M<A){if(++fails>limit){fprintf(stderr,"rank %d: %zu of %zu\n",r,M,A);return 1;}
   r=max(m+1,r-1-(int)(R()%(1+fails%4)));end=he[r];built=hb[r];r--;continue;}
  for(size_t s=0;s<A;s++){u32 i=ch[ms[s]];own[sets[s]]=i;end[i]=sets[s];built[i]|=bit;}
 }
 map<u32,long> got;for(u32 b:built)got[b]++;
 if(got!=prof){fputs("profile mismatch\n",stderr);return 3;}
 FILE*f=fopen(v[3],"wb");fwrite(own.data(),4,own.size(),f);fclose(f);fprintf(stderr,"retries %d\n",fails);return 0;}
