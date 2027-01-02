// Lift lists of rank profiles to partitions of the nonempty proper subsets of n labels into the fewest chains.
//   profile_lift all n out tries         every list that satisfies the counting conditions
//   profile_lift some n count seed out tries  lists with few profiles: every rank fills a random arc of a circle of chains
// For every list it writes 2^n numbers (one byte, or two for width above 255): the chain of every set.
// Ranks below the middle are threaded upward by matchings. Ranks above the middle are added one by one, and a flow
// chooses among the chains with the same ranks so far. Failures are repeated with new random choices.
// Lists that stay unlifted are printed, for a complete search by profile_sat.py.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u32; typedef vector<u32> V;
int n,m; u32 F; size_t W; mt19937_64 R; vector<V> L; V pos_; vector<vector<V>> cont; // cont[x][s]: sets of size s comparable to x
template<class T> void shuf(T a,T b){for(size_t k=b-a;k>1;k--)swap(a[k-1],a[(R()>>32)*k>>32]);}
struct Matcher{ // at most cap[g] right vertices of each group
  vector<int> mc,up,sv,cv,gv,pc,pg,ps;vector<char> via;vector<V> used;
  size_t run(size_t A,size_t B,const vector<V>&ad,const vector<int>&grp,const vector<long>&cap,vector<int>&ms){
    size_t G=cap.size();ms.assign(A,-1);mc.assign(B,-1);up.assign(B,-1);used.assign(G,{});
    auto take=[&](int c){int g=grp[c];up[c]=used[g].size();used[g].push_back(c);};
    auto drop=[&](int c){int g=grp[c];int z=used[g].back();used[g][up[c]]=z;up[z]=up[c];used[g].pop_back();up[c]=-1;};
    size_t M=0;
    for(size_t s=0;s<A;s++)for(int c:ad[s])if(mc[c]<0&&(long)used[grp[c]].size()<cap[grp[c]]){mc[c]=s;ms[s]=c;take(c);M++;break;}
    if(M==A)return M;
    sv.assign(A,0);cv.assign(B,0);gv.assign(G,0);pc.assign(B,0);pg.assign(G,0);ps.assign(A,0);via.assign(A,0);int stamp=0;
    for(size_t s0=0;s0<A;s0++)if(ms[s0]<0){stamp++;V Q{(u32)s0};sv[s0]=stamp;ps[s0]=-1;int fin=-1;
      for(size_t h=0;h<Q.size()&&fin<0;h++){u32 s=Q[h];for(int c:ad[s]){if(cv[c]==stamp)continue;cv[c]=stamp;pc[c]=s;
        if(mc[c]>=0){int t=mc[c];if(sv[t]!=stamp){sv[t]=stamp;ps[t]=c;via[t]=0;Q.push_back(t);}}
        else{int g=grp[c];if((long)used[g].size()<cap[g]){fin=c;break;}
          if(gv[g]!=stamp){gv[g]=stamp;pg[g]=c;for(u32 d:used[g]){int t=mc[d];if(sv[t]!=stamp){sv[t]=stamp;ps[t]=d;via[t]=1;Q.push_back(t);}}}}}}
      if(fin<0)return M; // some set cannot be placed
      int c=fin;take(c);
      while(1){int s=pc[c],old=ps[s];bool vg=old>=0&&via[s];mc[c]=s;ms[s]=c;if(old<0)break;
        if(vg){mc[old]=-1;drop(old);c=pg[grp[old]];take(c);}else c=old;}
      M++;}
    return M;}
} mat;
bool attempt(const map<u32,int>&prof,V&own){
  u32 low=(1u<<m)-1;map<u32,int> down;for(auto&q:prof)down[q.first&low]+=q.second;
  static V lab,nxt;lab.assign(1u<<n,0);nxt.assign(1u<<n,0);vector<int> ms;vector<V> ad;
  for(int s=1;s<=m;s++){V in;
    for(int r=1;r<s;r++)for(u32 x:L[r])if(lab[x]>>(s-1)&1&&!((lab[x]&((1u<<(s-1))-1))>>r))in.push_back(x);
    if(!in.empty()){shuf(in.begin(),in.end());ad.assign(in.size(),{});for(size_t i=0;i<in.size();i++){ad[i]=cont[in[i]][s];shuf(ad[i].begin(),ad[i].end());}
      if(mat.run(in.size(),L[s].size(),ad,vector<int>(L[s].size(),0),{(long)L[s].size()},ms)<in.size())return false;
      for(size_t i=0;i<in.size();i++){u32 y=L[s][ms[i]];nxt[in[i]]=y;lab[y]=lab[in[i]];}}
    V st;for(auto&q:down)if(__builtin_ctz(q.first)==s-1)st.insert(st.end(),q.second,q.first);shuf(st.begin(),st.end());
    size_t z=0;for(u32 x:L[s])if(!lab[x]){if(z==st.size())return false;lab[x]=st[z++];}
    if(z!=st.size())return false;}
  own.assign(1u<<n,~0u);V end=L[m],built(W);for(size_t i=0;i<W;i++){own[L[m][i]]=i;built[i]=lab[L[m][i]];}
  for(int r=m-1;r;r--)for(u32 x:L[r])own[x]=own[nxt[x]];
  for(int r=m+1;r<n;r++){u32 bit=1u<<(r-1),known=bit-1;
    map<u32,long> need;for(auto&q:prof)if(q.first&bit)need[q.first&known]+=q.second;
    map<u32,int> gid;vector<long> cap;for(auto&q:need){gid[q.first]=cap.size();cap.push_back(q.second);}
    V ch;vector<int> grp;V ord(W);iota(ord.begin(),ord.end(),0);shuf(ord.begin(),ord.end());
    for(u32 i:ord){auto g=gid.find(built[i]);if(g!=gid.end()){ch.push_back(i);grp.push_back(g->second);}}
    size_t A=L[r].size();ad.assign(A,{});for(size_t i=0;i<ch.size();i++)for(u32 y:cont[end[ch[i]]][r])ad[y].push_back(i);
    V ix(A);iota(ix.begin(),ix.end(),0);shuf(ix.begin(),ix.end());vector<V> ad2(A);for(size_t i=0;i<A;i++)ad2[i]=ad[ix[i]];
    if(mat.run(A,ch.size(),ad2,grp,cap,ms)<A)return false;
    for(size_t s=0;s<A;s++){u32 i=ch[ms[s]],y=L[r][ix[s]];own[y]=i;end[i]=y;built[i]|=bit;}}
  map<u32,int> got;for(u32 b:built)got[b]++;return got==prof;}
long done=0,failed=0,tries,total=0;FILE*out;map<int,long> hist;
void handle(const map<u32,int>&prof){V own;long t=1;for(;t<=tries;t++)if(attempt(prof,own))break;
  if(t>tries){failed++;printf("FAIL");for(auto&q:prof){putchar(' ');for(int r=1;r<n;r++)if(q.first>>(r-1)&1)printf("%d",r);printf(":%d",q.second);}puts("");fflush(stdout);return;}
  done++;total+=t;int b=0;while(t>>b)b++;hist[b]++;
  if(out){if(W<256){vector<unsigned char> q(own.begin(),own.end());fwrite(q.data(),1,q.size(),out);}else{vector<unsigned short> q(own.begin(),own.end());fwrite(q.data(),2,q.size(),out);}}}
int main(int a,char**v){string mode=v[1];n=atoi(v[2]);m=n/2;F=(1u<<n)-1;L.resize(n+1);for(u32 x=1;x<=F;x++)L[__builtin_popcount(x)].push_back(x);W=L[m].size();
  pos_.resize(F+1);for(auto&l:L)for(size_t i=0;i<l.size();i++)pos_[l[i]]=i;
  cont.assign(F+1,vector<V>(n+1));for(u32 x=1;x<=F;x++)for(u32 y=1;y<=F;y++)if(x!=y&&((x&y)==x||(x&y)==y)){if(__builtin_popcount(y)<=m&&__builtin_popcount(x)>__builtin_popcount(y))continue;cont[x][__builtin_popcount(y)].push_back(pos_[y]);}
  vector<int> opt;u32 mand=0;for(int r=1;r<n;r++)if(L[r].size()<W)opt.push_back(r);else mand|=1u<<(r-1);
  auto full=[&](u32 t){u32 p=mand;for(size_t i=0;i<opt.size();i++)if(t>>i&1)p|=1u<<(opt[i]-1);return p;};
  if(mode=="all"){out=fopen(v[3],"wb");tries=atol(v[4]);R.seed(1);int K=1<<opt.size();vector<int> rem;for(int r:opt)rem.push_back(L[r].size());map<u32,int> cur;
    function<void(int,int)> go=[&](int t,int left){for(int x:rem)if(x>left)return;if(t==K){if(left)return;handle(cur);return;}
      int mx=left;for(size_t i=0;i<opt.size();i++)if(t>>i&1)mx=min(mx,rem[i]);
      for(int c=0;c<=mx;c++){for(size_t i=0;i<opt.size();i++)if(t>>i&1)rem[i]-=c;if(c)cur[full(t)]=c;go(t+1,left-c);if(c)cur.erase(full(t));for(size_t i=0;i<opt.size();i++)if(t>>i&1)rem[i]+=c;}};
    go(0,W);
  }else{long N=atol(v[3]);R.seed(atoi(v[4]));out=strcmp(v[5],"-")?fopen(v[5],"wb"):0;tries=atol(v[6]);
    while(N--){vector<u32> p(W,mand);for(int r:opt){size_t k=L[r].size(),s=R()%W;int md=R()%4;if(md==0)s=0;if(md==1)s=W-k;for(size_t i=0;i<k;i++)p[(s+i)%W]|=1u<<(r-1);}map<u32,int> c;for(u32 x:p)c[x]++;handle(c);}}
  if(out)fclose(out);printf("n=%d lifted=%ld failed=%ld mean tries=%.2f; tries below 2^k:",n,done,failed,done?double(total)/done:0);for(auto&h:hist)printf(" %d:%ld",h.first,h.second);puts("");}
