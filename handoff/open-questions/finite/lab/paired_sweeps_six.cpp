// n=6 (or 5,4): all scripts with n+1 alternations against the exact two-visit table.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned char uc; typedef unsigned short us;
int n,m,NG,N; vector<pair<int,int>> E; 
int main(int c,char**v){ n=atoi(v[1]); int slack=c>2?atoi(v[2]):2; int part=c>3?atoi(v[3]):0, parts=c>4?atoi(v[4]):1;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.push_back({i,j}); m=E.size(); NG=1<<m; N=1<<n; int q=n+1;
  vector<vector<uc>> nu(N,vector<uc>(NG,0)); for(int s=1;s<N;s++){int i=__builtin_ctz(s),r=s^(1<<i); for(int G=0;G<NG;G++)nu[s][G]=nu[r][G]; for(int e=0;e<m;e++){int a=E[e].first,b=E[e].second; if((a==i||b==i)&&(s>>a&1)&&(s>>b&1)){auto&w=nu[s^(1<<a)^(1<<b)]; for(int G=0;G<NG;G++)if(G>>e&1)nu[s][G]=max<uc>(nu[s][G],1+w[G]);}}}
  vector<vector<int>> perms; vector<int> p(n); iota(p.begin(),p.end(),0); do perms.push_back(p); while(next_permutation(p.begin(),p.end()));
  vector<vector<int>> id(n,vector<int>(n,0)); for(int e=0;e<m;e++)id[E[e].first][E[e].second]=id[E[e].second][E[e].first]=e;
  vector<vector<us>> gi; for(auto&x:perms){vector<us> t(NG,0); for(int G=1;G<NG;G++){int e=__builtin_ctz(G); t[G]=t[G&(G-1)]|1<<id[x[E[e].first]][x[E[e].second]];} gi.push_back(t);}
  vector<int> rep(NG,-1),rp(NG); vector<int> reps; for(int G=0;G<NG;G++)if(rep[G]<0){ for(size_t t=0;t<gi.size();t++)if(rep[gi[t][G]]<0){rep[gi[t][G]]=reps.size(); rp[gi[t][G]]=t;} reps.push_back(G);} // gi[rp[G]][reps[rep[G]]]=G ; need inverse perm
  vector<int> inv(perms.size()); {map<vector<int>,int> id2; for(size_t t=0;t<perms.size();t++)id2[perms[t]]=t; for(size_t t=0;t<perms.size();t++){vector<int> z(n); for(int i=0;i<n;i++)z[perms[t][i]]=i; inv[t]=id2[z];}}
  vector<uc> pa(NG,99); for(auto&x:perms){int g=0; vector<int> es; for(int i=0;i+1<n;i++)es.push_back(id[x[i]][x[i+1]]); for(int G=0;G<NG;G++){int k=1; for(int e:es)k+=!(G>>e&1); pa[G]=min<uc>(pa[G],k);} }
  // two-visit table gain[rep][H]
  vector<vector<uc>> T(reps.size(),vector<uc>(NG,0)); set<vector<uc>> done; long lt=0;
  char fn[64]; sprintf(fn,"table%d.bin",n); FILE*fc=fopen(fn,"rb"); if(fc){for(auto&t:T)fread(t.data(),1,NG,fc); fclose(fc);} else { vector<array<int,2>> ch; for(int a=0;a<q;a++)for(int b=a+1;b<q;b++)ch.push_back({a,b}); vector<int> cur; auto cross=[&](array<int,2>x,array<int,2>y){return (x[0]<y[0]&&y[0]<x[1]&&x[1]<y[1])||(y[0]<x[0]&&x[0]<y[1]&&y[1]<x[1]);};
    vector<vector<array<vector<uc>,2>>> dummy; set<pair<vector<uc>,vector<uc>>> uniq;
    function<void(int)> g=[&](int k){ if((int)cur.size()==n){ vector<int> f(q); function<int(int)> fi=[&](int x){return f[x]==x?x:f[x]=fi(f[x]);}; iota(f.begin(),f.end(),0); for(int e:cur){int a=fi(ch[e][0]),b=fi(ch[e][1]); if(a==b)return; f[a]=b;}
        vector<uc> w0(q,0),b0(q,0); for(int i=0;i<n;i++){w0[ch[cur[i]][0]]|=1<<i; w0[ch[cur[i]][1]]|=1<<i; iota(f.begin(),f.end(),0); for(int j=0;j<n;j++)if(j!=i)f[fi(ch[cur[j]][0])]=fi(ch[cur[j]][1]); for(int t=0;t<q;t++)if(fi(t)!=fi((t+1)%q))b0[t]|=1<<i;}
        for(auto&x:perms){ vector<uc> w(q),b(q); for(int t=0;t<q;t++){for(int i=0;i<n;i++){if(w0[t]>>i&1)w[t]|=1<<x[i]; if(b0[t]>>i&1)b[t]|=1<<x[i];}} sort(w.begin(),w.end()); sort(b.begin(),b.end()); uniq.insert({w,b}); } return; }
      if(k==(int)ch.size())return; bool ok=true; for(int e:cur)if(cross(ch[e],ch[k]))ok=false; if(ok){cur.push_back(k); g(k+1); cur.pop_back();} g(k+1); }; g(0);
    lt=uniq.size(); vector<uc> h(NG); for(auto&u:uniq){ fill(h.begin(),h.end(),0); for(uc x:u.first)if(x&(x-1)){auto&z=nu[x]; for(int H=0;H<NG;H++)h[H]+=z[H];} for(size_t r=0;r<reps.size();r++){int k=0; for(uc x:u.second)k+=nu[x][reps[r]]; uc*t=T[r].data(); uc kk=k; for(int H=0;H<NG;H++){uc z=h[H]+kk; t[H]=t[H]>z?t[H]:z;}} } FILE*fo=fopen(fn,"wb"); for(auto&t:T)fwrite(t.data(),1,NG,fo); fclose(fo); }
  int D=0; map<int,long> dh; for(size_t r=0;r<reps.size();r++)for(int H=0;H<NG;H++){int d=4*n-T[r][H]-(2*n+pa[reps[r]]+pa[H]); D=max(D,d); dh[d]++;} fprintf(stderr,"labelled trees %ld classes of G %zu, largest two-visit price minus lower bound %d\n",lt,reps.size(),D); for(auto&x:dh)fprintf(stderr,"  excess %d: %ld (G class, H) entries\n",x.first,x.second);
  slack=min(slack,D-1); if(parts<0)return 0;
  // enumerate bases
  long cnt=0,used=0,pairsc=0,bad=0; vector<int> P(n+1,0),L(n),R(n); vector<uc> r(NG),cc(NG); int cap=2*n-1;
  auto process=[&](){ cnt++; int a[8],b[8]; P[n]=0; int pr=0; for(int j=0;j<=n;j++){a[j]=pr^P[j];pr=P[j];} 
    int VR=0,lowR=0; for(int j=0;j<=n;j++){int k=__builtin_popcount(a[j]); VR+=k; lowR+=(k+1)/2;} if(lowR>cap)return;
    for(int i=0;i<n;i++){L[i]=0;for(int j=0;j<n;j++)L[i]|=(P[j]>>i&1)<<j; R[i]=1<<i;} for(int j=0;j<n;j++){int z=j; while(!(L[z]>>j&1))z++; swap(L[z],L[j]);swap(R[z],R[j]); for(int i=0;i<n;i++)if(i!=j&&(L[i]>>j&1)){L[i]^=L[j];R[i]^=R[j];}} int s=0; for(int j=0;j<n;j++){b[j]=R[j];s^=R[j];} b[n]=s;
    int VC=0,lowC=0; for(int j=0;j<=n;j++){int k=__builtin_popcount(b[j]); VC+=k; lowC+=(k+1)/2;} if(lowC>cap)return; if(VR==2*n&&VC==2*n)return;
    // rotation/reflection canonical on sizes: word sizes a0 b0 a1 b1 ... cyclic; a-positions even
    int z[16]; int l=2*(n+1); for(int j=0;j<=n;j++){z[2*j]=__builtin_popcount(a[j]);z[2*j+1]=__builtin_popcount(b[j]);} for(int t=0;t<l;t+=2){ for(int dir=1;dir>=-1;dir-=2){ int cmp=0; for(int k=0;k<l&&!cmp;k++)cmp=z[k]-z[((t+dir*k)%l+l)%l]; if(cmp<0)return; } }
    used++; if(used%parts!=part)return;
    auto mins=[&](int*x,vector<uc>&o,int V,vector<pair<us,uc>>&out){ memset(o.data(),0,NG); for(int j=0;j<=n;j++)if(x[j]&(x[j]-1)){const uc*w=nu[x[j]].data(); uc*oo=o.data(); for(int G=0;G<NG;G++)oo[G]+=w[G];} // gains
      int must=0; (void)must; for(int G=0;G<NG;G++){ int cost=V-o[G]; if(cost>n+pa[G]+slack||cost>cap)continue; bool mn=true; for(int e=G;e&&mn;e&=e-1)if(o[G&~(e&-e)]>=o[G])mn=false; if(mn)out.push_back({(us)G,(uc)cost}); } };
    static vector<pair<us,uc>> A,B; A.clear();B.clear(); mins(a,r,VR,A); if(A.empty())return; mins(b,cc,VC,B);
    for(auto&x:A){int xr=x.second-n-pa[x.first]; int t=inv[rp[x.first]]; const uc*tt=T[rep[x.first]].data(); const us*g=gi[t].data(); for(auto&y:B){ if(xr+y.second-n-pa[y.first]>slack)continue; pairsc++; int f2=4*n-tt[g[y.first]]; if(x.second+y.second<f2){ bad++; if(bad<=20){printf("COUNTEREXAMPLE G=%d H=%d cost %d two %d rows:",x.first,y.first,x.second+y.second,f2); for(int j=0;j<=n;j++)printf(" %d/%d",a[j],b[j]); puts(""); fflush(stdout);} } } } };
  function<void(int,u64,vector<int>)> rec=[&](int k,u64 span,vector<int> cells){ if(k==n){process();return;} // cells: partition of labels into classes still interchangeable (masks)
    vector<int> opts{0}; for(int ce:cells){ vector<int> no; vector<int> bits; for(int i=0;i<n;i++)if(ce>>i&1)bits.push_back(1<<i); int pre=0; vector<int> pres{0}; for(int x:bits){pre|=x;pres.push_back(pre);} for(int o:opts)for(int x:pres)no.push_back(o|x); opts=no;}
    for(int x:opts)if(x&&!(span>>x&1)){ P[k]=x; u64 sp=span; for(int y=0;y<N;y++)if(span>>y&1)sp|=1ull<<(x^y); vector<int> nc; for(int ce:cells){if(ce&x)nc.push_back(ce&x); if(ce&~x)nc.push_back(ce&~x);} rec(k+1,sp,nc);} };
  rec(0,1ull,{N-1}); printf("n=%d classes visited %ld after symmetry %ld (G,H) tests %ld counterexamples %ld slack %d\n",n,cnt,used,pairsc,bad,slack);
}
