// Census of small take-apart puzzles. Usage:
//   census box a b c holes kmin kmax [orders]     all cuts of an a x b x c box with that many hollow cubes
//   census cubes n kmin kmax [orders] [res mod]   all cuts of all connected shapes made of n cubes
//   census solve "<picture>"                      full report for one puzzle
//   census table < pictures                       one line for each puzzle: level, steps, families of out-sets
// The definitions are in README.md. Results go to standard output as csv lines.
#include "core.hpp"
#include <chrono>

// ---------- families of sets as bit masks over subsets ----------
static std::vector<std::vector<int>> perms(int k){std::vector<int>a(k);for(int i=0;i<k;i++)a[i]=i;std::vector<std::vector<int>>r;do r.push_back(a);while(std::next_permutation(a.begin(),a.end()));return r;}
u32 canonFamily(u32 f,int k){static std::unordered_map<u64,u32> memo;auto it=memo.find((u64)k<<32|f);if(it!=memo.end())return it->second;
  static std::vector<std::vector<int>> P[6];if(P[k].empty())P[k]=perms(k);u32 best=~0u;
  for(auto&p:P[k]){u32 g=0;for(u32 x=f;x;x&=x-1){int s=low(x),t=0;for(int i=0;i<k;i++)if(s>>i&1)t|=1<<p[i];g|=1u<<t;}best=std::min(best,g);}
  return memo[(u64)k<<32|f]=best;}
bool unionClosed(u32 f){for(u32 x=f;x;x&=x-1)for(u32 y=f;y;y&=y-1)if(!(f>>(low(x)|low(y))&1))return false;return f&1;}
std::string famName(u32 f,int k){std::string s;for(int c=1;c<=k;c++)for(u32 x=f;x;x&=x-1){int t=low(x);if(pop(t)!=c)continue;if(s.size())s+=" ";for(int i=0;i<k;i++)if(t>>i&1)s+=char('1'+i);}return s;}

// ---------- who can leave first, one part at a time ----------
struct Leave{ // yes[R][r], maybe[R][r]: single parts that can be the first off from the group R while r is held
  uint8_t yes[64][MAXP],maybe[64][MAXP],any[64];long runs=0,worst=0;
  // all: settle every held part (else only the union over held parts)
  void fill(const Shape&S,const u32*P,int k,const Orders&o,bool all){
    Play pl;bool have=false;
    std::vector<u32> sets;for(u32 R=1;R<(1u<<k);R++)if(pop(R)>=2)sets.push_back(R);
    std::stable_sort(sets.begin(),sets.end(),[](u32 a,u32 b){return pop(a)<pop(b);});
    for(u32 R:sets){
      u32 free=0;bool still=true;
      for(int d=0;d<3;d++){u32 behind=0;for(int i=0;i<k;i++)if(R>>i&1)behind|=o.far[d][i];
        for(int i=0;i<k;i++)if(R>>i&1){if(!(o.far[d][i]&R)||!(behind>>i&1))free|=1u<<i;}
        if(still&&closedSets(o.near[d],k,R))still=false;}
      any[R]=0;
      for(int r=0;r<k;r++)if(R>>r&1){
        u32 y=free&~(1u<<r),m=R&~(1u<<r);
        if(still)m=0;
        for(int q=0;q<k;q++)if((R>>q&1)&&q!=r&&pop(R)>2)m&=maybe[R&~(1u<<q)][r]|(1u<<q);
        yes[R][r]=y;maybe[R][r]=m|y;any[R]|=y;}
      for(int r=0;r<k;r++)if(R>>r&1){
        u32 open=maybe[R][r]&~yes[R][r];if(!open)continue;
        if(!all&&!(open&~any[R]))continue;
        if(!have){pl.init(S,P,k);have=true;}
        u64 want=0;for(u32 x=all?open:(open&~any[R]);x;x&=x-1)want|=1ull<<(1u<<low(x));
        long st;u64 f=pl.firsts(R,r,want,&st);runs++;worst=std::max(worst,st);
        u32 got=0;for(int i=0;i<k;i++)if(f>>(1u<<i)&1)got|=1u<<i;
        yes[R][r]|=got;any[R]|=got;
        if((f&want)!=want)maybe[R][r]=yes[R][r];   // the search was complete
      }
    }
  }
  u32 heldFamily(int k,int r)const{u32 N=(1u<<k)-1,f=1;for(u32 s=0;s<N;s++)if(!(s>>r&1)&&(f>>s&1)){u32 R=N&~s;if(pop(R)==1)continue;for(u32 x=yes[R][r];x;x&=x-1)f|=1u<<(s|(x&-x));}return f;}
  // without a frame: orders p1, p2, ... such that each beginning can be taken off, one part at a time, whichever
  // of the other parts is held. f holds the beginnings of all such orders.
  u32 frameless(int k)const{u32 N=(1u<<k)-1,h[MAXP],f=1;for(int r=0;r<k;r++)h[r]=heldFamily(k,r);
    for(u32 s=1;s<=N;s++){bool ok=true;for(int r=0;r<k&&ok;r++)if(!(s>>r&1)&&!(h[r]>>s&1))ok=false;
      if(ok){ok=false;for(u32 t=s;t;t&=t-1)if(f>>(s&~(t&-t))&1)ok=true;}if(ok)f|=1u<<s;}
    return f;}
  u32 framed(int k,int r)const{ // family on the other parts, renumbered
    u32 f=heldFamily(k,r),g=0;for(u32 x=f;x;x&=x-1){u32 s=low(x);g|=1u<<((s&((1u<<r)-1))|(s>>(r+1)<<r));}return g;}
};

// ---------- records ----------
std::string where;
struct Example{int n=99;std::string pic;long count=0;void add(int nn,const std::string&p){count++;if(nn<n){n=nn;pic=p;}}};
struct Stats{ long orbits=0,fixed=0,stuck=0,trapped=0,key=0,pair=0,recur=0,capped=0;std::map<int,Example> level;
  std::map<std::pair<int,u32>,Example> fam,frame;   // (k, family)
  Example stuckE,keyE,pairE,recurE,trapE,forced; long badUnion=0,badFilled=0,badTwo=0,part3=0;long runs=0,worst=0;};
std::map<int,Stats> all; bool wantOrders=false; bool filledBox=false; long groupSize=1;

void analyse(const Shape&S,const u32*P,int k,long stab){
  Stats&T=all[k];T.orbits++;T.fixed+=groupSize/stab;
  Orders o;orders(S,P,k,o);u32 N=(1u<<k)-1;Steps st;firstSteps(o,k,N,st);
  if(filledBox&&st.step!=st.slide)T.badFilled++;
  int lev;
  if(!st.step){T.stuck++;if(!T.stuckE.count)T.stuckE.n=99;T.stuckE.add(S.n,T.stuckE.n>S.n?show(S,P,k):"");lev=0;}
  else if(st.slide)lev=1;
  else{Play pl;pl.init(S,P,k);lev=pl.level(N);if(lev==-2)T.capped++;if(lev==-1){T.trapped++;T.trapE.add(S.n,T.trapE.n>S.n?show(S,P,k):"");}}
  {auto&e=T.level[lev];e.add(S.n,e.n>S.n?show(S,P,k):"");}
  int splits=__builtin_popcountll(st.step)/2;
  if(k>=3&&splits==1){int s=__builtin_ctzll(st.step),a=pop(s),b=k-a;
    if(a==1||b==1){T.key++;T.keyE.add(S.n,T.keyE.n>S.n?show(S,P,k):"");
      // does the rest lock with one key again, down to two parts
      u32 R=N;bool ok=true;while(pop(R)>2&&ok){Steps q;firstSteps(o,k,R,q);if(__builtin_popcountll(q.step)!=2){ok=false;break;}
        u32 s1=__builtin_ctzll(q.step),s2=R&~s1;u32 key=pop(s1)==1?s1:pop(s2)==1?s2:0;if(!key)ok=false;else if(!(q.slide>>key&1)){Play pl;pl.init(S,P,k);if(pl.level(R)<1)ok=false;}R&=~key;}
      if(ok){Steps q;firstSteps(o,k,R,q);if(!q.slide){Play pl;pl.init(S,P,k);if(!q.step||pl.level(R)<1)ok=false;}}
      if(ok){T.recur++;T.recurE.add(S.n,T.recurE.n>S.n?show(S,P,k):"");}}
    else{T.pair++;T.pairE.add(S.n,T.pairE.n>S.n?show(S,P,k):"");}}
  if(wantOrders&&k>=3&&k<=5&&st.step){
    static Leave L;L.runs=0;L.worst=0;L.fill(S,P,k,o,true);T.runs+=L.runs;T.worst=std::max(T.worst,L.worst);
    u32 f=L.frameless(k);if(!unionClosed(f))T.badUnion++;
    if(f>>N&1){ for(u32 s=0;s<N;s++)if((f>>s&1)&&pop(N&~s)==2){u32 R=N&~s;if(!(f>>(s|(R&-R))&1)||!(f>>(s|(R&(R-1)))&1))T.badTwo++;}
      auto&e=T.fam[{k,canonFamily(f,k)}];e.add(S.n,e.n>S.n?show(S,P,k):"");}
    for(int r=0;r<k;r++){u32 g=L.framed(k,r);if(!unionClosed(g))T.badUnion++;if(g>>((1u<<(k-1))-1)&1){auto&e=T.frame[{k-1,canonFamily(g,k-1)}];e.add(S.n,e.n>S.n?show(S,P,k)+" held "+char('A'+r):"");}}
  }
}

// every cut once up to the symmetries of the shape
void cuts(const Shape&S,int k){
  std::vector<std::array<uint8_t,32>> res;bool fixed0=true;for(auto&m:S.sym)if(m[0]!=0)fixed0=false;
  if(!fixed0||S.sym.size()==1)res=S.sym;
  auto leaf=[&](const u32*P){
    long stab=1;
    if(res.size()>1){uint8_t lab[32];for(int j=0;j<k;j++)for(u32 m=P[j];m;m&=m-1)lab[low(m)]=j;stab=0;
      for(auto&g:res){uint8_t mp[MAXP];memset(mp,255,sizeof mp);int nx=0,c=0;for(int i=0;i<S.n;i++){uint8_t&q=mp[lab[g[i]]];if(q==255)q=nx++;if(q!=lab[i]){c=q<lab[i]?-1:1;break;}}
        if(c<0)return;if(c==0)stab++;}}
    analyse(S,P,k,stab);};
  Cutter<decltype(leaf)> C(S,k,leaf);
  if(fixed0&&S.sym.size()>1)C.first=[&](u32 s){res.clear();for(auto&g:S.sym){u32 t=0;for(u32 m=s;m;m&=m-1)t|=1u<<g[low(m)];if(t<s)return false;if(t==s)res.push_back(g);}return true;};
  if(k==1){u32 a=S.all();leaf(&a);return;}
  C.run();
}

void boxes(int a,int b,int c,int h,int k0,int k1){
  std::vector<V> cell;for(int x=0;x<a;x++)for(int y=0;y<b;y++)for(int z=0;z<c;z++)cell.push_back({{x,y,z}});
  // a cube in the very middle comes first: it stays fixed under every symmetry
  for(size_t i=0;i<cell.size();i++)if(2*cell[i].c[0]==a-1&&2*cell[i].c[1]==b-1&&2*cell[i].c[2]==c-1)std::swap(cell[0],cell[i]);
  Shape B;B.n=cell.size();for(int i=0;i<B.n;i++)B.p[i]=cell[i];B.build();groupSize=B.sym.size();filledBox=h==0;
  std::vector<int> pick;int orb=0;
  std::function<void(int)> go=[&](int from){
    if((int)pick.size()==h){u32 H=0;for(int i:pick)H|=1u<<i;for(auto&g:B.sym){u32 t=0;for(int i:pick)t|=1u<<g[i];if(t<H)return;}
      Shape S;S.n=0;for(int i=0;i<B.n;i++)if(!(H>>i&1))S.p[S.n++]=B.p[i];S.build();if(S.L[0]!=a||S.L[1]!=b||S.L[2]!=c)return; // smaller box
      // symmetries of S as a subset of the box: the same as the stabiliser of the holes
      orb++;for(int k=k0;k<=k1;k++)cuts(S,k);return;}
    for(int i=from;i<B.n;i++){pick.push_back(i);go(i+1);pick.pop_back();}};
  go(0);
}

// ---------- all connected shapes of n cubes, one for each class under the 48 symmetries ----------
struct Poly{ int n;std::function<void(const Shape&)> f;static const int M=32;std::vector<uint8_t> used;int cell[32];long total=0,free_=0;long res=0,mod=1;
  int id(int x,int y,int z){return ((x+M/2)*M+y+M/2)*M+z+M/2;}
  void run(int nn){n=nn;used.assign(M*M*M,0);std::vector<int> un;un.push_back(id(0,0,0));used[un[0]]=1;rec(un,0,0);}
  static bool below(int c){int x=c/(M*M)-M/2,y=c/M%M-M/2,z=c%M-M/2;return x<0||(x==0&&(y<0||(y==0&&z<0)));}
  void rec(std::vector<int>&un,size_t from,int m){
    for(size_t i=from;i<un.size();i++){int c=un[i];cell[m]=c;
      if(m+1==n){out();continue;}
      size_t old=un.size();int nb[6]={c+M*M,c-M*M,c+M,c-M,c+1,c-1};
      for(int q:nb)if(!used[q]&&!below(q)){used[q]=1;un.push_back(q);}
      rec(un,i+1,m+1);
      while(un.size()>old){used[un.back()]=0;un.pop_back();}
    }}
  void out(){ total++;int lo[3]={99,99,99},hi[3]={-99,-99,-99},co[32][3];
    for(int i=0;i<n;i++){int c=cell[i];co[i][0]=c/(M*M);co[i][1]=c/M%M;co[i][2]=c%M;for(int d=0;d<3;d++){lo[d]=std::min(lo[d],co[i][d]);hi[d]=std::max(hi[d],co[i][d]);}}
    int L[3];for(int d=0;d<3;d++)L[d]=hi[d]-lo[d]+1;if(L[0]<L[1]||L[1]<L[2])return;
    for(int i=0;i<n;i++)for(int d=0;d<3;d++)co[i][d]-=lo[d];
    static const int P[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    u128 me[2]={0,0};auto key=[&](const int*q,int s,u128*w){w[0]=w[1]=0;for(int i=0;i<n;i++){int v[3];for(int d=0;d<3;d++){v[d]=co[i][q[d]];if(s>>d&1)v[d]=L[d]-1-v[d];}int b=(v[0]*L[1]+v[1])*L[2]+v[2];w[b>>7]|=(u128)1<<(b&127);}};
    key(P[0],0,me);
    for(auto&q:P){if(L[q[0]]!=L[0]||L[q[1]]!=L[1]||L[q[2]]!=L[2])continue;for(int s=0;s<8;s++){u128 w[2];key(q,s,w);if(w[1]<me[1]||(w[1]==me[1]&&w[0]<me[0]))return;}}
    long no=free_++;if(no%mod!=res)return;
    Shape S;S.n=n;for(int i=0;i<n;i++)for(int d=0;d<3;d++)S.p[i].c[d]=co[i][d];S.build();f(S);}
};

void report(const std::string&range){
  for(auto&kv:all){int k=kv.first;Stats&T=kv.second;
    printf("total,%s,%d,%ld,%ld,stuck=%ld key=%ld recursive=%ld groups=%ld trapped=%ld capped=%ld badFilled=%ld badUnion=%ld badTwo=%ld searches=%ld worst=%ld\n",range.c_str(),k,T.orbits,T.fixed,T.stuck,T.key,T.recur,T.pair,T.trapped,T.capped,T.badFilled,T.badUnion,T.badTwo,T.runs,T.worst);
    for(auto&l:T.level)printf("level,%s,%d,%d,%ld,%d,%s\n",range.c_str(),k,l.first,l.second.count,l.second.n,l.second.pic.c_str());
    auto ex=[&](const char*nm,Example&e){if(e.count)printf("%s,%s,%d,,%ld,%d,%s\n",nm,range.c_str(),k,e.count,e.n,e.pic.c_str());};
    ex("stuck",T.stuckE);ex("trapped",T.trapE);ex("key",T.keyE);ex("recursive",T.recurE);ex("groups",T.pairE);
    for(auto&f:T.fam)printf("free order,%s,%d,%s,%ld,%d,%s\n",range.c_str(),k,famName(f.first.second,k).c_str(),f.second.count,f.second.n,f.second.pic.c_str());
    for(auto&f:T.frame)printf("held order,%s,%d,%s,%ld,%d,%s\n",range.c_str(),k,famName(f.first.second,k-1).c_str(),f.second.count,f.second.n,f.second.pic.c_str());
  }
  fflush(stdout);
}

void solve(const std::string&pic){ // layers in z separated by spaces, rows in y by '/', columns in x
  std::vector<V> parts[MAXP];int x=0,y=0,z=0,k=0;for(char ch:pic){if(ch==' '){z++;y=x=0;}else if(ch=='/'){y++;x=0;}else{if(ch>='A'&&ch<'A'+MAXP){parts[ch-'A'].push_back({{x,y,z}});k=std::max(k,ch-'A'+1);}x++;}}
  Play pl;pl.init(parts,k);int n=0;for(int i=0;i<k;i++)n+=parts[i].size();
  printf("parts %d cubes %d\n",k,n);
  auto name=[&](u32 m){std::string s;for(int i=0;i<k;i++)if(m>>i&1)s+=char('A'+i);return s;};const char*dn[6]={"-x","+x","-y","+y","-z","+z"};
  static const int z3[3]={0,0,0};u32 N=(1u<<k)-1;
  for(int q=0;q<6;q++){printf("step %s:",dn[q]);for(u32 g=1;g<N;g++){bool ok=true;for(int i=0;i<k;i++)if(g>>i&1)for(int j=0;j<k;j++)if(!(g>>j&1)&&pl.hit(i,j,z3,z3,q/2,q%2?1:-1))ok=false;if(ok)printf(" %s",name(g).c_str());}puts("");}
  std::vector<u32> sets;for(u32 R=1;R<=N;R++)if(pop(R)>=2)sets.push_back(R);std::stable_sort(sets.begin(),sets.end(),[](u32 a,u32 b){return pop(a)>pop(b);});
  for(u32 R:sets){std::vector<Play::Mv> sol;long st=0;u32 off=0;int l=pl.level(R,&sol,20000000,&st,&off);printf("level %s = %d states %ld",name(R).c_str(),l,st);
    if(l>0){printf(" :");for(auto&m:sol)if(m.s)printf(" %s %s %d,",name(m.g).c_str(),dn[m.d],m.s);else printf(" %s %s off",name(m.g).c_str(),dn[m.d]);}puts("");}
  if(k<=5)for(int r=0;r<k;r++)for(u32 R:sets)if(R>>r&1){long st;u64 f=pl.firsts(R,r,0,&st);printf("held %c present %s first off:",'A'+r,name(R).c_str());for(u32 g=1;g<=N;g++)if(f>>g&1)printf(" %s",name(g).c_str());printf(" (%ld)\n",st);}
}

// one line for each picture on standard input: level, first steps, families of out-sets for every held part
void table(){ char buf[4096];
  while(fgets(buf,sizeof buf,stdin)){std::string pic(buf);while(pic.size()&&(pic.back()=='\n'||pic.back()=='\r'))pic.pop_back();
    Shape S;S.n=0;int lab[32],x=0,y=0,z=0,k=0;for(char ch:pic){if(ch==' '){z++;y=x=0;}else if(ch=='/'){y++;x=0;}else{if(ch>='A'&&ch<'A'+MAXP){lab[S.n]=ch-'A';k=std::max(k,ch-'A'+1);S.p[S.n++]={{x,y,z}};}x++;}}
    S.build(false);u32 P[MAXP]={0};for(int i=0;i<S.n;i++)P[lab[i]]|=1u<<i;
    Orders o;orders(S,P,k,o);u32 N=(1u<<k)-1;Steps st;firstSteps(o,k,N,st);Play pl;pl.init(S,P,k);
    printf("%s;%d;%llu",pic.c_str(),pl.level(N),(unsigned long long)st.step);
    Leave L;if(k<=5){L.fill(S,P,k,o,true);printf(";%u",L.frameless(k));}
    if(k<=5)for(int r=0;r<k;r++){ // all groups
      u32 f=1;for(u32 s=0;s<N;s++)if(!(s>>r&1)&&(f>>s&1)&&(N&~s)!=(1u<<r))for(u64 g=pl.firsts(N&~s,r);g;g&=g-1)f|=1u<<(s|__builtin_ctzll(g));
      u32 one=1;for(u32 s=0;s<N;s++)if(!(s>>r&1)&&(one>>s&1)&&(N&~s)!=(1u<<r))for(u32 w=L.yes[N&~s][r];w;w&=w-1)one|=1u<<(s|(w&-w));
      printf(";%u,%u",one,f);}
    puts("");}}

int main(int c,char**v){
  auto t0=std::chrono::steady_clock::now();std::string mode=c>1?v[1]:"";
  if(mode=="solve"&&c>2){solve(v[2]);return 0;}
  if(mode=="table"){table();return 0;}
  if(mode=="box"&&c>=8){int a=atoi(v[2]),b=atoi(v[3]),d=atoi(v[4]),h=atoi(v[5]);wantOrders=c>8;boxes(a,b,d,h,atoi(v[6]),atoi(v[7]));
    char s[64];snprintf(s,64,"%dx%dx%d-%d",a,b,d,h);report(s);}
  else if(mode=="cubes"&&c>=5){int n=atoi(v[2]),k0=atoi(v[3]),k1=atoi(v[4]);wantOrders=c>5&&atoi(v[5]);Poly P;if(c>7){P.res=atol(v[6]);P.mod=atol(v[7]);}
    P.f=[&](const Shape&S){groupSize=48;for(int k=k0;k<=k1;k++)cuts(S,k);};P.run(n);
    fprintf(stderr,"shapes fixed %ld free %ld\n",P.total,P.free_);char s[64];snprintf(s,64,"n%d",n);report(s);}
  else{fprintf(stderr,"see the first lines of census.cpp\n");return 1;}
  fprintf(stderr,"seconds %.1f\n",std::chrono::duration<double>(std::chrono::steady_clock::now()-t0).count());
}
