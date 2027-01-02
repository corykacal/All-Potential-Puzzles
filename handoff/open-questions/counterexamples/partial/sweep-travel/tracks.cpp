// random and exhaustive search for families of zigzag tracks beating the claimed worst case
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> V;
mt19937 rng(7);
int H;
int escape(const vector<V>&T,int&runs){
  int n=T.size(); vector<long> mul(n+1,1); for(int i=0;i<n;i++)mul[i+1]=mul[i]*T[i].size();
  static vector<int> D; D.assign(mul[n],-1); vector<long>q; q.push_back(0);D[0]=0; long goal=mul[n]-1;
  for(size_t h=0;h<q.size();h++){ long s=q[h]; if(s==goal) return D[s];
    int idx[6]; long r=s; for(int i=0;i<n;i++){idx[i]=r%T[i].size(); r/=T[i].size();}
    for(int m=0;m<(1<<n);m++){ int dir=0;long t=0;bool ok=true;
      for(int i=0;i<n&&ok;i++){int j=idx[i]+((m>>i&1)?1:-1); if(j<0||j>=(int)T[i].size()){ok=false;break;} int d=T[i][j]-T[i][idx[i]]; if(dir==0)dir=d; else if(d!=dir)ok=false; t+=mul[i]*j;}
      if(ok&&D[t]<0){D[t]=D[s]+1;q.push_back(t);} } }
  return -1;
}
V expand(const V&turn){ V w={0}; for(int x: turn){ while(w.back()!=x) w.push_back(w.back()+(x>w.back()?1:-1)); } while(w.back()!=H) w.push_back(w.back()+1); return w;}
map<pair<int,int>,int> memo;
int B(int h,int M){ if(h==1)return 1; if(h==2)return 2; auto k=make_pair(h,M); if(memo.count(k))return memo[k]; int b=0; for(int x=0;x<=M;x+=2) b=max(b,2+(1+x)*B(h-2,M-x)); return memo[k]=b;}
// all turn lists with b bends, strict
void gen(int b,vector<V>&out,V cur=V()){ if((int)cur.size()==b){ if(cur.empty()||true) out.push_back(cur); return;}
  int last=cur.empty()?0:cur.back(); bool up=cur.size()%2==0;
  for(int x=1;x<H;x++){ if(up? x>last : x<last){ if(!up&&false)continue; V c=cur;c.push_back(x); gen(b,out,c);} } }
int main(int a,char**v){ H=atoi(v[1]); int M=atoi(v[2]); int maxn=atoi(v[3]); double secs=atof(v[4]);
  map<int,vector<V>> words; for(int b=0;b<=M;b+=2){ vector<V> w; gen(b,w); vector<V> g; for(auto&t:w){ if(!t.empty()&&t.back()>=H) continue; g.push_back(t);} words[b]=g; }
  int claim=B(H,M); int best=0; long cnt=0; vector<V> bt; 
  // partitions of M in bend counts
  vector<vector<int>> parts; function<void(int,int,vector<int>)> rec=[&](int left,int mx,vector<int>c){ if(left==0){parts.push_back(c);return;} if((int)c.size()==maxn)return; for(int b=min(left,mx);b>=2;b-=2){auto d=c;d.push_back(b);rec(left-b,b,d);} }; rec(M,M,{});
  double total=0; for(auto&p:parts){ double c=1; for(int b:p)c*=words[b].size(); total+=c; }
  auto t0=clock(); auto el=[&]{return double(clock()-t0)/CLOCKS_PER_SEC;};
  auto eval=[&](const vector<V>&f){ vector<V>T; for(auto&t:f)T.push_back(expand(t)); int r; cnt++; int e=escape(T,r); if(e>best){best=e;bt=f;} return e;};
  bool ex= total<3e6; 
  if(ex){ for(auto&p:parts){ vector<size_t> i(p.size(),0); bool stop=false; while(!stop){ vector<V>f; bool canon=true; for(size_t k=0;k<p.size();k++){ f.push_back(words[p[k]][i[k]]); if(k&&p[k]==p[k-1]&&i[k]<i[k-1])canon=false;} if(canon)eval(f); if(el()>secs){ex=false;goto done;} size_t k=0; for(;k<p.size();k++){ if(++i[k]<words[p[k]].size())break; i[k]=0;} if(k==p.size())stop=true; } } }
  else while(el()<secs){ auto&p=parts[rng()%parts.size()]; vector<V>f; for(int b:p)f.push_back(words[b][rng()%words[b].size()]); int cur=eval(f); int st=0; while(st<400&&el()<secs){ auto g=f; int k=rng()%g.size(); int b=p[k]; if(rng()%3==0) g[k]=words[b][rng()%words[b].size()]; else { int j=rng()%b; g[k][j]+=(rng()%2?1:-1); V&t=g[k]; bool ok=true; int last=0; for(int z=0;z<b;z++){ if(t[z]<1||t[z]>=H||(z%2==0?t[z]<=last:t[z]>=last))ok=false; last=t[z];} if(!ok)continue;} int e=eval(g); if(e>=cur){ if(e>cur)st=0; cur=e; f=g;} st++; } }
  done:
  printf("H=%d M=%d claim=%d best=%d families=%ld %s%s\n",H,M,claim,best,cnt,ex?"exhaustive":"search",best>claim?" EXCEEDS":""); if(best>=claim||1){ for(auto&t:bt){ printf(" ("); for(int x:t)printf("%d ",x); printf(")"); } puts(""); }
}
