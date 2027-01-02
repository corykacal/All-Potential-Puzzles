// test: unsolvable connected reversible box without wheel -> stable quotient is a proper cover. random n, d
#include <bits/stdc++.h>
using namespace std; typedef array<unsigned char,16> Map; int n; mt19937_64 rg(1);
int P[16];int fnd(int x){return P[x]==x?x:P[x]=fnd(P[x]);}
int main(int c,char**v){ n=atoi(v[1]);int d=atoi(v[2]);long T=atol(v[3]); rg.seed(c>4?atoi(v[4]):1); int cf=c>5?atoi(v[5]):0; // cf: fibre-respecting start with fibre cf, perturbed
  long uns=0,nw=0,cex=0;map<int,long> rk; long trivst=0;
  for(long it=0;it<T;it++){ vector<Map> b; vector<vector<int>> ps;
    for(int k=0;k<d;k++){ vector<int> p(n,-1); 
      if(cf){ // random partial injection on base n/cf, lifted with random fibre perms, fibres partly cut into sub-blocks
        int B=n/cf; vector<int> q(B);iota(q.begin(),q.end(),0);shuffle(q.begin(),q.end(),rg);int cut=rg()%4;
        for(int i=0;i<B;i++){ vector<int> f(cf);iota(f.begin(),f.end(),0);shuffle(f.begin(),f.end(),rg); int mode=rg()%4; if(mode==0)continue; for(int y=0;y<cf;y++){ if(mode==1&&(rg()&1))continue; p[i*cf+y]=q[i]*cf+f[y];}}
      } else { vector<int> q(n);iota(q.begin(),q.end(),0);shuffle(q.begin(),q.end(),rg);int pr=rg()%4; for(int i=0;i<n;i++)if((int)(rg()%4)>=pr)p[i]=q[i]; }
      Map f,g;for(int i=0;i<n;i++)f[i]=g[i]=i;for(int i=0;i<n;i++)if(p[i]>=0){f[i]=p[i];g[p[i]]=i;} b.push_back(f);b.push_back(g);ps.push_back(p);}
    int s=1,o=0;while(s!=o){o=s;for(auto&m:b)for(int i=0;i<n;i++)if(s>>i&1)s|=1<<m[i];} if(s!=(1<<n)-1)continue;
    bool M[16][16];for(int i=0;i<n;i++)for(int j=0;j<n;j++)M[i][j]=i==j; bool full=1;
    for(bool ch=1;ch;){ch=0;full=1;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(!M[i][j]){for(auto&m:b)if(M[m[i]][m[j]]){M[i][j]=M[j][i]=1;ch=1;break;} if(!M[i][j])full=0;}}
    if(full)continue; uns++;
    for(int i=0;i<n;i++)P[i]=i; for(auto&m:b)for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(m[i]==m[j])P[fnd(i)]=fnd(j);
    auto close=[&](){for(bool ch=1;ch;){ch=0;for(auto&m:b)for(int i=0;i<n;i++){int j=fnd(i);if(fnd(m[i])!=fnd(m[j])){P[fnd(m[i])]=fnd(m[j]);ch=1;}}}};
    close();bool wheel=0;for(int i=1;i<n;i++)if(fnd(i)!=fnd(0))wheel=1; if(wheel)continue; nw++;
    bool St[16][16];memcpy(St,M,sizeof M);for(bool ch=1;ch;){ch=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(St[i][j])for(auto&m:b)if(!St[m[i]][m[j]]){St[i][j]=0;ch=1;break;}}
    bool tr=1;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(St[i][j])tr=0; trivst+=tr;
    // rank: greedy
    {unsigned X=(1<<n)-1; map<unsigned,int> dummy; while(1){int a=-1,z=-1;for(int i=0;i<n&&a<0;i++)for(int j=0;j<i;j++)if((X>>i&1)&&(X>>j&1)&&M[i][j]){a=i;z=j;break;} if(a<0)break; // bfs pair
        vector<int> pr(n*n,-2),pl(n*n,-1);deque<int>q;q.push_back(a*n+z);pr[a*n+z]=-1;int e=-1;while(q.size()){int x=q.front();q.pop_front();if(x/n==x%n){e=x;break;}for(int l=0;l<(int)b.size();l++){int y=b[l][x/n]*n+b[l][x%n];if(pr[y]==-2){pr[y]=x;pl[y]=l;q.push_back(y);}}}
        vector<int> w;for(int x=e;pr[x]>=0;x=pr[x])w.push_back(pl[x]);reverse(w.begin(),w.end());for(int l:w){unsigned Y=0;for(int i=0;i<n;i++)if(X>>i&1)Y|=1u<<b[l][i];X=Y;}} rk[__builtin_popcount(X)]++;}
    bool found=0; for(int a=0;a<n&&!found;a++)for(int z=0;z<a&&!found;z++)if(!M[a][z]){for(int i=0;i<n;i++)P[i]=i;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(St[i][j])P[fnd(i)]=fnd(j);P[fnd(a)]=fnd(z);close();bool ok=1;for(int i=0;i<n&&ok;i++)for(int j=0;j<i;j++)if(fnd(i)==fnd(j)&&M[i][j]&&!St[i][j]){ok=0;break;}if(ok)found=1;}
    if(!found){cex++;if(cex<4){printf("CEX ");for(auto&p:ps){printf("[");for(int x:p)printf("%d ",x);printf("]");}puts("");}}}
  printf("n=%d d=%d unsolvable %ld nowheel %ld trivial stab %ld cex %ld ranks:",n,d,uns,nw,trivst,cex);for(auto&k:rk)printf(" %d:%ld",k.first,k.second);puts("");}
