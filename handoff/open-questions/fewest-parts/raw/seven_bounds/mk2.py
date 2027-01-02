s=open('pat.cpp').read()
s=s.replace("void fin(){",r'''
int cyc, ncol; struct Basis{vector<vector<ll>> v;}; vector<vector<double>> bas; 
// returns false if boundary of tri[from..] is dependent on earlier patches; otherwise pushes reduced vector
bool pushPatch(int from){ static int id[12][12]; vector<double> v(144,0); for(size_t j=from;j<tri.size();j++){int q[3]={tri[j].a,tri[j].b,tri[j].c};for(int i=0;i<3;i++){int a=q[i],b=q[(i+1)%3]; if(isH[a][b]) v[min(a,b)*12+max(a,b)]+=a<b?1:-1;}}
 for(auto&u:bas){int p=0;while(fabs(u[p])<1e-7)p++; double f=v[p]/u[p]; for(int i=0;i<144;i++)v[i]-=f*u[i];} double mx=0;int at=0;for(int i=0;i<144;i++)if(fabs(v[i])>mx){mx=fabs(v[i]);at=i;} if(mx<1e-6)return false; (void)at; for(auto&x:v)if(fabs(x)<1e-9)x=0; bas.push_back(v); return true;}
void fin(){''',1)
s=s.replace("void rec(int top,int ci){","void rec(int top,int ci,int st){",1)
s=s.replace(''' int c=ordc[ci];
''',''' int c=ordc[ci];
 if(!nopen&&(int)tri.size()>st){ int left=0; if(!findmin)for(int i=ci+1;i<3;i++)left+=mn[i]>0; int q=bas.size()+1; if(q+left+(dueC[c]>0)>(findmin?cyc-ncol+1:cyc))return; if(!pushPatch(st))return; rec(top,ci,tri.size()); bas.pop_back(); return;}
''',1)
s=s.replace("rec(top,ci+1); return;}","rec(top,ci+1,st); return;}",1)
s=s.replace("rec(max(top,w+1),ci)","rec(max(top,w+1),ci,st)")
s=s.replace("rec(h,0);","rec(h,0,0);")
s=s.replace("int lo[3]; u64 save","cyc=m-h+1; {int p[12];for(int i=0;i<h;i++)p[i]=i;int comps=h;function<int(int)> f=[&](int x){return p[x]==x?x:f(p[x]);};for(int a=0;a<h;a++)for(int b=0;b<a;b++)if(isH[a][b]&&f(a)!=f(b)){p[f(a)]=f(b);comps--;}cyc=m-h+comps;} ncol=0; for(int c=0;c<3;c++){int d=0;for(int a=0;a<h;a++)for(int b=0;b<h;b++)if(isH[a][b])d+=due[a][b][c];ncol+=d>0;} bas.clear(); int lo[3]; u64 save")
open('pat.cpp','w').write(s)
