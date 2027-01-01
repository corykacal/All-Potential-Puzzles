#define main main2
#include "f.cpp"
#undef main
int orders(Press&p,int&masks){ // feasible pickup orders & reachable masks, from so=0
 int s0=p.start(),n=p.N();map<int,vector<int>> ent;map<int,double> dummy;set<int> ms;
 // after a pickup the landing state is not unique, but all states in a mask layer reachable: do DFS on (component) sets
 function<double(int)> rec=[&](int s)->double{int m=s&63;if(m==63)return 1;vector<int>q={s};set<int>seen={s};map<int,int> nxt;for(size_t i=0;i<q.size();i++)for(int d=0;d<4;d++){int t=p.nx(q[i],d);if(t<0)continue;if((t&63)!=m){nxt[t&63]=t;continue;}if(seen.insert(t).second)q.push_back(t);}double r=0;for(auto&x:nxt){ms.insert(x.first);r+=rec(x.second);}return r;};
 int r=rec(s0);masks=ms.size()+1;return r;}
int greedy(Press&p){int s=p.start(),tot=0;while(!p.goal(s)){vector<pair<int,int>>q={{s,0}};set<int>seen={s};bool f=0;for(size_t i=0;i<q.size()&&!f;i++)for(int d=0;d<4;d++){int t=p.nx(q[i].first,d);if(t<0)continue;if((t&63)!=(s&63)){s=t;tot+=q[i].second+1;f=1;break;}if(seen.insert(t).second)q.push_back({t,q[i].second+1});}if(!f)return-1;}return tot;}
vector<int> G(string s,int st){vector<int>v;for(char c:s)if(c!='/')v.push_back(c=='.'?-1:c=='#'?-2:c-'0');v.push_back(st);return v;}
void info(PP&p){for(int o=0;o<24;o++)if(ori[o][1]==0){p.so=o;int m;int r=orders(p,m);printf("    yaw: orders %d (of 120) masks %d/32 greedy %d\n",r,m,greedy(p));}p.so=0;}
int main(int ac,char**av){initO();init3();string w=av[1];
 if(w=="walk"){Base y("yaw5",5,5,2);y.set(G("....F/.?6../..C9./F..<./5..B2",9));auto m=y.eval(1);printf("yaw5 L=%d walk300=%.3f\n",m.L,walk(y,300));
  // cheat inside a captive cage: free yaw (spin while lifted) as extra moves
  Base b("b",4,4,0);b.set(G("...0/.3.3/.43./...4",1));vector<int>d(384,-1),q={b.start()};d[q[0]]=0;int g=-1;for(size_t i=0;i<q.size()&&g<0;i++){int u=q[i];if(b.goal(u)){g=d[u];break;}vector<int>nb;for(int k=0;k<4;k++){int c=b.step(u/24,k);if(c>=0){int o=tipT[u%24][k];nb.push_back(c*24+o);}}for(int v:nb)if(d[v]<0){d[v]=d[u]+1;q.push_back(v);}}printf("captive base board, pegs ignored by rocking/lifting: %d rolls vs 58\n",g);
  for(auto x:{make_pair("...0/..#./5#2./34.1",3),make_pair("2#../1#../3#../450#",14)}){PP p(4,4,0);p.set(G(x.first,x.second));printf("%s\n",x.first);info(p);}}
 if(w=="climb"){int W=atoi(av[3]),H=atoi(av[4]),po=atoi(av[5]);int minord=atoi(av[6]);double sec=atof(av[2]);PP p(W,H,po);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};int B=-1;vector<int>best;long n=0;
  auto sc=[&]{int l=mn(yaws(p));if(l<20)return l;int m;for(int o=0;o<24;o++)if(ori[o][1]==0){p.so=o;int r=orders(p,m);if(r<minord){p.so=0;return 20;}}p.so=0;return l;};
  while(el()<sec){p.randomize();auto cur=p.get();int L=sc();int st=0;while(st<400&&el()<sec){p.set(cur);p.mutate();int l=sc();n++;if(l>=L){if(l>L)st=0;L=l;cur=p.get();}st++;if(l>B){B=l;best=cur;}}}printf("%dx%d posts %d minorders %d evals %ld\n",W,H,po,minord,n);p.set(best);rep(p);info(p);}}
