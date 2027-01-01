#define LIB
#include "v.cpp"
#include <numeric>
// fair walk: never step straight back to the previous STATE unless forced; budget 300 moves
double walk(Var&v,int budget,int trials=3000){int s=v.start(),win=0;double K=v.moves();for(int t=0;t<trials;t++){int a=s,prev=-1;for(int k=0;k<budget;k++){int c[8],z=0;for(int d=0;d<K;d++){int b=v.nx(a,d);if(b>=0&&b!=prev)c[z++]=b;}int b=z?c[rnd(z)]:prev;if(b<0)break;prev=a;a=b;if(v.goal(a)){win++;break;}}}return double(win)/trials;}
struct PP:Press{int posts;PP(int w,int h,int p):Press("fill",w,h,6,1){posts=p;}void randomize()override{Press::randomize();vector<int>e;for(int i=0;i<W*H;i++)if(c[i]==-1)e.push_back(i);shuffle(e.begin(),e.end(),rng);for(int i=0;i<posts;i++)c[e[i]]=-2;prep();}};
array<int,4> yaws(Press&p){array<int,4>L;int k=0;for(int o=0;o<24;o++)if(ori[o][1]==0){p.so=o;L[k++]=p.eval(0).L;}p.so=0;return L;}
int mn(array<int,4>a){return*min_element(a.begin(),a.end());}
void rep(Press&p){auto y=yaws(p);printf("  %s yaws %d %d %d %d\n",p.show().c_str(),y[0],y[1],y[2],y[3]);for(int o=0;o<24;o++)if(ori[o][1]==0){p.so=o;auto m=p.eval(1);int s=p.start();string g;int a=0;for(char ch:m.path){int d=string("EWNS").find(ch);int t=p.nx(s,d);a++;g+=ch;if((t&63)!=(s&63))g+="*"+to_string(p.c[(t>>6)/24])+" ";s=t;}printf("    L=%d reach=%d br=%.2f dec=%d ways=%.0f dead=%.2f walk300=%.3f  %s\n",m.L,m.reach,m.br,m.dec,m.ways,m.dead,walk(p,300),g.c_str());}p.so=0;fflush(stdout);}
int main(int ac,char**av){initO();init3();string w=av[1];double sec=atof(av[2]);
 if(w=="ex3"){ // all 3x3 boards, star start position by symmetry incl. all cells
  Press p("",3,3,6,1);vector<int>c={-1,-1,-1,0,1,2,3,4,5};map<int,long>h;long n=0,all4=0;int B=0;vector<int>bb;do{vector<int>v=c;int st=find(c.begin(),c.end(),0)-c.begin();if(st!=0&&st!=1&&st!=4)continue;v.push_back(st);p.set(v);auto y=yaws(p);n++;if(mn(y)>0)all4++;h[mn(y)]++;if(mn(y)>B){B=mn(y);bb=v;}}while(next_permutation(c.begin(),c.end()));
  printf("3x3 exhaustive (star at corner/edge/centre) %ld boards, all-yaw-solvable %ld\n",n,all4);for(auto&x:h)printf("%d:%ld ",x.first,x.second);puts("");p.set(bb);rep(p);}
 if(w=="climb"){int W=atoi(av[3]),H=atoi(av[4]),po=atoi(av[5]);PP p(W,H,po);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};int B=-1;vector<int>best;long n=0;while(el()<sec){p.randomize();auto cur=p.get();int L=mn(yaws(p));int st=0;while(st<250&&el()<sec){p.set(cur);p.mutate();int l=mn(yaws(p));n++;if(l>=L){if(l>L)st=0;L=l;cur=p.get();}st++;if(l>B){B=l;best=cur;}}}printf("%dx%d posts %d evals %ld\n",W,H,po,n);p.set(best);rep(p);}
 if(w=="walks"){auto go=[&](Var&&v,vector<int>x){v.set(x);auto m=v.eval(1);printf("%s L=%d walk300=%.3f reach=%d br=%.2f\n",v.name.c_str(),m.L,walk(v,300),m.reach,m.br);};
  auto G=[](string s,int st){vector<int>v;for(char c:s)if(c!='/')v.push_back(c=='.'?-1:c=='#'?-2:c-'0');v.push_back(st);return v;};
  go(Base("base4",4,4,0),G("...0/.3.3/.43./...4",1));go(Base("base5",5,5,0),G("02345/5...2/.23../.125./.....",19));
  go(Base("nested4",4,4,1),G("..2./.053/2221/3.31",3));go(Base("nested5",5,5,1),G("2.414/41143/.2021/4211./2.24.",24));go(Base("yaw5",5,5,2),G("....F/.?6../..C9./F..<./5..B2",4));
  go(Press("press8",4,4,8,0),G(".2../.11./50../310.",2));
  auto T=[&](string s,int a,int b){auto v=G(s,b);v.push_back(a);return v;};go(Two("two3",3,3),T("030/..4/...",6,3));go(Two("two43",4,3),T(".05./30../.2..",7,6));
  auto S=[&](string s,int st){string t;for(char c:s)if(c!='|')t+=c;return G(t,st);};go(Shell("shell2",2),S(".1.3|455.|.1..|.1.2|021.|..45|",19));go(Shell("shell3",3),S(".1.1.1404|....31.44|..15.5.53|42535333.|...2221..|12.5..221|",47));
  go(Dom("dom5",5,5),G(".51../...../5..../01..1/213..",3));go(Dom("dom6",6,6),G("5..1../2..4../...103/..1.../.....5/.4...1",24));}
}
