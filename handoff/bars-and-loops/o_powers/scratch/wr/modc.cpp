// BFS over boundary words with charges in Z/o. letter = type + 3*charge. word[0]=p_C(type2,0), last=p_B(type1,0); start z0 x1 y0
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unordered_map>
#include <deque>
using namespace std;
typedef string W;
static inline int ty(unsigned char c){return c%3;} static inline int ch(unsigned char c){return c/3;}
static inline char mk(int t,int q){return (char)(t+3*q);}
int O,LMAX,DMAX;
struct Info{W par;int d;const char*how;};
unordered_map<W,Info> seen;
int main(int argc,char**argv){O=atoi(argv[1]);LMAX=atoi(argv[2]);DMAX=atoi(argv[3]);long cap=atol(argv[4]);
  W s;s+=mk(2,0);s+=mk(0,1);s+=mk(1,0);deque<W> q;q.push_back(s);seen[s]={"",0,"start"};long n=0;
  while(!q.empty()){W w=q.front();q.pop_front();Info in=seen[w];int L=w.size();n++;
    int i=-1;for(int k=1;k<L-1;k++)if(ch(w[k])){i=k;break;}
    if(i<0){printf("FOUND o=%d triangles=%d states=%zu\n",O,in.d,seen.size());W c=w;while(1){Info I=seen[c];printf("  %3d %-8s ",I.d,I.how);for(unsigned char x:c)printf("%c%d ","xyz"[ty(x)],ch(x));printf("\n");if(I.par.empty())break;c=I.par;}return 0;}
    if(in.d>=DMAX)continue;
    auto push=[&](const W&nw,int add,const char*how){if((int)nw.size()>LMAX||nw.size()<3||seen.count(nw))return;if((long)seen.size()>cap)return;seen[nw]={w,in.d+add,how};q.push_back(nw);};
    int a=ty(w[i]),b=ty(w[i+1]);int st=(b-a+3)%3;int third=3-a-b;bool white=st==2;bool last=(i+1==L-1);int na=ch(w[i]),nb=ch(w[i+1]);
    if(white){if(!last)push(w.substr(0,i+1)+string(1,mk(third,(2*O-na-nb)%O))+w.substr(i+1),1,"Wnew");}
    else for(int c=0;c<O;c++)push(w.substr(0,i+1)+string(1,mk(third,c))+w.substr(i+1),1,"Bnew");
    if(ty(w[i-1])==third){bool ok=true;if(white){if(last||i-1==0)ok=false;else ok=(ch(w[i-1])+na+nb)%O==0;}if(ok)push(w.substr(0,i)+w.substr(i+1),1,white?"Wclose":"Bclose");}
    if(!last&&ty(w[i+2])==third){bool ok=true;if(white){if(i+2==L-1)ok=false;else ok=(ch(w[i+2])+na+nb)%O==0;}if(ok)push(w.substr(0,i+1)+w.substr(i+2),1,white?"Wclose+":"Bclose+");}
    if(i-1>0&&!last&&w[i-1]==w[i+1])push(w.substr(0,i)+w.substr(i+2),0,"fold");
    if(!last&&i+2<L-1&&w[i]==w[i+2])push(w.substr(0,i+1)+w.substr(i+3),0,"fold+");
  }
  printf("none o=%d L=%d; states %zu expanded %ld\n",O,LMAX,seen.size(),n);}
