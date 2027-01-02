// BFS over boundary words. letters: (type 0..2, charge). word[0]=p_C (type 2), last=p_B (type 1). start: (2,0)(0,1)(1,0)
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unordered_map>
#include <vector>
#include <deque>
using namespace std;
typedef string W; // each char: type + 3*(charge+20)
static inline int ty(unsigned char c){return c%3;} static inline int ch(unsigned char c){return c/3-20;}
static inline char mk(int t,int q){return (char)(t+3*(q+20));}
int R,LMAX,DMAX;
struct Info{W par;int d;string how;};
unordered_map<W,Info> seen; 
int main(int argc,char**argv){R=atoi(argv[1]);LMAX=atoi(argv[2]);DMAX=atoi(argv[3]);long cap=atol(argv[4]);
  W s;s+=mk(2,0);s+=mk(0,1);s+=mk(1,0);deque<W> q;q.push_back(s);seen[s]={"",0,"start"};
  long n=0;
  while(!q.empty()){W w=q.front();q.pop_front();Info in=seen[w];int L=w.size();n++;
    int i=-1;for(int k=1;k<L-1;k++)if(ch(w[k])){i=k;break;}
    if(i<0){printf("FOUND triangles=%d\n",in.d);W c=w;while(1){Info I=seen[c];printf("  %3d %-10s ",I.d,I.how.c_str());for(unsigned char x:c)printf("%c%+d ","xyz"[ty(x)],ch(x));printf("\n");if(I.par.empty())break;c=I.par;}return 0;}
    if(in.d>=DMAX)continue;
    auto push=[&](const W&nw,int add,const char*how){if((int)nw.size()>LMAX||nw.size()<3||seen.count(nw))return;if((long)seen.size()>cap)return;seen[nw]={w,in.d+add,how};q.push_back(nw);};
    // attach at edge (i,i+1)
    int a=ty(w[i]),b=ty(w[i+1]);int st=(b-a+3)%3; // 1 -> outer black, 2 -> outer white
    int third=3-a-b; bool white=st==2;
    bool last=(i+1==L-1);
    // new vertex
    if(white){ if(!last){int c=-(ch(w[i])+ch(w[i+1]));if(abs(c)<=R){W nw=w.substr(0,i+1)+string(1,mk(third,c))+w.substr(i+1);push(nw,1,"Wnew");}} }
    else for(int c=-R;c<=R;c++){W nw=w.substr(0,i+1)+string(1,mk(third,c))+w.substr(i+1);push(nw,1,"Bnew");}
    // close i with i-1
    {int p=ty(w[i-1]); if(p==third){bool ok=true;if(white){if(last||i-1==0)ok=false;else ok=ch(w[i-1])+ch(w[i])+ch(w[i+1])==0;}
      if(ok){W nw=w.substr(0,i)+w.substr(i+1);push(nw,1,white?"Wclose":"Bclose");}}}
    // close i+1 with i+2
    if(!last){int p=ty(w[i+2]);if(p==third){bool ok=true;if(white){if(i+2==L-1)ok=false;else ok=ch(w[i+2])+ch(w[i])+ch(w[i+1])==0;}
      if(ok){W nw=w.substr(0,i+1)+w.substr(i+2);push(nw,1,white?"Wclose+":"Bclose+");}}}
    // fold at i : w[i-1]==w[i+1]
    if(i-1>0&&!last&&w[i-1]==w[i+1]){W nw=w.substr(0,i)+w.substr(i+2);push(nw,0,"fold");}
    // fold at i+1: w[i]==w[i+2]
    if(!last&&i+2<L-1&&w[i]==w[i+2]){W nw=w.substr(0,i+1)+w.substr(i+3);push(nw,0,"fold+");}
  }
  printf("none; states %zu expanded %ld\n",seen.size(),n);}
