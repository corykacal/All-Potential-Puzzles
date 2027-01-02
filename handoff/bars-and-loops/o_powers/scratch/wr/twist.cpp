// BFS over boundary words, charges up to a sign on every maximal run of charged letters (neutral vertices may have torsion holonomy).
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unordered_map>
#include <deque>
using namespace std;
typedef string W;
static inline int ty(unsigned char c){return c%3;} static inline int ch(unsigned char c){return c/3-20;}
static inline char mk(int t,int q){return (char)(t+3*(q+20));}
int R,LMAX,DMAX;
struct Info{W par;int d;string how;};
unordered_map<W,Info> seen;
static W canon(W w){int L=w.size();for(int i=0;i<L;){if(!ch(w[i])){i++;continue;}int j=i;while(j<L&&ch(w[j]))j++;if(ch(w[i])<0)for(int k=i;k<j;k++)w[k]=mk(ty(w[k]),-ch(w[k]));i=j;}return w;}
int main(int argc,char**argv){R=atoi(argv[1]);LMAX=atoi(argv[2]);DMAX=atoi(argv[3]);long cap=atol(argv[4]);int want=argc>5?atoi(argv[5]):1;
  W s;s+=mk(2,0);s+=mk(0,1);s+=mk(1,0);deque<W> q;q.push_back(s);seen[s]={"",0,"start"};
  long n=0;int got=0;
  while(!q.empty()){W w=q.front();q.pop_front();Info in=seen[w];int L=w.size();n++;
    int i=-1;for(int k=1;k<L-1;k++)if(ch(w[k])){i=k;break;}
    if(i<0){printf("FOUND triangles=%d states=%zu\n",in.d,seen.size());W c=w;while(1){Info I=seen[c];printf("  %3d %-10s ",I.d,I.how.c_str());for(unsigned char x:c)printf("%c%+d ","xyz"[ty(x)],ch(x));printf("\n");if(I.par.empty())break;c=I.par;}if(++got>=want)return 0;continue;}
    if(in.d>=DMAX)continue;
    auto push=[&](W nw,int add,const char*how){if((int)nw.size()>LMAX||nw.size()<3)return;nw=canon(nw);if(seen.count(nw))return;if((long)seen.size()>cap)return;seen[nw]={w,in.d+add,how};q.push_back(nw);};
    int a=ty(w[i]),b=ty(w[i+1]);int st=(b-a+3)%3;int third=3-a-b;bool white=st==2;bool last=(i+1==L-1);
    int na=ch(w[i]),nb=ch(w[i+1]);
    if(white){if(!last){int c=-(na+nb);if(abs(c)<=R){push(w.substr(0,i+1)+string(1,mk(third,c))+w.substr(i+1),1,"Wnew");}}}
    else for(int c=-R;c<=R;c++)push(w.substr(0,i+1)+string(1,mk(third,c))+w.substr(i+1),1,"Bnew");
    {int p=ty(w[i-1]);int np=ch(w[i-1]);if(p==third){ // close i; i-1 neutral because i is leftmost charged
      bool ok=true;if(white){if(last||i-1==0)ok=false;else ok=np+na+nb==0;}
      if(ok)push(w.substr(0,i)+w.substr(i+1),1,white?"Wclose":"Bclose");}}
    if(!last){int p=ty(w[i+2]);int nc=ch(w[i+2]);if(p==third){
      if(white){if(i+2!=L-1){ if(nb){if(na+nb+nc==0)push(w.substr(0,i+1)+w.substr(i+2),1,"Wclose+");}
                 else if(abs(na)==abs(nc)){ // neutral letter closes: free relative sign
                   W nw=w.substr(0,i+1)+w.substr(i+2);int j=i+1;int f=(nc==-na)?1:-1;if(f<0)while(j<(int)nw.size()&&ch(nw[j])){nw[j]=mk(ty(nw[j]),-ch(nw[j]));j++;}push(nw,1,"Wclose0");}}}
      else { if(nb)push(w.substr(0,i+1)+w.substr(i+2),1,"Bclose+");
             else {W nw=w.substr(0,i+1)+w.substr(i+2);push(nw,1,"Bclose0");int j=i+1;while(j<(int)nw.size()&&ch(nw[j])){nw[j]=mk(ty(nw[j]),-ch(nw[j]));j++;}push(nw,1,"Bclose0-");}}}}
    // folds
    if(i-1>0&&!last&&ty(w[i-1])==ty(w[i+1])&&ch(w[i-1])==nb&&nb==0)push(w.substr(0,i)+w.substr(i+2),0,"fold");
    if(!last&&i+2<L-1&&ty(w[i])==ty(w[i+2])){int nc=ch(w[i+2]);
      if(nb){if(na==nc)push(w.substr(0,i+1)+w.substr(i+3),0,"fold+");}
      else if(abs(na)==abs(nc)){W nw=w.substr(0,i+1)+w.substr(i+3);int j=i+1;if(nc==-na)while(j<(int)nw.size()&&ch(nw[j])){nw[j]=mk(ty(nw[j]),-ch(nw[j]));j++;}push(nw,0,"fold0");}}
  }
  printf("none; states %zu expanded %ld\n",seen.size(),n);}
