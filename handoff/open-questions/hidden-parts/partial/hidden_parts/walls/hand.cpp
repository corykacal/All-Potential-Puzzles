// layouts on which both hand rules are long
#include <bits/stdc++.h>
using namespace std;int R,C;vector<vector<int>> id;int dr[4]={0,1,0,-1},dc[4]={1,0,-1,0};
int E=0;int en[20][4];
int run(unsigned w,int turn,int start){unsigned felt=0;int v=0,d=start,c=0;while(v!=R*C-1){ // try from hand side
  int o=(d+turn+4)%4;for(int q=0;q<4;q++,o=(o-turn+4)%4){int e=en[v][o];if(e<0||(felt>>e&1))continue;c++;if(w>>e&1){felt|=1u<<e;continue;}v+=dr[o]*C+dc[o];d=o;break;}if(c>500)return -1;}return c;}
int main(int a,char**b){R=atoi(b[1]);C=atoi(b[2]);memset(en,-1,sizeof en);for(int i=0;i<R;i++)for(int j=0;j<C;j++){int v=i*C+j;if(j+1<C){en[v][0]=en[v+1][2]=E++;}if(i+1<R){en[v][1]=en[v+C][3]=E++;}}
 int best=0;unsigned bw=0;int bl=99;for(unsigned w=0;w<(1u<<E);w++){if(__builtin_popcount(w)>(R-1)*(C-1))continue;// reach
  int q[20],h=0,t=0,ds[20];fill(ds,ds+20,-1);q[t++]=0;ds[0]=0;while(h<t){int v=q[h++];for(int o=0;o<4;o++){int e=en[v][o];if(e<0||(w>>e&1))continue;int u=v+dr[o]*C+dc[o];if(ds[u]<0){ds[u]=ds[v]+1;q[t++]=u;}}}
  if(ds[R*C-1]<0)continue;int x=run(w,1,0),y=run(w,-1,1);int m=min(x,y);if(m>best||(m==best&&ds[R*C-1]<bl)){best=m;bl=ds[R*C-1];bw=w;}}
 printf("%dx%d both hands at least %d, %d and %d, open way %d, walls %d\n",R,C,best,run(bw,1,0),run(bw,-1,1),bl,__builtin_popcount(bw));
 auto W=[&](int v,int o){return en[v][o]<0||(bw>>en[v][o]&1);};string l="+";for(int j=0;j<C;j++)l+="---+";puts(l.c_str());for(int i=0;i<R;i++){string m="|",n="+";for(int j=0;j<C;j++){int v=i*C+j;m+=v==0?" S ":v==R*C-1?" G ":"   ";m+=W(v,0)?"|":" ";n+=W(v,1)?"---+":"   +";}puts(m.c_str());puts(n.c_str());}}
