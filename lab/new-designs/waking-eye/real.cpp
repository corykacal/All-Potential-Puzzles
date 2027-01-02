#include <bits/stdc++.h>
using namespace std; const int A=47,B=51; static unsigned char F[4][A][B];
int main(int c,char**v){ FILE*f=fopen(v[1],"rb"); if(fread(F,1,sizeof F,f)!=sizeof F)return 1; 
 auto ok=[&](int u,int d,int l,int r){return F[0][u][l]&&F[1][d][l]&&F[2][u][r]&&F[3][d][r];};
 auto id=[&](int u,int d,int l,int r){return ((u*A+d)*B+l)*B+r;}; vector<short> D((size_t)A*A*B*B,-1); vector<int> q={id(0,0,0,0)}; D[q[0]]=0; long freeN=0; 
 for(size_t i=0;i<q.size();i++){int x=q[i]; int s[4]={x/(B*B*A),x/(B*B)%A,x/B%B,x%B}; for(int k=0;k<4;k++)for(int e=-1;e<2;e+=2){int t[4]={s[0],s[1],s[2],s[3]}; while(1){t[k]+=e; if(t[k]<0||t[k]>=(k<2?A:B)||!ok(t[0],t[1],t[2],t[3]))break; int y=id(t[0],t[1],t[2],t[3]); if(D[y]<0){D[y]=D[x]+1;q.push_back(y);} } } }
 int g=D[id(A-1,A-1,B-1,B-1)]; printf("real solids: pushes from shut to open %d, reached samples %zu\n",g,q.size());
 int R[3]={0,21,46},C[3]={0,16,50}; int n=0; set<vector<int>> S; for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++)if(D[id(R[a],R[b],C[c],C[d])]>=0)n++; printf("stops reached %d of 81\n",n); }
