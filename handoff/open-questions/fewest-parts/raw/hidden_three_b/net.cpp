// rule level check of the net lock. state: 6q bits (U1 U2 U3 T1 T2 T3)
#include <bits/stdc++.h>
using namespace std; typedef unsigned u;
int main(int c,char**v){int q=atoi(v[1]);int cls=c>2?atoi(v[2]):3;int k=q*q,n=6*q;vector<u> D(1u<<n,0);u full=(1u<<q)-1;
 auto val=[&](int i,int a){int x=i/q,y=i%q;return a==0?x:a==1?y:(x+y)%q;};
 long cnt=0;
 for(u s=0;s<(1u<<n);s++){u P[3],Q[3];for(int a=0;a<3;a++){P[a]=s>>(a*q)&full;Q[a]=s>>((a+3)*q)&full;if(a>=cls)P[a]=Q[a]=0;}
  if(cls<3&&(s>>(2*q)&full||s>>(5*q)&full))continue;
  bool W=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b&&P[a]&&Q[b])W=1;if(!W)continue;
  u d=0;for(int i=0;i<k;i++){bool n=0,f=0;for(int a=0;a<3;a++){n|=P[a]>>val(i,a)&1;f|=Q[a]>>val(i,a)&1;}if(n&&f)d|=1u<<i;}
  if(!d){puts("ALL OFF");return 1;}D[s]=d;cnt++;}
 printf("q %d k %d allowed states %ld\n",q,k,cnt);
 vector<u> mark(1u<<n,0);long bad=0;
 for(u Y=1;Y<(1u<<k);Y++){ long tot=0;u st=0;bool have=0; for(u s=0;s<(1u<<n);s++)if(D[s]&&!(D[s]&~Y)){tot++;if(!have){st=s;have=1;}}
  if(!have){bad++;continue;} vector<u> S{st};mark[st]=Y;long r=1;while(S.size()){u s=S.back();S.pop_back();for(int b=0;b<n;b++){u t=s^(1u<<b);if(D[t]&&!(D[t]&~Y)&&mark[t]!=Y){mark[t]=Y;r++;S.push_back(t);}}}
  if(r!=tot){bad++; if(bad<4)printf("Y %x falls apart %ld of %ld\n",Y,r,tot);} }
 printf("bad %ld\n",bad);}
