#include <math.h>
// theta[n], nx1,nx2 neighbor index, per direction: l (free length), c (offset), m weight ; returns E[2], grad
void en(int n,const double*t,const int*a1,const int*a2,double l1,double l2,double c1,double c2,double m1,double m2,double D,double*E,double*g){
  double s1=0,s2=0;for(int i=0;i<n;i++)g[i]=0;
  double L1=l1*l1,L2=l2*l2,k1=m1*D/(l1*n),k2=m2*D/(l2*n);
  for(int i=0;i<n;i++){
    int j=a1[i];double d=t[j]-t[i]+c1;d-=nearbyint(d);double r=sqrt(L1+D*d*d);s1+=r;double q=k1*d/r;g[j]+=q;g[i]-=q;
    j=a2[i];d=t[j]-t[i]+c2;d-=nearbyint(d);r=sqrt(L2+D*d*d);s2+=r;q=k2*d/r;g[j]+=q;g[i]-=q;}
  E[0]=s1/(l1*n);E[1]=s2/(l2*n);}
