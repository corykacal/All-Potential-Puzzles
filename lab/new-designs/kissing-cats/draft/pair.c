void pairtab(int F,int n,const double*A,int m,const double*B,double cl,unsigned char*T,unsigned char*Tt){
 for(int i=0;i<F;i++)for(int j=0;j<F;j++){const double*a=A+i*n*4,*b=B+j*m*4;int h=0;
  for(int p=0;p<n&&!h;p++)for(int q=0;q<m;q++){double x=a[4*p]-b[4*q],y=a[4*p+1]-b[4*q+1],z=a[4*p+2]-b[4*q+2],r=a[4*p+3]+b[4*q+3]+cl;if(x*x+y*y+z*z<r*r){h=1;break;}}
  T[i*F+j]=h;Tt[j*F+i]=h;}}
