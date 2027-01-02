// find disconnected M_Y; for each, a pair of poses and a minimal separator
#include <string.h>
#include <stdlib.h>
// nb: N*deg neighbour table (-1 none). out: records [Yindex,u,o,len,sep...], terminated; returns number of ints
int cuts(int N,int deg,const int*nb,const unsigned char*L,const int*D,int nY,const int*Y,int maxc,int maxout,int*out){
  static int q[1<<20],lab[1<<20],m2[1<<20]; int no=0,nc=0;
  for(int y=0;y<nY&&nc<maxc;y++){
    int ym=Y[y],c=0; for(int i=0;i<N;i++)lab[i]=(L[i]&&!(D[i]&~ym))?-1:-2;
    int first[4096];int sz[4096];
    for(int i=0;i<N;i++)if(lab[i]==-1){ if(c>=4096)break; int h=0,t=0;q[t++]=i;lab[i]=c;first[c]=i;
      while(h<t){int u=q[h++];for(int d=0;d<deg;d++){int v=nb[u*deg+d];if(v>=0&&lab[v]==-1){lab[v]=c;q[t++]=v;}}} sz[c]=t;c++;}
    if(c<2)continue;
    int big=0;for(int k=1;k<c;k++)if(sz[k]>sz[big])big=k;
    int used=0;
    for(int k=0;k<c&&used<6;k++){ if(k==big)continue; used++;
      for(int dir=0;dir<2;dir++){
      // separator near k (dir 0) or near big (dir 1)
      int A=dir?big:k,B=dir?k:big; int o=first[B],u=first[A];
      memset(m2,0,sizeof(int)*N);
      for(int i=0;i<N;i++)if(lab[i]==A){m2[i]=1;}
      for(int i=0;i<N;i++)if(lab[i]==A)for(int d=0;d<deg;d++){int v=nb[i*deg+d];if(v>=0&&lab[v]!=A)m2[v]=2;}
      int h=0,t=0;q[t++]=o;m2[o]=3;
      while(h<t){int w=q[h++];for(int d=0;d<deg;d++){int v=nb[w*deg+d];if(v<0)continue;if(m2[v]==2)m2[v]=4;else if(m2[v]==0){m2[v]=3;q[t++]=v;}}}
      int start=no; if(no+4+N>maxout)return no;
      out[no++]=y;out[no++]=u;out[no++]=o;int lp=no++;int len=0;
      for(int i=0;i<N;i++)if(m2[i]==4){out[no++]=i;len++;}
      out[lp]=len;}
    }
    nc++;
  }
  return no;
}
