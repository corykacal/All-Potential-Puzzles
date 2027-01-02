// Draws one frame: z-buffer, soft shadow and sky light from many depth maps, drawn edges. cc -O3 -march=native -o draw draw.c -lm
// stdin: header (ints w h ntri, floats right3 up3 fwd3 mid3 W ground), then ntri * (9 pos, 9 normals, 3 rgb) floats. stdout: w*h*3 bytes.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
typedef float F; typedef struct {F x,y,z;} V;
static V sub(V a,V b){return (V){a.x-b.x,a.y-b.y,a.z-b.z};} static F dot(V a,V b){return a.x*b.x+a.y*b.y+a.z*b.z;}
static V mul(V a,F s){return (V){a.x*s,a.y*s,a.z*s};} static V add(V a,V b){return (V){a.x+b.x,a.y+b.y,a.z+b.z};}
static V cross(V a,V b){return (V){a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x};} static V unit(V a){return mul(a,1/(sqrtf(dot(a,a))+1e-12f));}
typedef struct {V p[3],n[3],c;} T;
static void need(void*p,size_t n){if(fread(p,1,n,stdin)!=n)exit(2);}
int main(){
  int h3[3]; need(h3,12); int w=h3[0],h=h3[1],n=h3[2]; F h14[14]; need(h14,56);
  V R=*(V*)h14,U=*(V*)(h14+3),D=*(V*)(h14+6),M=*(V*)(h14+9); F W=h14[12],ground=h14[13];
  T*t=malloc(sizeof(T)*(n+2)); need(t,sizeof(T)*n);
  F big=W*6; V g[4]={{M.x-big,M.y-big,ground},{M.x+big,M.y-big,ground},{M.x+big,M.y+big,ground},{M.x-big,M.y+big,ground}};
  V up={0,0,1}; t[n]=(T){{g[0],g[1],g[2]},{up,up,up},{-1,0,0}}; t[n+1]=(T){{g[0],g[2],g[3]},{up,up,up},{-1,0,0}};
  int S=getenv("DRAW_FAST")?1:2; int w2=w*S,h2=h*S; F sc=w2/W; size_t N=(size_t)w2*h2;
  F*z=malloc(4*N); int*id=malloc(4*N); for(size_t i=0;i<N;i++){z[i]=1e30f;id[i]=-1;}
  V*P=malloc(sizeof(V)*N),*Q=malloc(sizeof(V)*N);
  for(int k=0;k<n+2;k++){ F x[3],y[3],d[3]; for(int i=0;i<3;i++){V q=sub(t[k].p[i],M);x[i]=w2*.5f+dot(q,R)*sc;y[i]=h2*.5f-dot(q,U)*sc;d[i]=dot(q,D);}
    F A=(x[1]-x[0])*(y[2]-y[0])-(x[2]-x[0])*(y[1]-y[0]); if(A>=-1e-9f)continue; // back faces away
    int x0=fmaxf(0,floorf(fminf(x[0],fminf(x[1],x[2])))),x1=fminf(w2-1,ceilf(fmaxf(x[0],fmaxf(x[1],x[2])))),y0=fmaxf(0,floorf(fminf(y[0],fminf(y[1],y[2])))),y1=fminf(h2-1,ceilf(fmaxf(y[0],fmaxf(y[1],y[2]))));
    for(int j=y0;j<=y1;j++)for(int i=x0;i<=x1;i++){F px=i+.5f,py=j+.5f; F a=((x[1]-px)*(y[2]-py)-(x[2]-px)*(y[1]-py))/A,b=((x[2]-px)*(y[0]-py)-(x[0]-px)*(y[2]-py))/A,c=1-a-b;
      if(a<-1e-5f||b<-1e-5f||c<-1e-5f)continue; F e=a*d[0]+b*d[1]+c*d[2]; size_t o=(size_t)j*w2+i; if(e<z[o]){z[o]=e;id[o]=k;
        P[o]=add(add(mul(t[k].p[0],a),mul(t[k].p[1],b)),mul(t[k].p[2],c)); Q[o]=unit(add(add(mul(t[k].n[0],a),mul(t[k].n[1],b)),mul(t[k].n[2],c)));}}}
  // lights: key lamp as a patch of directions, sky as a dome. Each direction gets one depth map over the object.
  V lo={1e30f,1e30f,1e30f},hi={-1e30f,-1e30f,-1e30f}; for(int k=0;k<n;k++)for(int i=0;i<3;i++){V p=t[k].p[i];lo.x=fminf(lo.x,p.x);lo.y=fminf(lo.y,p.y);lo.z=fminf(lo.z,p.z);hi.x=fmaxf(hi.x,p.x);hi.y=fmaxf(hi.y,p.y);hi.z=fmaxf(hi.z,p.z);}
  V mid=mul(add(lo,hi),.5f); F rad=.5f*sqrtf(dot(sub(hi,lo),sub(hi,lo)))+1e-3f;
  V back=unit((V){-D.x,-D.y,0}); // toward the viewer, level
  F*key=calloc(N,4),*sky=calloc(N,4); int fast=getenv("DRAW_FAST")!=0; int KN=fast?10:20,SN=fast?26:52; const int Z=fast?500:900; F*m=malloc(4*Z*Z); F cell=2*rad/Z;
  V K=unit(add(add(mul(R,-.55f),mul(back,.55f)),(V){0,0,1.15f}));
  for(int l=0;l<KN+SN;l++){ V L; F u=(l<KN?(l+.5f)/KN:(l-KN+.5f)/SN),ph=2.399963f*l;
    if(l<KN){V a=unit(cross(K,(V){0,0,1})),b=cross(K,a);F r=.2f*sqrtf(u);L=unit(add(K,add(mul(a,r*cosf(ph)),mul(b,r*sinf(ph)))));}
    else {F cz=sqrtf(1-u*.98f),s=sqrtf(1-cz*cz);L=(V){s*cosf(ph),s*sinf(ph),cz};}
    V a=unit(cross(fabsf(L.z)<.99f?(V){0,0,1}:(V){1,0,0},L)),b=cross(L,a); for(int i=0;i<Z*Z;i++)m[i]=-1e30f;
    for(int k=0;k<n;k++){F x[3],y[3],d[3];for(int i=0;i<3;i++){V q=sub(t[k].p[i],mid);x[i]=(dot(q,a)+rad)/cell;y[i]=(dot(q,b)+rad)/cell;d[i]=dot(q,L);}
      F A=(x[1]-x[0])*(y[2]-y[0])-(x[2]-x[0])*(y[1]-y[0]);if(A<=1e-9f)continue; // faces that look at the light
      int x0=fmaxf(0,floorf(fminf(x[0],fminf(x[1],x[2])))),x1=fminf(Z-1,ceilf(fmaxf(x[0],fmaxf(x[1],x[2])))),y0=fmaxf(0,floorf(fminf(y[0],fminf(y[1],y[2])))),y1=fminf(Z-1,ceilf(fmaxf(y[0],fmaxf(y[1],y[2]))));
      F ia=1/A,dax=-(y[2]-y[1])*ia,dbx=-(y[0]-y[2])*ia;
      for(int j=y0;j<=y1;j++){F py=j+.5f,px=x0+.5f;F aa=((x[1]-px)*(y[2]-py)-(x[2]-px)*(y[1]-py))*ia,bb=((x[2]-px)*(y[0]-py)-(x[0]-px)*(y[2]-py))*ia;
        for(int i=x0;i<=x1;i++,aa+=dax,bb+=dbx){F c=1-aa-bb;if(aa<0||bb<0||c<0)continue;F e=aa*d[0]+bb*d[1]+c*d[2];if(e>m[j*Z+i])m[j*Z+i]=e;}}}
    F*out=l<KN?key:sky;
    for(size_t o=0;o<N;o++){if(id[o]<0)continue;F c=dot(Q[o],L);if(c<=0)continue;V q=sub(add(P[o],mul(Q[o],cell*1.6f)),mid);int i=(dot(q,a)+rad)/cell,j=(dot(q,b)+rad)/cell;
      int lit=i<0||j<0||i>=Z||j>=Z||m[j*Z+i]<=dot(q,L)+cell*(.6f+1.2f*sqrtf(1-c*c)/(c+.15f)); if(lit)out[o]+=l<KN?c/KN:1.0f/SN*(c>0?1:0)*(.35f+.65f*c);}}
  unsigned char*px=malloc(3*(size_t)w*h); V bg={.855f,.887f,.921f}; // linear of #eef2f6
  F full=0;for(int l=0;l<SN;l++){F u=(l+.5f)/SN;F cz=sqrtf(1-u*.98f);full+=(.35f+.65f*cz)/SN;} F kz=K.z;
  for(int j=0;j<h;j++)for(int i=0;i<w;i++){V s={0,0,0};
    for(int b=0;b<S;b++)for(int a=0;a<S;a++){int x=i*S+a,y=j*S+b;size_t o=(size_t)y*w2+x;V c;int k=id[o];
      if(k<0)c=bg; else if(k>=n){F f=(.45f*key[o]/kz+.55f*sky[o]/full);f=.30f+.70f*f;if(f>1)f=1;c=mul(bg,f);}
      else {V q=Q[o];F fill=fmaxf(0,dot(q,unit(add(mul(R,.9f),mul(back,.6f)))));F under=.5f-.5f*q.z;F e=.05f+.86f*key[o]+.52f*sky[o]+.13f*fill+.07f*under;
        V H=unit(add(K,mul(D,-1)));F sp=powf(fmaxf(0,dot(q,H)),38)*.10f*(key[o]>0?1:0); c=add(mul(t[k].c,e),(V){sp,sp,sp});
        F line=0; // edges of parts and creases
        if(x>1&&y>1&&x<w2-2&&y<h2-2){int st[4][2]={{1,0},{-1,0},{0,1},{0,-1}};F best=0;for(int r=0;r<4;r++){size_t o2=(size_t)(y+st[r][1])*w2+x+st[r][0];int k2=id[o2];F gap=(k2<0||k2>=n)?W:z[o2]-z[o];
            if(gap>W*.006f)best=fmaxf(best,.55f);else if(k2<n&&k2>=0&&(t[k2].c.x!=t[k].c.x||t[k2].c.y!=t[k].c.y||t[k2].c.z!=t[k].c.z))best=fmaxf(best,.45f);else if(k2<n&&k2>=0&&dot(Q[o2],q)<.86f)best=fmaxf(best,.16f);}line=best;}
        c=mul(c,1-line);}
      s=add(s,(V){fminf(c.x,1),fminf(c.y,1),fminf(c.z,1)});}
    s=mul(s,1.0f/(S*S)); F v[3]={s.x,s.y,s.z};for(int q=0;q<3;q++){F f=v[q]<=.0031308f?12.92f*v[q]:1.055f*powf(v[q],1/2.4f)-.055f;px[3*((size_t)j*w+i)+q]=(unsigned char)(fmaxf(0,fminf(1,f))*255+.5f);}}
  fwrite(px,1,3*(size_t)w*h,stdout); return 0;}
