import re
s=open('w3.cpp').read()
a=s.index(' // masks for shifts'); b=s.index(' for(size_t p=0;p<XY.size()')
s=s[:a]+''' auto comp=[&](U S){U f=S&-S,c=f;while(f){U g=0;U t=f;while(t){int i=__builtin_ctz(t);t&=t-1;g|=nb[i];}f=g&S&~c;c|=f;}return c;};
 auto shad=[&](U S){unsigned long long h=0;while(S){int i=__builtin_ctz(S);S&=S-1;int x=i/(b*c),y=i/c%b,z=i%c;h|=1ull<<(x*b+y);h|=1ull<<(a*b+x*c+z);h|=1ull<<(a*b+a*c+y*c+z);}return h;};
 auto pr=[&](U S){for(int i=0;i<N;i++)if(S>>i&1)printf("%d%d%d ",i/(b*c),i/c%b,i%c);puts("");};
 long cnt1=0,cnt2=0; int bd=0,bo=0,be=0;
'''+s[b:]
b=s.index('bool a2;int iso'); e=s.index('}}',b)
s=s[:b]+'''U C=comp(S); if(C==S)continue; U R=S; unsigned long long hs=shad(S); int full=0; U list[32]; int m=0; while(R){U D=comp(R);R&=~D; list[m++]=D;}
   U sh[32]; for(int i=0;i<m;i++)if(shad(list[i])==hs){full++; cnt1++; int oth=__builtin_popcount(S)-__builtin_popcount(list[i]); if(oth>bo){bo=oth;printf("hidden %d of %d, pieces %d\\n",oth,__builtin_popcount(S),m);pr(list[i]);pr(S&~list[i]);}}
   if(full>=2){cnt2++; if(__builtin_popcount(S)>be){be=__builtin_popcount(S);printf("TWIN full=%d size %d m=%d\\n",full,be,m);for(int i=0;i<m;i++)pr(list[i]);}}
  '''+s[e+1:]
e=s.index(' printf("%d %d %d: pieces'); s=s[:e]+' printf("%d %d %d: %ld %ld\\n",a,b,c,cnt1,cnt2);}\n'
open('hid.cpp','w').write(s)
