#include "quad.hpp"
int main(int c,char**v){ int n=atoi(v[1]); Quad q; q.init(n); int s=0; for(int i=2;i<c;i++){ if(v[i][0]=='/'){s=1;continue;} int a,b; sscanf(v[i],"%d,%d",&a,&b); s?q.eh(a,b):q.eg(a,b);} printf("two-visit price %d\n",q.price()); }
