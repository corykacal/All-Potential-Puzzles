#include "gear.h"
int main(){ Tray y; u32 P[6]; int lv,seed,h; static Solver S; long n=0,bad=0; map<pair<int,int>,int> H; while(cin>>lv>>seed>>h){ readTray(cin,y,P); int g=S.solve(y,P); n++; bad+=g!=h; H[{lv,g}]++; } printf("compared %ld disagree %ld\n",n,bad); for(auto&p:H) printf("level %d changes %d: %d\n",p.first.first,p.first.second,p.second); }
