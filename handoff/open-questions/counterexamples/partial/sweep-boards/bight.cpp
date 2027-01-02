// own BFS with path counts; letters: lane*2+sign, word as string
#include <bits/stdc++.h>
using namespace std; typedef unsigned __int128 u;
int main(int c,char**v){ string s=v[1]; 
 // state: flag char + word ; lower = +, upper = -
 unordered_map<string,int> dist; unordered_map<string,unsigned long long> cur,nx; cur["0"+s]=1; dist["0"+s]=0;
 auto lane=[](char x){return tolower(x)-'a';}; auto up=[](char x){return (bool)isupper(x);};
 auto mk=[](int l,bool U){return (char)((U?'A':'a')+l);};
 size_t tot=1;
 for(int t=0;t<60&&!cur.empty();t++){ nx.clear();
  if(cur.count("1")||cur.count("0")){printf("%s dist %d scripts %llu states %zu\n",v[1],t,cur.count("1")?cur["1"]:0ULL,tot);return 0;}
  for(auto&kv:cur){ const string&w=kv.first; auto C=kv.second; int n=w.size();
   auto go=[&](string x){auto it=dist.find(x); if(it==dist.end()){dist[x]=t+1;tot++;nx[x]+=C;} else if(it->second==t+1) nx[x]+=C;};
   for(int i=1;i+1<n;i++){ char a=w[i],b=w[i+1];
     if(a!=b&&lane(a)==lane(b)) go(w.substr(0,i)+w.substr(i+2));
     if(abs(lane(a)-lane(b))==2){string x=w;swap(x[i],x[i+1]);go(x);}
     if(i+2<n){char d=w[i+2]; if(lane(a)==lane(d)&&abs(lane(a)-lane(b))==1&&!(up(a)==up(d)&&up(a)!=up(b))){
        string x=w;x[i]=mk(lane(b),up(d));x[i+1]=mk(lane(a),up(b));x[i+2]=mk(lane(b),up(a));go(x);}}
   }
   if(w[0]=='0') for(int i=1;i<=n;i++) for(int l=0;l<3;l++) for(int U=0;U<2;U++){string x=w;x[0]='1';x.insert(x.begin()+i,{mk(l,U),mk(l,!U)});go(x);}
  } cur.swap(nx);} printf("%s no end, states %zu\n",v[1],tot);}
