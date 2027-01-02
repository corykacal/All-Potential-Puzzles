// K2,2 crossbar: four mazes, four pins. x1,x2 plates with pins; y1,y2 stencils with mazes.
const rnd=(s=>()=>{s=Math.imul(s^s>>>15,1|s);s^=s+Math.imul(s^s>>>7,61|s);return((s^s>>>14)>>>0)/4294967296})(+process.argv[2]||1);
const n=+process.argv[3]||5, trials=+process.argv[4]||2000, loops=+process.argv[5]||0;
function tree(extra){ // random DFS/prim mixed spanning tree, edges h[x][y] (x→x+1), v[x][y] (y→y+1)
  const h=new Uint8Array(n*n),v=new Uint8Array(n*n),seen=new Uint8Array(n*n);
  const st=[[rnd()*n|0,rnd()*n|0]];seen[st[0][0]*n+st[0][1]]=1;
  const mix=rnd();
  while(st.length){
    const k=rnd()<mix?st.length-1:rnd()*st.length|0;
    const [x,y]=st[k];
    const o=[];
    if(x+1<n&&!seen[(x+1)*n+y])o.push([1,0]);if(x>0&&!seen[(x-1)*n+y])o.push([-1,0]);
    if(y+1<n&&!seen[x*n+y+1])o.push([0,1]);if(y>0&&!seen[x*n+y-1])o.push([0,-1]);
    if(!o.length){st.splice(k,1);continue;}
    const [dx,dy]=o[rnd()*o.length|0];
    if(dx)h[Math.min(x,x+dx)*n+y]=1;else v[x*n+Math.min(y,y+dy)]=1;
    seen[(x+dx)*n+y+dy]=1;st.push([x+dx,y+dy]);
  }
  return {h,v};
}
const N=n**4;
const dist=new Int16Array(N),q=new Int32Array(N);
function bfs(M,home){
  dist.fill(-1);let a=0,b=0;q[b++]=home;dist[home]=0;let sum=0;
  const n2=n*n,n3=n2*n;
  while(a<b){const s=q[a++],d=dist[s]+1;
    const x1=s/n3|0,x2=(s/n2|0)%n,y1=(s/n|0)%n,y2=s%n;
    const t=[];
    const [A,B,C,D]=M; // A: (x1,y1) B:(x1,y2) C:(x2,y1) D:(x2,y2)
    if(x1+1<n&&A.h[x1*n+y1]&&B.h[x1*n+y2])t.push(s+n3);
    if(x1>0&&A.h[(x1-1)*n+y1]&&B.h[(x1-1)*n+y2])t.push(s-n3);
    if(x2+1<n&&C.h[x2*n+y1]&&D.h[x2*n+y2])t.push(s+n2);
    if(x2>0&&C.h[(x2-1)*n+y1]&&D.h[(x2-1)*n+y2])t.push(s-n2);
    if(y1+1<n&&A.v[x1*n+y1]&&C.v[x2*n+y1])t.push(s+n);
    if(y1>0&&A.v[x1*n+y1-1]&&C.v[x2*n+y1-1])t.push(s-n);
    if(y2+1<n&&B.v[x1*n+y2]&&D.v[x2*n+y2])t.push(s+1);
    if(y2>0&&B.v[x1*n+y2-1]&&D.v[x2*n+y2-1])t.push(s-1);
    for(const u of t)if(dist[u]<0){dist[u]=d;q[b++]=u;sum+=d;}
  }
  return {size:b,max:dist[q[b-1]],avg:sum/b};
}
const c=n>>1, home=((c*n+c)*n+c)*n+c;
const res=[];
for(let i=0;i<trials;i++){const M=[tree(),tree(),tree(),tree()];const r=bfs(M,home);res.push([r.max,r.size,+r.avg.toFixed(1)]);}
res.sort((a,b)=>b[0]-a[0]);
console.log('n',n,'top',JSON.stringify(res.slice(0,8)),'median',JSON.stringify(res[trials>>1]),'p90',JSON.stringify(res[trials/10|0]));
