// quick feasibility: 2x2 m5, centre home, 8 arrangements, edge-connected walls, pocket at home
const M=5,C=12;
function rng(s){return()=>{s|=0;s=s+0x6D2B79F5|0;let t=Math.imul(s^s>>>15,1|s);t=t+Math.imul(t^t>>>7,61|t)^t;return((t^t>>>14)>>>0)/4294967296}}
const NB=[...Array(25).keys()].map(k=>{const u=k/5|0,v=k%5,o=[];if(u)o.push(k-5);if(u<4)o.push(k+5);if(v)o.push(k-1);if(v<4)o.push(k+1);return o});
const rim=k=>{const u=k/5|0,v=k%5;return u==0||v==0||u==4||v==4};
function anch(r){let seen=0,q=[];for(let k=0;k<25;k++)if(!r[k]&&rim(k)){seen|=1<<k;q.push(k)}while(q.length){const k=q.pop();for(const n of NB[k])if(!r[n]&&!(seen>>n&1)){seen|=1<<n;q.push(n)}}for(let k=0;k<25;k++)if(!r[k]&&!(seen>>k&1))return false;return true}
const deg=r=>NB[C].filter(n=>r[n]).length;
// bfs on 625 states
const D=new Int16Array(625),Q=new Int16Array(625),ok=new Uint8Array(625);
function solve(a,b,c,d){ // a=(1,A) b=(1,B) c=(2,A) d=(2,B)
 let k=0;for(let x=0;x<5;x++)for(let y=0;y<5;y++)for(let p=0;p<5;p++){const t=a[x*5+p]&c[y*5+p];for(let q=0;q<5;q++,k++)ok[k]=t&b[x*5+q]&d[y*5+q]}
 D.fill(-1);const W=[125,25,5,1];let h=0,t=0;const s0=2*156;D[s0]=0;Q[t++]=s0;
 while(h<t){const s=Q[h++],e=D[s]+1;for(let i=0;i<4;i++){const w=W[i],v=(s/w|0)%5;for(let z=s-w,u=v-1;u>=0&&ok[z];u--,z-=w)if(D[z]<0){D[z]=e;Q[t++]=z}for(let z=s+w,u=v+1;u<5&&ok[z];u++,z+=w)if(D[z]<0){D[z]=e;Q[t++]=z}}}
 return[D[Q[t-1]],t]}
const fy=r=>r.map((_,k)=>r[(k/5|0)*5+4-k%5]),fx=r=>r.map((_,k)=>r[(4-(k/5|0))*5+k%5]);
function poses([a,b]){return[[a,b],[fy(a),fy(b)],[fx(b),fx(a)],[fy(fx(b)),fy(fx(a))]]}
function kit(K){const P=poses(K[0]),R=poses(K[1]),out=[];for(const top of[0,1])for(let j=0;j<4;j++)out.push(top?solve(...R[j],...P[0]):solve(...P[0],...R[j]));return out}
module.exports={rng,anch,deg,solve,poses,kit,fx,fy,NB};
if(require.main===module){const[seed,ms,mode,dg]=process.argv.slice(2).map(Number);const R=rng(seed);
 let K=[[],[]].map(()=>[0,1].map(()=>{const r=new Uint8Array(25).fill(1);return r}));
 // pocket: open sides
 const open=[[R()<.5?7:17],[0]];
 const setp=(r,o)=>{for(const n of NB[C])r[n]=n==o?1:0};
 const xs=R()<.5?7:17;setp(K[0][0],xs);setp(K[0][1],xs);setp(K[1][0],R()<.5?11:13);setp(K[1][1],R()<.5?11:13);
 const free=k=>k!=C&&!(dg==1&&NB[C].includes(k));
 // connect pocket walls: walls at neighbours must anchor -> add walls outwards
 for(const b of K)for(const r of b){for(const n of NB[C])if(!r[n]){r[n+(n-C)]=0}}
 const want=[10,18,28,42];
 const sc=()=>{const s=kit(K).map(x=>x[0]).sort((a,b)=>a-b);if(mode==0)return s[7];
   // best assignment of increasing targets
   let t=0;for(const w of want){t-=Math.min(...s.map(x=>Math.abs(x-w)))}return t+.02*s[7]};
 let cur=-1e9,best=-1e9,keep;const t0=Date.now();let it=0;while(Date.now()-t0<ms){it++;const f=(Date.now()-t0)/ms,T=(mode?2:3)*(1-f)**2+.05,und=[];const n=1+(R()*3|0);for(let a=0;a<n;a++){const r=K[R()*2|0][R()*2|0];const k=R()*25|0;if(!free(k))continue;r[k]^=1;und.push([r,k])}
  let s=-1e9;if(K.every(b=>b.every(anch)))s=sc();if(s>=cur||R()<Math.exp((s-cur)/T)){cur=s;if(s>best){best=s;keep=K.map(b=>b.map(r=>r.slice()))}}else for(const[r,k]of und)r[k]^=1}
 const o=kit(keep);console.log('seed',seed,'mode',mode,'deg',dg,'best',best.toFixed(2),'it',it,o.map(x=>x.join('/')).join(' '));
 if(process.argv[6])for(const b of keep){for(let v=4;v>=0;v--)console.log(b.map(r=>[0,1,2,3,4].map(u=>u==2&&v==2?'o':r[u*5+v]?'.':'#').join('')).join('  '));console.log()}}
