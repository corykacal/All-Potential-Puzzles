// Exact hand minimum with wheels between stations. Every limit is a whole number of sixths of a station.
// A = contact half-width, D = early drop between wheels, E = early drop at the exit, all in sixths.
const fs=require('fs');const Q=6,T=36,P=[1,T,T*T,T**3],WN=T**4,NB=27,F=WN*NB;
const seen=new Uint8Array(4*F);let q=new Int32Array(1<<20);
function run(L,A,D,E){let n=0;const put=(v,d)=>{if(!seen[v]){seen[v]=d;if(n===q.length){const z=new Int32Array(2*n);z.set(q);q=z}q[n++]=v}};
 const ok=[];for(let i=0;i<4;i++)for(let b=0;b<NB;b++){const a=new Uint8Array(T).fill(1),h=[b%3,Math.floor(b/3)%3,Math.floor(b/9)];for(let j=0;j<3;j++)if(L.teeth[i][j]>>h[j]&1)for(let s=0;s<6;s++)if(L.solid[i]>>((L.sites[j]-s+6)%6)&1)for(let x=0;x<T;x++){const d=Math.abs(((x-s*Q)%T+T+T/2)%T-T/2);if(d<A)a[x]=0}ok[i*NB+b]=a}
 const c=[0,0,0,0];const meet=f=>{const x=f<3?c[f]+Q*L.pocket[f]-c[f+1]-Q*L.pocket[f+1]:c[3]+Q*(L.pocket[3]-L.exit),d=Math.abs(((x%T)+T+T/2)%T-T/2);return d<=(f<3?D:E)};
 const rest=f=>{while(f<4&&meet(f))f++;return f};put(0,1);let ans=Infinity;
 out:for(let h=0;h<n;h++){const u=q[h],f0=Math.floor(u/F),r=u-f0*F,b=Math.floor(r/WN),w=r%WN,d=seen[u]+1;for(let i=0;i<4;i++)c[i]=Math.floor(w/P[i])%T;
  for(let i=0;i<4;i++){const at=c[i],a=ok[i*NB+b];for(const e of[1,T-1]){let f=f0;for(let k=1;k<2*T;k++){c[i]=(c[i]+e)%T;if(!a[c[i]])break;f=rest(f);if(f===4){ans=d-1;break out}put(f*F+r+(c[i]-at)*P[i],d)}c[i]=at}}
  for(let j=0;j<3;j++){const p=[1,3,9][j],y=Math.floor(b/p)%3;for(const e of[1,-1])for(let k=1;y+e*k>=0&&y+e*k<3;k++){const B=b+e*k*p;if(!(ok[B][c[0]]&&ok[NB+B][c[1]]&&ok[2*NB+B][c[2]]&&ok[3*NB+B][c[3]]))break;put(u+(B-b)*WN,d)}}}
 for(let h=0;h<n;h++)seen[q[h]]=0;return[ans,n]}
const B=[];for(const f of process.argv.slice(3))for(const x of fs.readFileSync(f,'utf8').trim().split('\n'))B.push(JSON.parse(x));
const sets=JSON.parse(process.argv[2]);const less=sets.map(()=>0),t0=Date.now();let done=0,ex=[];
for(const L of B){if(Date.now()-t0>380000)break;done++;sets.forEach((s,k)=>{const[a]=run(L,...s);if(a!==L.hands){less[k]++;ex.push(`L${L.level}s${L.seed} ${s}: ${L.hands}->${a}`)}})}
console.log('boards',done,'sets',JSON.stringify(sets),'fewer hand moves on',less,ex.slice(0,12).join('; '));
