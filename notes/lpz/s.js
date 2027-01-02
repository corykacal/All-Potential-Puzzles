// Unfinished draft, copied here automatically and not checked. The finished version, if there is one, is on the branch main.
// Shift-invariant rule lists on a row of plates: every rule reads at most 3 plates, one rod per rule and stage.
// node s.js K W M N0 keep   K plates per stage, offsets 0..W, M rods per stage, N0 plates in the first sieve
const [K,W,M,N0,keep,N1,N2]=process.argv.slice(2).map(Number);
const pats=[];
for(let m=1;m<(1<<(W+1));m++){const o=[];for(let i=0;i<=W;i++)if(m>>i&1)o.push(i);
  if(o.length<2||o.length>3||o[0]>=K)continue;
  for(let s=0;s<(1<<o.length);s++)pats.push(o.map((x,i)=>[x,s>>i&1]));}
// a pattern is a forbidden combination
function bad(p,n){const S=1<<n,w=new Int32Array(Math.max(1,S>>5));const top=p[p.length-1][0];
  for(let sh=0;sh+top<n;sh+=K){let mask=0,val=0;for(const[o,v]of p){mask|=1<<(o+sh);if(v)val|=1<<(o+sh);}
    for(let s=0;s<S;s++)if((s&mask)===val)w[s>>5]|=1<<(s&31);}
  return w;}
const MM=[0x55555555,0x33333333,0x0f0f0f0f,0x00ff00ff,0x0000ffff];
function spread(f,ok,n,g){const L=f.length;g.fill(0);
  for(let w=0;w<L;w++){const x=f[w];if(!x)continue;
    let y=0;for(let b=0;b<5;b++){const s=1<<b;y|=((x&MM[b])<<s)|((x>>>s)&MM[b]);}
    g[w]|=y;for(let b=5;b<n;b++)g[w^(1<<(b-5))]|=x;}
  for(let w=0;w<L;w++)g[w]&=ok[w];}
function bfs(start,ok,n,B){const L=ok.length;let f=B[0],g=B[1],seen=B[2];f.fill(0);seen.fill(0);f[start>>5]|=1<<(start&31);seen[start>>5]|=1<<(start&31);
  let d=0,last=start,size=1;
  for(;;){spread(f,ok,n,g);let any=0,lw=-1;for(let w=0;w<L;w++){g[w]&=~seen[w];if(g[w]){any=1;lw=w;seen[w]|=g[w];}}
    if(!any)break;d++;last=(lw<<5)|(31-Math.clz32(g[lw]));const t=f;f=g;g=t;}
  return [d,last,seen];}
function longest(ok,n,B){const L=ok.length,left=B[3];left.set(ok);let best=0,from=0;
  for(let w=0;w<L;w++)while(left[w]){const s=(w<<5)|(31-Math.clz32(left[w]));
    let r=bfs(s,ok,n,B);const seen=r[2];for(let v=0;v<L;v++)left[v]&=~seen[v];
    if(r[0]===0)continue;let d=r[0],e=r[1];for(let t=0;t<2;t++){const q=bfs(e,ok,n,B);if(q[0]>d){d=q[0];e=q[1];}else {if(q[0]===d)e=q[1];break;}}
    if(d>best){best=d;from=e;}}
  return [best,from];}
function bufs(n){const L=Math.max(1,(1<<n)>>5);return [0,1,2,3].map(()=>new Int32Array(L));}
const V0=pats.map(p=>bad(p,N0)),B0=bufs(N0),L0=V0[0].length;
const top=[];let cnt=0;const t0=Date.now();
function rec(i,ch,ok){if(ch.length===M){cnt++;const [d]=longest(ok,N0,B0);if(top.length<keep||d>top[top.length-1][0]){top.push([d,ch.slice()]);top.sort((a,b)=>b[0]-a[0]);if(top.length>keep)top.length=keep;}return;}
  for(let j=i;j<pats.length;j++){const o=new Int32Array(L0);let c=0;for(let w=0;w<L0;w++){o[w]=ok[w]&~V0[j][w];c|=ok[w]&V0[j][w];}if(!c)continue;ch.push(j);rec(j+1,ch,o);ch.pop();}}
const all=new Int32Array(L0).fill(-1);rec(0,[],all);
console.log('patterns',pats.length,'sets',cnt,'sec',(Date.now()-t0)/1000,'best first',top[0][0],'cut',top[top.length-1][0]);
function val(ch,n){const B=bufs(n);const ok=new Int32Array(B[0].length).fill(-1);for(const j of ch){const v=bad(pats[j],n);for(let w=0;w<ok.length;w++)ok[w]&=~v[w];}return longest(ok,n,B)[0];}
const out=top.map(([d,ch])=>{const a=val(ch,N1);return [a,d,ch];}).sort((x,y)=>y[0]-x[0]).slice(0,12).map(([a,d,ch])=>{const b=val(ch,N2);const g=Math.pow(b/a,K/(N2-N1));return [Math.log2(g)/(K+M),g,d,a,b,ch];}).sort((x,y)=>y[0]-x[0]);
for(const [r,g,d,a,b,ch] of out.slice(0,7))console.log(r.toFixed(4),'growth',g.toFixed(3),d,a,b,ch.map(j=>pats[j].map(([o,v])=>(v?'+':'-')+o).join('')).join(' '));
