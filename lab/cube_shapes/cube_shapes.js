// Seven pieces of small cubes that build many shapes.
// Every shape has 27 cubes, as many as the seven pieces together.
const key=c=>c.map(p=>p.join()).sort().join(" ");
const rots=[];for(const p of [[0,1,2],[1,2,0],[2,0,1],[0,2,1],[2,1,0],[1,0,2]])for(let s=0;s<8;s++){const g=[0,1,2].map(i=>s>>i&1?-1:1);const par=[[0,1,2],[1,2,0],[2,0,1]].some(q=>q.join()==p.join())?1:-1;if(par*g[0]*g[1]*g[2]===1)rots.push([p,g]);}
const norm=c=>{const m=[0,1,2].map(i=>Math.min(...c.map(p=>p[i])));return c.map(p=>p.map((v,i)=>v-m[i])).sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);};
const orient=c=>{const o=new Map();for(const[p,g]of rots){const r=norm(c.map(q=>p.map((k,i)=>q[k]*g[i])));o.set(key(r),r);}return[...o.values()];};
function solve(target,ors,limit=1e9,nodes=4e5){const ix=new Map(target.map((p,i)=>[p.join(),i])),n=target.length;const at=Array.from({length:n},()=>ors.map(()=>[]));
 ors.forEach((os,i)=>{for(const o of os)for(const t of target){const a=o.map(p=>ix.get([p[0]-o[0][0]+t[0],p[1]-o[0][1]+t[1],p[2]-o[0][2]+t[2]].join()));if(a.includes(undefined))continue;let m=0;for(const c of a)m|=1<<c;for(const c of a)at[c][i].push(m);}});
 let count=0,first=null,left=nodes;const pick=[];
 (function rec(used,S){if(count>=limit||--left<0)return;if(!S){count++;first??=pick.slice();return;}let b=null,bn=1e9;for(let c=0;c<n;c++)if(!(used>>c&1)){let k=0;for(let i=0;i<ors.length;i++)if(S>>i&1)for(const m of at[c][i])if(!(m&used))k++;if(k<bn){bn=k;b=c;if(!k)return;}}
  for(let i=0;i<ors.length;i++)if(S>>i&1)for(const m of at[b][i])if(!(m&used)){pick[i]=m;rec(used|m,S&~(1<<i));}})(0,(1<<ors.length)-1);return{count,first,out:left<0};}

// Shapes seen from above, rows back to front. A digit is a height.
const h={Cube:"333/333/333",Chair:"555/222/222",Throne:"454/313/313",Stairs:"432/432/432",Podium:"243/243/243",Sofa:"33333/32223",Bathtub:"22222/21112/22222",Bed:"444/111/111/111/222",
Castle:"434/212/434",Skyscraper:"232/373/232",Mountain:"543/432/321",Monument:"11111/15551/11111","Twin towers":"525/525/111",Pyramid:"00300/03330/33333"};
// Shapes seen from the front, rows top to bottom. A digit is a depth, centred.
const f={Gateway:"333/303/303/303",Table:"33333/30003/30003",Bridge:"33333/33033",Mushroom:"03330/33333/00300","Letter T":"33333/00300/00300/00300/00300",Tree:"00100/03330/33333/00200",Goblet:"333/333/030/222",
Anvil:"33333/00300/03330",Robot:"030/333/333/303",Person:"00300/22222/02220/02020/02020",Dog:"20022/33333/30030",Giraffe:"00022/00020/00030/33330/30030",Camel:"03030/33333/30003",Duck:"00033/30033/33330",
Whale:"30000/33333/03330",Car:"02220/33333/03030",Truck:"03333/33333",Sailboat:"00100/00110/00111/33333/02220",Rocket:"010/222/222/333/212",Mallet:"333/333/030/030/030","Letter L":"3000/3000/3000/3000/3333".replace("3333","33333").replace(/3000\//g,"30000/"),
"Letter H":"303/303/333/303","Letter U":"303/303/303/333","Letter C":"3333/3000/3333","Letter Y":"303/303/333/030/030","Letter I":"333/030/030/030/333","Number 4":"303/303/333/003/003",Plus:"00300/00300/33333/00300/00300"};
const H=s=>s.split("/").flatMap((r,y,a)=>[...r].flatMap((k,x)=>Array.from({length:+k},(_,z)=>[x,a.length-1-y,z])));
const F=s=>s.split("/").flatMap((r,i,a)=>[...r].flatMap((k,x)=>+k?Array.from({length:+k},(_,y)=>[x,y+(k==1?1:0),a.length-1-i]):[]));
const shapes=[...Object.entries(h).map(([k,s])=>[k,H(s)]),...Object.entries(f).map(([k,s])=>[k,F(s)])];
// A rod of three, a corner of three, L, T and square of four, a screw of four
// and a U of five.
const pieces=Object.fromEntries(Object.entries({
  I3:"0,0,0 0,0,1 0,0,2", V3:"0,0,0 0,0,1 0,1,0", L4:"0,0,0 0,0,1 0,0,2 0,1,0",
  T4:"0,0,0 0,0,1 0,0,2 0,1,1", O4:"0,0,0 0,0,1 0,1,0 0,1,1", S4:"0,0,0 0,0,1 0,1,0 1,0,1",
  U5:"0,0,0 0,0,1 0,0,2 0,1,0 0,1,2"}).map(([k,s])=>[k,s.split(" ").map(p=>p.split(",").map(Number))]));
module.exports={orient,solve,shapes,pieces};
