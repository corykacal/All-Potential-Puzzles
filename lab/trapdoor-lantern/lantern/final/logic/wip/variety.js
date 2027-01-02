// similarity of generated hardware across seeds, modulo the lantern's own symmetries
const S7=require(process.env.S||"./s7.js"),E=require("./g4.js");
const [lv,n,budget,stale,h1,h2,leaves]=process.argv.slice(2).map(Number),beam=process.argv[9].split("").map(Number);
const perms=[[0,1,2],[1,2,0],[2,0,1],[0,2,1],[2,1,0],[1,0,2]];
function images(h){const out=[];for(const p of perms){const odd=[[0,2,1],[2,1,0],[1,0,2]].some(q=>q.join()===p.join());// bar j goes to place p[j]; angle map: even: +2*p[0]; odd: reflect
   const solid=h.solid.map(g=>{let s=0;for(let q=0;q<6;q++)if(g>>q&1)s|=1<<((odd?(2*p[0]-q+12):(q+2*p[0]))%6);return s;});const teeth=h.teeth.map(t=>{const u=[0,0,0];for(let j=0;j<3;j++)u[p[j]]=t[j];return u;});out.push({solid,teeth});}return out;}
const pop=x=>{let c=0;while(x){x&=x-1;c++;}return c;};
const diff=(a,b)=>{let d=0;for(let i=0;i<4;i++){d+=pop(a.solid[i]^b.solid[i]);for(let j=0;j<3;j++)d+=pop(a.teeth[i][j]^b.teeth[i][j]);}return d;};
const got=[];for(let s=1;s<=n;s++){const z=S7.search(s,lv,{budget,stale,heat1:h1,heat2:h2,leaves,beam,flip:+process.argv[10],tie:+process.argv[11]});if(z.h&&z.c===0)got.push({s,h:z.h,f:z.R.mn.join(),sh:z.x.share.slice(0,4).join("")+"|"+z.x.share.slice(4).sort().join(""),H:z.H,im:images(z.h),shape:z.x.mv});}
console.log("solved",got.length,"of",n);const ds=[];const near=got.map(()=>99);
for(let a=0;a<got.length;a++)for(let b=0;b<got.length;b++)if(a!==b){const d=Math.min(...got[b].im.map(x=>diff(got[a].h,x)));if(d<near[a])near[a]=d;if(a<b)ds.push(d);}
ds.sort((a,b)=>a-b);console.log("pair distance min/10%/median",ds[0],ds[Math.floor(ds.length/10)],ds[ds.length>>1],"| nearest neighbour per puzzle",near.sort((a,b)=>a-b).join(" "));
const c={};got.forEach(g=>{const k=g.f;(c[k]=c[k]||[]).push(g.s+":"+g.sh);});Object.entries(c).sort((a,b)=>b[1].length-a[1].length).slice(0,8).forEach(([k,v])=>console.log("floors",k,"x"+v.length,v.slice(0,8).join(" ")));
