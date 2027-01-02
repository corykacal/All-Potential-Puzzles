const fs=require("fs"),{load}=require("/home/user/work/lab/engine/load.js"); load("/home/user/work/lab/engine/stopper",{seed:42,level:1}); const S=StopperRule,{step}=require("/tmp/stopper/friction.js"),t0=Date.now();
const canon=c=>S.turns.map(m=>{const q=c.map(p=>S.mul(m,p)),lo=[0,1,2].map(i=>Math.min(...q.map(p=>p[i])));return q.map(p=>p.map((x,i)=>x-lo[i]).join("")).sort().join(" ");}).sort()[0];
const hole=S.read(S.kit[0][0]).hole,open=new Set(hole.map(h=>h[0]+3*h[1])),lib=[]; for (const r of S.kit) for (const b of S.read(r[0]).blocks) { const k=canon(b); if (!lib.includes(k)) lib.push(k); }
const freq={}; for (const f of fs.readdirSync("/tmp/stopper/kit").filter(f=>/^sets_b_|^try/.test(f))) for (const l of fs.readFileSync("/tmp/stopper/kit/"+f,"utf8").split("\n")) { const p=l.split(" "); if (p[0]!=="SET"||!p[1].startsWith("315/")) continue; for (const b of S.read(p[2]).blocks) { const k=canon(b); freq[k]=(freq[k]||0)+1; } }
for (const k of Object.keys(freq)) if (!lib.includes(k)) lib.push(k);
const plug=hole.reduce((m,h)=>m|1<<(h[0]+3*h[1]),0);
const spots=lib.map(k=>{const b=k.split(" ").map(s=>[...s].map(Number)),seen=new Set(),L=[];for(const m of S.turns){const q=b.map(c=>S.mul(m,c)),lo=[0,1,2].map(i=>Math.min(...q.map(c=>c[i]))),r=q.map(c=>c.map((x,i)=>x-lo[i])),id=r.map(String).sort().join("|");if(seen.has(id))continue;seen.add(id);
 for(let z=0;z<4;z++)for(let y=0;y<3;y++)for(let x=0;x<3;x++){const p=r.map(c=>[c[0]+x,c[1]+y,c[2]+z]);if(!p.every(c=>c[0]<3&&c[1]<3&&c[2]<4&&(c[2]<3||open.has(c[0]+3*c[1]))))continue;let a=0,h=0;for(const c of p)if(c[2]<3)a|=1<<(c[0]+3*c[1]+9*c[2]);else h|=1<<(c[0]+3*c[1]);L.push([a,h]);}}return L;});
const n=lib.length,size=lib.map(k=>k.split(" ").length),out=[];
function packs(ids,cap){const o=[];const go=(i,a,h,ch)=>{if(o.length>cap)return;if(i===ids.length){if(h===plug)o.push(ch);return;}for(const s of spots[ids[i]])if(!(s[0]&a)&&!(s[1]&h))go(i+1,a|s[0],h|s[1],[...ch,s]);};go(0,0,0,[]);return o;}
const text=p=>{const g=Array(36).fill(".");p.forEach((s,i)=>{for(let c=0;c<27;c++)if(s[0]>>c&1)g[c]="ABCDE"[i];for(let c=0;c<9;c++)if(s[1]>>c&1)g[27+c]="ABCDE"[i];});return g.join("");};
const rest=(R,s)=>s.every((o,i)=>!o||!R.fits(i,[o[0],o[1],o[2]-1],R.grid(s,i)));

const cache=new Map();
function look(ids){const key=ids.join();if(cache.has(key))return cache.get(key);let r=null;const sum=ids.reduce((a,i)=>a+size[i],0);
 if(sum<=33&&sum>=(ids.length===3?21:26)){const P=packs(ids,60);if(P.length<=60&&P.length>1){const yes=[];for(const p of P){const g=text(p),R=S.rule(S.read(g)),q=S.solve(R).path;if(q)yes.push([g,q,R]);if(yes.length>1)break;}
 if(yes.length===1){const[g,q,R]=yes[0];let tip=9,hang=0;for(const p of q){if(p.before[p.i]!==null)tip=Math.min(tip,step(R,p.before,p.i,p.k^1,p.n).tip);if(!rest(R,p.after))hang++;}if(tip>=.6&&!hang&&rest(R,Array(ids.length).fill([0,0,0])))r={ids,g,slides:q.length,fits:P.length,tip:+tip.toFixed(2)};}}}
 cache.set(key,r);return r;}
function goods(pool){const o=[],p=[...pool].sort((a,b)=>a-b),n=p.length;for(let m=1;m<1<<n;m++){const ids=p.filter((_,i)=>m>>i&1);if(ids.length<3||ids.length>5)continue;const r=look(ids);if(r)o.push(r);}return o;}
const val=g=>{const c={};g.forEach(r=>c[Math.min(r.slides,10)]=(c[Math.min(r.slides,10)]||0)+1);let v=0;for(const k in c)v+=Math.min(c[k],4)*(k>=8?2.5:k>=7?1.6:1)+.25*c[k];return v;};
let seed=+process.argv[2]||1;const rnd=n=>{seed=(seed*1103515245+12345)%2147483648;return Math.floor(seed/2147483648*n);};
console.log("library",lib.length);let best=null,bv=-1;const T=(+process.argv[3]||200)*1000;
while(Date.now()-t0<T){let pool=[];while(pool.length<8){const i=rnd(3)?rnd(18):rnd(lib.length);if(!pool.includes(i))pool.push(i);}let v=val(goods(pool)),bad=0;
 while(bad<70&&Date.now()-t0<T){const q=pool.slice();for(let k=rnd(4)?1:2;k--;){let i;do i=rnd(lib.length);while(q.includes(i));q[rnd(8)]=i;}const w=val(goods(q));if(w>=v){if(w>v)bad=0;else bad++;pool=q;v=w;}else bad++;if(v>bv){bv=v;best=pool.slice();const g=goods(best),c={};g.forEach(r=>c[r.slides]=(c[r.slides]||0)+1);console.log(((Date.now()-t0)/1000).toFixed(0),bv.toFixed(1),g.length,JSON.stringify(c),best.map(i=>size[i]).join());fs.writeFileSync("/tmp/stopper/p8/best_"+process.argv[2]+".json",JSON.stringify({v:bv,pool:best.map(i=>lib[i]),good:g.map(r=>({...r,ids:r.ids.map(i=>lib[i])}))}));}}}
console.log("seen",cache.size);