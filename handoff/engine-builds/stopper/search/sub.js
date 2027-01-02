const fs=require("fs"),{load}=require("/home/user/work/lab/engine/load.js"); load("/home/user/work/lab/engine/stopper",{seed:42,level:1}); const S=StopperRule,{step}=require("/tmp/stopper/friction.js"),t0=Date.now();
const canon=c=>S.turns.map(m=>{const q=c.map(p=>S.mul(m,p)),lo=[0,1,2].map(i=>Math.min(...q.map(p=>p[i])));return q.map(p=>p.map((x,i)=>x-lo[i]).join("")).sort().join(" ");}).sort()[0];
const hole=S.read(S.kit[0][0]).hole,open=new Set(hole.map(h=>h[0]+3*h[1])),lib=[]; for (const r of S.kit) for (const b of S.read(r[0]).blocks) { const k=canon(b); if (!lib.includes(k)) lib.push(k); }
const plug=hole.reduce((m,h)=>m|1<<(h[0]+3*h[1]),0);
const spots=lib.map(k=>{const b=k.split(" ").map(s=>[...s].map(Number)),seen=new Set(),L=[];for(const m of S.turns){const q=b.map(c=>S.mul(m,c)),lo=[0,1,2].map(i=>Math.min(...q.map(c=>c[i]))),r=q.map(c=>c.map((x,i)=>x-lo[i])),id=r.map(String).sort().join("|");if(seen.has(id))continue;seen.add(id);
 for(let z=0;z<4;z++)for(let y=0;y<3;y++)for(let x=0;x<3;x++){const p=r.map(c=>[c[0]+x,c[1]+y,c[2]+z]);if(!p.every(c=>c[0]<3&&c[1]<3&&c[2]<4&&(c[2]<3||open.has(c[0]+3*c[1]))))continue;let a=0,h=0;for(const c of p)if(c[2]<3)a|=1<<(c[0]+3*c[1]+9*c[2]);else h|=1<<(c[0]+3*c[1]);L.push([a,h]);}}return L;});
const n=lib.length,size=lib.map(k=>k.split(" ").length),out=[];
function packs(ids,cap){const o=[];const go=(i,a,h,ch)=>{if(o.length>cap)return;if(i===ids.length){if(h===plug)o.push(ch);return;}for(const s of spots[ids[i]])if(!(s[0]&a)&&!(s[1]&h))go(i+1,a|s[0],h|s[1],[...ch,s]);};go(0,0,0,[]);return o;}
const text=p=>{const g=Array(36).fill(".");p.forEach((s,i)=>{for(let c=0;c<27;c++)if(s[0]>>c&1)g[c]="ABCDE"[i];for(let c=0;c<9;c++)if(s[1]>>c&1)g[27+c]="ABCDE"[i];});return g.join("");};
const rest=(R,s)=>s.every((o,i)=>!o||!R.fits(i,[o[0],o[1],o[2]-1],R.grid(s,i)));
function look(ids){const sum=ids.reduce((a,i)=>a+size[i],0);if(sum>33||sum<(ids.length===3?21:26))return;const P=packs(ids,40);if(P.length>40||!P.length)return;let yes=[];for(const p of P){const g=text(p),R=S.rule(S.read(g)),q=S.solve(R).path;if(q)yes.push([g,q,R]);if(yes.length>(ids.length===3?12:4))return;}
 if(!yes.length)return;yes.sort((a,b)=>a[1].length-b[1].length);const[g,q,R]=yes[0];let tip=9,hang=0;for(const p of q){if(p.before[p.i]!==null)tip=Math.min(tip,step(R,p.before,p.i,p.k^1,p.n).tip);if(!rest(R,p.after))hang++;}
 out.push({ids,g,slides:q.length,fits:P.length,ways:yes.length,tip:+tip.toFixed(2),hang,steady:yes.every(y=>rest(y[2],y[1][0].before)&&rest(y[2],Array(ids.length).fill([0,0,0])))});}
for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){look([a,b,c]);for(let d=c+1;d<n;d++)look([a,b,c,d]);}
fs.writeFileSync("/tmp/stopper/p8/out.json",JSON.stringify({lib,out}));const h={};for(const o of out){const k=o.ids.length+"b w"+(o.ways>1?"+":1)+" s"+o.slides+(o.hang||o.tip<.6?" bad":"");h[k]=(h[k]||0)+1;}console.log(n,size.join(),out.length,h,(Date.now()-t0)/1000);
