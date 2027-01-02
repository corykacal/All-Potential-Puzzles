// The leaning game. Every contact of a web has room for one tooth. A dial shows
// each neighbour a tooth or a bite, and turning the dial changes which. A dial
// turns freely while no neighbour leans a tooth on it, and not at all otherwise.
//
//   rim(web,i,settings,teeth)   the table of a dial that carries its teeth on
//                               one rim: table[p] = bits of contacts with a tooth
//   game(web,tables)            {start(),free(s,i),neighbours(s),legal(s),...}
//   explore(game,from,limit)    every position that can be reached, with the
//                               number of turns from the nearest state in `from`
//   loops(web,random,count)     closed walks that visit every dial once
//   ropes(web,walk,state)       the two rim places each rope must join so that
//                               the walk is closed in the given state
//   closed(web,ropes)           state => do the ropes make one loop or river
//
// One turn moves one dial to any other setting. contacts are numbered in the
// order of web.around, so they are equally spaced only on even webs.
"use strict";
const range=n=>Array.from({length:n},(_,i)=>i),mod=(a,n)=>((a%n)+n)%n;

// On a dial with `settings` equal steps, place (slot-p) of the rim faces contact
// k at setting p. slots defaults to an even web with one slot per contact.
function rim(degree,settings,teeth,slots=range(degree).map(k=>k*settings/degree)) {
  return range(settings).map(p=>slots.reduce((m,s,k)=>m|(teeth>>mod(s-p,settings)&1)<<k,0));
}
function game(web,tables) {
  const n=tables.length,size=tables.map(t=>t.length),back=web.around.map((list,i)=>list.map(j=>web.around[j].indexOf(i)));
  const edge=new Map(); web.around.forEach((a,i)=>a.forEach(j=>{ if (i<j) edge.set(i+","+j,edge.size); }));
  if (edge.size>31) throw Error("The quick solver handles 31 contacts, this web has "+edge.size);
  const bit=(i,k)=>{ const j=web.around[i][k]; return 1<<edge.get(i<j?i+","+j:j+","+i); };
  const mask=tables.map((t,i)=>Int32Array.from(t,m=>web.around[i].reduce((s,_,k)=>m>>k&1?s|bit(i,k):s,0))),all=web.around.map((a,i)=>a.reduce((s,_,k)=>s|bit(i,k),0));
  const weight=size.map((_,i)=>size.slice(0,i).reduce((a,b)=>a*b,1)),total=size.reduce((a,b)=>a*b,1);
  if (total>2**52) throw Error("Too many settings to number");
  const code=s=>s.reduce((a,p,i)=>a+p*weight[i],0),state=c=>size.map((m,i)=>Math.floor(c/weight[i])%m);
  const legal=s=>{ let o=0; for (let i=0;i<n;i++) { const m=mask[i][s[i]]; if (o&m) return false; o|=m; } return true; };
  const used=s=>{ let o=0; for (let i=0;i<n;i++) o|=mask[i][s[i]]; return o; };
  const free=(s,i)=>(used(s)&all[i])===mask[i][s[i]];
  const neighbours=s=>range(n).filter(i=>free(s,i)).flatMap(i=>range(size[i]).filter(p=>p!==s[i]).map(p=>({dial:i,to:p,state:s.map((q,j)=>j===i?p:q)})));
  return {web,tables,n,size,weight,total,mask,all,back,code,state,legal,free,neighbours};
}
// A flat hash table of position numbers.
function table(bits=16) {
  let cap=1<<bits,keys=new Float64Array(cap).fill(-1),at=new Int32Array(cap),count=0; const list=[];
  const slot=(k,keys,cap)=>{ let h=(Math.imul(k%4294967296|0,0x9E3779B1)^Math.imul(k/4294967296|0,0x85EBCA6B))>>>0; h=(h^h>>>15)&cap-1; while (keys[h]!==-1 && keys[h]!==k) h=h+1&cap-1; return h; };
  return {
    get:k=>{ const h=slot(k,keys,cap); return keys[h]===-1?-1:at[h]; },
    add(k) {
      let h=slot(k,keys,cap); if (keys[h]!==-1) return -1;
      if (count*2>=cap) { const old=keys,oa=at; cap*=2; keys=new Float64Array(cap).fill(-1); at=new Int32Array(cap); old.forEach((q,i)=>{ if (q!==-1) { const g=slot(q,keys,cap); keys[g]=q; at[g]=oa[i]; } }); h=slot(k,keys,cap); }
      keys[h]=k; at[h]=count; list.push(k); return count++;
    },
    list,get size() { return count; }
  };
}
function explore(G,from,limit=3e6) {
  const seen=table(),far=[],prev=[],{n,size,weight,mask,all}=G; let choices=0;
  for (const s of from) if (seen.add(G.code(s))>=0) { far.push(0); prev.push(-1); }
  for (let head=0;head<seen.size;head++) {
    const c=seen.list[head]; let o=0; const s=G.state(c); for (let i=0;i<n;i++) o|=mask[i][s[i]];
    for (let i=0;i<n;i++) if ((o&all[i])===mask[i][s[i]]) {
      choices++;
      for (let p=0,b=c-s[i]*weight[i];p<size[i];p++) if (p!==s[i] && seen.add(b+p*weight[i])>=0) { far.push(far[head]+1); prev.push(head); }
    }
    if (seen.size>limit) return null;
  }
  const last=seen.size-1;
  return {size:seen.size,depth:far[last],choices:choices/seen.size,codes:seen.list,far,
    distance:s=>{ const k=seen.get(G.code(s)); return k<0?Infinity:far[k]; },
    // The turns from s to the nearest state of `from`.
    path(s) { let k=seen.get(G.code(s)); if (k<0) return null; const out=[G.state(seen.list[k])]; while (prev[k]>=0) { k=prev[k]; out.push(G.state(seen.list[k])); } return out; }};
}
// Random closed walks through every dial, or walks from one dial to another.
function loops(web,random,count=1,{ends=null,tries=4000}={}) {
  const n=web.around.length,out=[],seen=new Set();
  for (let t=0;t<tries && out.length<count;t++) {
    const first=ends?ends[0]:0,walk=[first],on=new Set(walk); let steps=0;
    const grow=()=>{
      const v=walk.at(-1);
      if (walk.length===n) return ends?v===ends[1]:web.around[v].includes(first);
      if (++steps>n*40) return false;
      const next=web.around[v].filter(w=>!on.has(w)).map(w=>[web.around[w].filter(x=>!on.has(x)).length+random()*1.5,w]).sort((a,b)=>a[0]-b[0]);
      for (const [,w] of next) { if (ends && w===ends[1] && walk.length!==n-1) continue; walk.push(w); on.add(w); if (grow()) return true; walk.pop(); on.delete(w); }
      return false;
    };
    if (grow()) { const a=walk.join(),b=[walk[0],...walk.slice(1).reverse()].join(); if (!seen.has(a) && (ends || !seen.has(b))) { seen.add(a); out.push(walk.slice()); } }
  }
  return out;
}
function ropes(web,walk,state,settings,slots) {
  const n=walk.length,out=[];
  walk.forEach((v,i)=>{ const a=web.around[v].indexOf(walk[(i-1+n)%n]),b=web.around[v].indexOf(walk[(i+1)%n]); out[v]=[a,b].map(k=>mod(slots(v)[k]-state[v],settings[v])); });
  return out;
}
// Ropes join when two touching dials both bring an end to their contact.
function closed(web,rope,settings,slots) {
  const n=rope.length,at=range(n).map(i=>{ const m=new Map(slots(i).map((s,k)=>[s,k])); return range(settings[i]).map(p=>rope[i].map(r=>m.get(mod(r+p,settings[i]))??-1)); });
  return s=>{
    let v=0,from=at[0][s[0]][0]; if (from<0) return false;
    for (let t=0;t<n;t++) {
      const [a,b]=at[v][s[v]],k=from===a?b:a; if (k<0) return false;
      const w=web.around[v][k],back=web.around[w].indexOf(v),ends=at[w][s[w]]; if (back!==ends[0] && back!==ends[1]) return false;
      v=w; from=back; if (v===0) return t===n-1 && from===at[0][s[0]][0];
    }
    return false;
  };
}
module.exports={rim,game,explore,loops,ropes,closed,mod,range};
