// Which tray types can the generator's own placing rule build?
const {reduce,text}=require("./reduce.js"), fs=require("fs"), G=GearMaze;
const key=r=>{ // plane tree with two marked corners, up to mirror and swapping the doorways
  const one=rev=>{ const o=r.order.map((l,k)=>{ const q=l.map(x=>r.t[x]); return rev?q.slice().reverse():q; });
    const mark=([g,c])=>{ const d=r.order[g].length; return r.t[g]+">"+r.t[r.order[g][rev?(c+1)%d:c]]; };
    const cyc=q=>{ const i=q.indexOf(Math.min(...q)); return [...q.slice(i),...q.slice(0,i)].join(","); };
    return r.t.map((t,k)=>[t,cyc(o[k])]).sort((a,b)=>a[0]-b[0]).map(x=>x[0]+":"+x[1]).join(" ")+" | "+[mark(r.enter),mark(r.door)].sort().join(" "); };
  return [one(false),one(true)].sort()[0]; };
module.exports={key};
if(require.main===module){ const [n,tries,seed]=process.argv.slice(2).map(Number), rand=PuzzleLab.random(seed), seen=new Map(); let ok=0;
  for(let i=0;i<tries;i++){ const set=G.sets[n][rand(G.sets[n].length)], l=G.place(rand,set); if(!l) continue; ok++; l.gears.forEach(g=>{g.grid=0;}); G.pockets(rand,l,55); const k=key(reduce(l)); const e=seen.get(k); if(e) e.n++; else seen.set(k,{n:1,layout:l}); }
  const list=[...seen].map(([k,v])=>({key:k,n:v.n,layout:v.layout})).sort((a,b)=>b.n-a.n);
  fs.writeFileSync(`types${n}.json`,JSON.stringify(list)); console.log(n,"placed",ok,"types",list.length,"seen once",list.filter(x=>x.n===1).length);
  fs.writeFileSync(`types${n}.txt`,list.map(x=>x.key.replace(/ /g,"_")+" "+x.n+" "+text(reduce(x.layout))).join("\n")+"\n"); }
