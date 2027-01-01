const M=require('./lib.js'),C=M.C;
for(const f of['f1','d1','d2']){const G=M.graph(M.load(__dirname+'/../prototype/'+f+'.json'));console.log('\n==',f,'start',G.pos[G.start].join(''));const s=M.stats(G,undefined,200);console.log(Object.entries(s).map(([k,v])=>k+' '+(+v.toFixed(3))).join(' | '));
 // layer widths
 const w=[];for(const d of G.dist)w[d]=(w[d]||0)+1;console.log('layers',w.join(' '));console.log('layers of width1:',w.filter(x=>x==1).length);
 for(const o of[{},{mem:4},{mem:20},{mem:60},{noise:.5},{noise:2},{pen:0}]){const a=M.effort(G,1000,{...o,cap:3000});console.log(JSON.stringify(o),'p10/50/90',M.q(a).join('/'),'solved<=300',a.filter(x=>x<=300).length/1000,'fail',a.filter(x=>x>=3000).length/1000)}
 const R=C.rng(3),a=[];for(let i=0;i<1000;i++)a.push(M.rand(G,R,20000));console.log('random no-undo',M.q(a).join('/'));
 if(G.D){// closing
  const toHome=M.bfs(G.nb,[0]).d,wins=G.win.map((x,i)=>x?i:-1).filter(i=>i>=0);console.log('win states',wins.length,'dist to closed p0/50/max',M.q(wins.map(i=>toHome[i]),[0,.5,1]).join('/'));
  // number of distinct shortest routes
  const cnt=new Float64Array(G.n);const ord=[...Array(G.n).keys()].sort((a,b)=>toHome[a]-toHome[b]);cnt[0]=1;for(const v of ord)for(const[t]of G.nb[v])if(toHome[t]===toHome[v]+1)cnt[t]+=cnt[v];
  const near=wins.filter(i=>toHome[i]==s.depth);console.log('nearest wins',near.length,'shortest routes',near.map(i=>cnt[i]).join(','));
  const cw=G.win.map((x,i)=>i===0),h=G.pos.map(d=>d.reduce((a,v)=>a+v,0)),b=[];const R=C.rng(4);for(let i=0;i<1000;i++)b.push(M.human(G,R,{win:cw,h,start:near[i%near.length]}));console.log('human close p10/50/90',M.q(b).join('/'))}
 else{for(const mode of['uniform push','new bar each time'])for(const k of[10,30,100,300,1000]){const R=C.rng(7),d=[];for(let i=0;i<4000;i++){let s=0,l=-1;for(let j=0;j<k;j++){let o=G.nb[s];if(mode[0]=='n'){const z=o.filter(x=>x[1]!==l);if(z.length)o=z}const c=o[R()*o.length|0];s=c[0];l=c[1]}d.push(G.dist[s])}console.log(mode,k,'p0/10/25/50/75/90/max',M.q(d,[0,.1,.25,.5,.75,.9,1]).join('/'),'P(<10)',(d.filter(x=>x<10).length/40).toFixed(1)+'%','P(>=30)',(d.filter(x=>x>=30).length/40).toFixed(1)+'%')}
  const d=[...G.dist];console.log('uniform state',M.q(d,[0,.1,.25,.5,.75,.9,1]).join('/'));
  // any legal position, including unreachable ones
  let ok=0;for(const x of G.g.ok)ok+=x;console.log('legal states',ok,'reachable',G.n)}}
