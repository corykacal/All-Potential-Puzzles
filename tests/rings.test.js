"use strict";
// Exhaustive small physical compiler check and independent full-coverage BFS.
const assert=require("node:assert/strict");
for (const s of ["docs/geometry","docs/core","maker/channel","maker/rings","maker/session"]) require("../"+s);
const G=PuzzleGeometry;
function* partitions(n,min=3) {
  if(!n) yield [];
  for(let k=min;k<=n;k++)for (const rest of partitions(n-k,k))yield [k,...rest];
}
function bfs(graph) {
  const {vertices,edges}=graph, adj=vertices.map(()=>[]);
  edges.forEach(({from,to},i)=>{
    const a=vertices.indexOf(from), b=vertices.indexOf(to);
    adj[a].push([b,1<<i]);adj[b].push([a,1<<i]);
  });
  const all=(1<<edges.length)-1, goal=vertices.indexOf(graph.goal);
  const todo=[[vertices.indexOf(graph.start),0,0]], seen=new Set();
  for(const [x,mask,d] of todo){
    if(x===goal && mask===all)return d;
    for(const [v,b] of adj[x]){
      const key=(mask|b)*vertices.length+v;
      if(!seen.has(key)){seen.add(key);todo.push([v,mask|b,d+1]);}
    }
  }
}
function quotient(g){
  const q=new Map();
  const type=v=>v.length===1?"Core":v;
  for(const u of g.vertices){
    const choices=[];
    for(const {from,to,label,reverse} of g.edges){
      if(from===u)choices.push([label,type(to)]);
      if(to===u)choices.push([reverse,type(from)]);
    }
    choices.sort();
    if(q.has(type(u)))assert.deepEqual(q.get(type(u)),choices);
    else q.set(type(u),choices);
  }
  return q;
}
let builds=0;
for(const n of [4,6,8,10])for (const ball of ["5","6","8"]){
  let first;
  for(const sizes of partitions(n)){
    const spec={...KitSession.initial("channel"),graph:RingGraph(sizes),
      params:{ball,objective:"Every row"}};
    const r=KitSession.make(spec);
    const d=2*n+2+(n+sizes.filter(x=>x%2).length)/2;
    assert.equal(r.metric[0],d);
    assert.equal(KitSession.make({...spec,params:{ball,objective:"Reach"}}).metric[0],2);
    if(n<=6 && ball==="6")assert.equal(bfs(r.graph),d);
    const stls=r.parts.map(p=>Buffer.from(G.stl([p])));
    if(!first)first={stls,q:quotient(r.graph)};
    else{
      assert.deepEqual(quotient(r.graph),first.q);
      stls.forEach((stl,i)=>assert.equal(stl.equals(first.stls[i]),i!==2));
    }
    builds++;
  }
}
assert.throws(()=>RingGraph([2,4]));
assert.throws(()=>RingGraph([6,6]));
console.log(builds,"ring builds verified. Only the port sheet differs.");
