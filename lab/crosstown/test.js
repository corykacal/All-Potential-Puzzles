// node lab/crosstown/test.js
"use strict";
const assert=require("node:assert/strict"),path=require("node:path");
const {load}=require("../engine/load.js");
const make=o=>load(__dirname,o).result; let n=0;
const test=(name,f)=>{ f(); n++; console.log("ok  "+name); };

// A second solver, written from the printed layout alone. It moves one click at a time,
// and a click costs a push unless it carries on with the same bar the same way.
function slow({bars:k,cells:n,tiles,start}) {
  const wall=(r,c,x,y,dx,dy)=>{ const t=tiles[r*k+c]; return dx?t.right[y*n+Math.min(x,x+dx)]==="1":t.up[Math.min(y,y+dy)*n+x]==="1"; };
  const first=[...start,-1,0],cost=new Map([[first.join(),0]]),won=s=>s.slice(0,2*k).every(v=>v===(n-1)/2);
  for (let level=[first],d=0;level.length;d++) {
    const later=[];
    for (let i=0;i<level.length;i++) {
      const s=level[i]; if (cost.get(s.join())!==d) continue;
      if (won(s)) return d;
      for (let b=0;b<2*k;b++) for (const step of [1,-1]) {
        const v=s[b]+step; if (v<0 || v>=n) continue;
        let hit=false;
        for (let j=0;j<k;j++) hit||=b<k?wall(b,j,s[b],s[k+j],step,0):wall(j,b-k,s[j],s[b],0,step);
        if (hit) continue;
        const same=s[2*k]===b && s[2*k+1]===step,next=s.slice(); next[b]=v; next[2*k]=b; next[2*k+1]=step;
        const key=next.join(),c=d+(same?0:1);
        if (!(cost.get(key)<=c)) { cost.set(key,c); (same?level:later).push(next); }
      }
    }
    level=later;
  }
  return -1;
}
const cases=[[0,0],[0,3],[1,0],[1,1],[1,3],[2,0]];
test("A second solver finds the same number of pushes",()=>{
  for (const [size,level] of cases) for (const seed of [42,7]) { const r=make({size,level,seed}); assert.equal(slow(r.layout),r.metric[0]); }
});
test("Every listed layout of the same tiles has the length it says",()=>{
  const {layout:l}=make({size:1,level:1}),R=CrosstownRules,tiles=l.tiles.map(t=>({right:Uint8Array.from(t.right),up:Uint8Array.from(t.up)}));
  for (const c of l.cards) {
    assert.deepEqual(c.lay.map(x=>x[0]).sort(),[0,1,2,3]);
    const laid=c.lay.map(([t,q])=>R.turn(tiles[t],l.cells,q)).map(t=>({right:[...t.right].join(""),up:[...t.up].join("")}));
    assert.equal(slow({...l,tiles:laid}),c.pushes);
  }
});
test("Four quarter turns bring a tile back, and one turn moves a known wall correctly",()=>{
  const R=CrosstownRules,t={right:new Uint8Array(9),up:new Uint8Array(9)}; t.right[0]=1; // between (0,0) and (1,0)
  assert.deepEqual(R.turn(t,3,4),t);
  assert.deepEqual([...R.turn(t,3).up],[0,0,1,0,0,0,0,0,0]); // between (2,0) and (2,1)
});
test("The same seed gives the same puzzle, and other seeds differ",()=>{
  const a=s=>JSON.stringify(make({seed:s}).layout); assert.equal(a(5),a(5)); assert.notEqual(a(5),a(6));
});
test("Walling in a star makes the puzzle impossible for both solvers",()=>{
  const {layout:l}=make({size:1,level:0}),mid=12,t=l.tiles[0],put=(s,i)=>s.slice(0,i)+"1"+s.slice(i+1);
  t.right=put(put(t.right,mid),mid-1); t.up=put(put(t.up,mid),mid-5);
  assert.equal(slow(l),-1);
  assert.equal(CrosstownRules.solve(l.tiles.map(t=>({right:[...t.right].map(Number),up:[...t.up].map(Number)})),5,2).pushes,-1);
});
console.log(n+" tests passed");
