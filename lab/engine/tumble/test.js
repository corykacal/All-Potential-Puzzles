// Tests for Tumble. A second solver, written only from the rules in the README,
// walks tiles cell by cell on squared paper. It shares no code with tumble.js.
"use strict";
const assert=require("node:assert"),path=require("node:path"),engine=path.join(__dirname,"..");
const {load,rigOf}=require(path.join(engine,"load.js")),{play}=require(path.join(engine,"fit.js"));
const began=Date.now(),say=t=>console.log("ok  "+t);

// ---- Squared paper: column 0 and 1 are the shafts, row `below` is the bar's row.
// Columns -1 and 2 exist only in that row. The bar covers three cells from `left`:
// two open bays and a block. Tiles are a list of [x,y].
function paper(below,above,tiles) {
  const top=below+above,inside=(x,y)=>y===below?x>=-1&&x<=2:(x===0||x===1)&&y>=0&&y<=top;
  const at=(cells,x,y)=>cells.findIndex(c=>c[0]===x&&c[1]===y);
  return {
    turn([cells,left,down],way) {
      const side=(down+(way==="L"?1:3))%4; cells=cells.map(c=>[...c]);
      if (side===1 || side===3) {
        const to=side===1?-1:0;
        for (const c of cells) if (c[1]===below) c[0]+=to-left;
        return [cells,to,side];
      }
      const dy=side===0?-1:1;
      for (let moved=true;moved;) {
        moved=false;
        for (const c of cells) {
          const y=c[1]+dy,shut=(x,y)=>y===below&&x===left+2;
          // A tile in the side bay has the frame above and below it.
          if (!inside(c[0],y) || shut(c[0],y) || at(cells,c[0],y)>=0) continue;
          c[1]=y; moved=true;
        }
      }
      return [cells,left,side];
    },
    won:([cells,,down])=>down===0 && cells.slice(0,2*below).every(([x,y],k)=>x===Math.floor(k/below) && y===k%below),
    key:JSON.stringify,tiles
  };
}
function explore(game,start) {
  const seen=new Map([[game.key(start),0]]),line=[start]; let best=null;
  for (let i=0;i<line.length;i++) {
    const d=seen.get(game.key(line[i])); if (best===null && game.won(line[i])) best=d;
    for (const w of "LR") { const n=game.turn(line[i],w),k=game.key(n); if (!seen.has(k)) { seen.set(k,d+1); line.push(n); } }
  }
  return {best,positions:seen.size};
}
// Read a start position of the engine off as cells, tile by tile.
function cellsOf(board,q) {
  const out=[]; q.low.forEach((l,i)=>l.forEach((t,k)=>out[t-1]=[i,k]));
  q.bay.forEach((t,k)=>{ if (t) out[t-1]=[k-1+q.bar,board.below]; });
  q.high.forEach((l,i)=>l.forEach((t,k)=>out[t-1]=[i,board.below+board.above+1-l.length+k])); return [out,q.bar-1,q.down];
}
const wanted=[];
for (const [level,seed] of [[0,42],[1,7],[2,42],[3,5]]) {
  const {result:r}=load(__dirname,{seed,level}),{board,start,solution}=r.layout,game=paper(board.below,board.above);
  let c=cellsOf(board,start),s=start;
  const e=explore(game,c);
  assert.equal(e.best,solution.length,"level "+level+" seed "+seed+": the two solvers disagree");
  for (const w of solution) { assert(!game.won(c),"won too early"); c=game.turn(c,w); s=Tumble.turn(board,s,w); }
  assert(game.won(c) && Tumble.solved(board,s),"the solution does not win");
  // Every position can be finished, and the mixing turns lead from the finished ring to the start.
  const a=Tumble.atlas(board); assert.equal(a.stuck,0); assert.equal(a.list.length,e.positions,"the two models count different positions");
  let m=Tumble.home(board); for (const w of r.metrics.setup) m=Tumble.turn(board,m,w); assert.equal(Tumble.code(m),Tumble.code(start));
  // Must fail: leave any one turn out and the ring stays broken.
  for (const k of [0,solution.length>>1,solution.length-1]) { let b=cellsOf(board,start); [...solution].forEach((w,i)=>{ if (i!==k) b=game.turn(b,w); }); assert(!game.won(b),"still wins without turn "+(k+1)); }
  wanted.push("level "+level+" seed "+seed+": "+solution.length+" turns, "+e.positions+" positions, worst "+a.most);
}
// More starts, rule only: any standing position, same shortest length from both solvers.
let more=0;
for (const [board,count] of [[Tumble.boards[0],40],[Tumble.boards[2],15],[Tumble.boards[3],4]]) {
  const a=Tumble.atlas(board),rand=PuzzleLab.random(99),game=paper(board.below,board.above);
  for (let k=0;k<count;) { const i=rand(a.list.length); if (a.list[i].down) continue; k++; more++; assert.equal(explore(game,cellsOf(board,a.list[i])).best,a.far[i]); }
}
say("two separate solvers agree, also on "+more+" more starts, and every position can be finished"); wanted.forEach(x=>console.log("    "+x));

// Must fail: a bar without its block lets tiles through, and the checker has to notice.
{
  const {result:r}=load(__dirname,{seed:42,level:1}),rig=rigOf(r),s=TumbleMesh.sizes({tile:18,below:2,clearance:.35});
  const bar=r.parts.find(p=>p.name==="Bar"),{rect,union,layers}=PuzzleSolid,b=s.bar/2,z=TumbleMesh.z,end=1.5*s.P+1.6;
  const open=layers([{region:rect(-end,-b,end,b),z0:z.skin+.1,z1:z.plate},{region:union(...[-1.5,-.5,.5,1.5].map(k=>rect(k*s.P-1.6,-b,k*s.P+1.6,b))),z0:z.plate,z1:z.top}]);
  const wrong=PuzzleGeometry.part("Bar",open,bar.color,bar.center);
  // Stand where a tile hangs over the block, then ask for the same blocked push with both bars.
  const a=Tumble.atlas(r.layout.board),q=a.list.find(q=>q.down===0&&q.bar===0&&q.high[1].length);
  assert(q,"no position rests a tile on the block");
  const only={...rig,start:q,solution:[],moves:()=>[{id:"stay",to:q,path:[rig.pose(q)]}],blocked:x=>rig.blocked(x).filter(m=>/through the block/.test(m.id))};
  const good=play(r.parts,only,{walks:1,length:1}),bad=play(r.parts.map(p=>p.name==="Bar"?wrong:p),only,{walks:1,length:1});
  assert(good.ok && good.stopped>0,"the real block does not stop the tile: "+JSON.stringify(good.faults)); assert(!bad.ok && bad.faults.some(f=>f.kind==="cheat"),"the checker missed a bar without a block");
  say("the block stops a tile, and a bar without it is caught");
}
// A bar stopped anywhere between its two stops shuts both shafts, so half a slide buys nothing.
{
  const {straight}=require(path.join(engine,"sweep.js")),s=TumbleMesh.sizes({tile:18,below:2,clearance:.35}),bar=TumbleMesh.bar(s),tile=TumbleMesh.tile(s,null);
  let least=Infinity,places=0;
  for (let gone=2;gone<=s.P-2;gone+=.5) for (const x of s.X) for (const lean of [-s.play,0,s.play]) for (const up of [1,-1]) {
    const r=straight(tile,bar,[0,-up*s.h,0],{poseA:{dx:x+lean,dy:up>0?s.Y2+s.h/2+.05:s.Y1-s.h/2-.05},poseB:{dx:s.P/2-gone,dy:s.mid}});
    places++; least=Math.min(least,r.width);
  }
  assert(least>=.6,"a half-way bar lets a tile past: "+least); say("a bar left anywhere between its stops shuts both shafts, by "+least.toFixed(1)+" mm or more, "+places+" places tried");
}
// The picture is whole in one way only: every tile carries a different piece.
for (const below of [2,3]) {
  const s=TumbleMesh.sizes({tile:18,below,clearance:.35}),{transform,rect,intersection,difference}=PuzzleSolid,ring=TumbleMesh.ring(s);
  const area=R=>R.reduce((t,l)=>t+l.reduce((u,[x,y],i)=>{ const [a,b]=l[(i+1)%l.length]; return u+(x*b-a*y)/2; },0),0);
  const bit=(c,k)=>intersection(transform(ring,{dx:-s.X[c],dy:-(s.Y0+(k+.5)*s.h)}),rect(-9,-9,9,9)),all=[0,1].flatMap(c=>Array.from({length:below},(_,k)=>bit(c,k)));
  let least=Infinity; all.forEach((a,i)=>all.slice(i+1).forEach(b=>{ least=Math.min(least,Math.abs(area(difference(a,b)))); }));
  assert(least>40,"two tiles look alike"); say(2*below+" ring tiles, any two differ by at least "+least.toFixed(0)+" square mm of ring");
}
console.log("all good in "+((Date.now()-began)/1000).toFixed(1)+" s");
