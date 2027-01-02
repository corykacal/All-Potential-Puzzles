// node test_rules.js
"use strict";
const assert=require("assert"),{F,R,GO,NAMES,CORNERS,POND,points,fits,rules,solve,show}=require("./rules.js"),B=require("./boards.js"),L=require("./floor.js");
// A second set of rules, written in board cells: a wall is an edge between two cells and a duck is pushed when its edge is hit.
function slow(board,fence,ducks,[dx,dy]){
  const to=[fence[0]+dx,fence[1]+dy];
  if(to.some(v=>v<0||v>=R))return null;
  const walls=new Set(),G=F+R-1,edge=(a,b)=>[a,b].map(p=>p.join(",")).sort().join(" ");
  const add=([a,b],[c,d])=>{const x=to[0]+Math.min(a,c),y=to[1]+Math.min(b,d);walls.add(a==c?edge([x-1,y],[x,y]):edge([x,y-1],[x,y]));};
  for(const bar of board.bars)points(bar).forEach((p,n,all)=>{if(n)add(all[n-1],p);});
  for(let n=0;n<F;n++){add([0,n],[0,n+1]);add([F,n],[F,n+1]);add([n,0],[n+1,0]);add([n,F],[n+1,F]);}
  // after the move a duck is one cell further when the wall behind it, now one cell on, has passed its place
  const moved=new Set();
  const push=d=>{const k=d.join();if(moved.has(k))return;moved.add(k);const n=[d[0]+dx,d[1]+dy];if(ducks.some(e=>e.join()==n.join()))push(n);};
  for(const d of ducks)if(walls.has(edge(d,[d[0]+dx,d[1]+dy])))push(d);
  const after=ducks.map(d=>moved.has(d.join())?[d[0]+dx,d[1]+dy]:d);
  assert(after.every(([x,y])=>x>=to[0]&&y>=to[1]&&x<to[0]+F&&y<to[1]+F&&x<G&&y<G),"a duck left the fence");
  assert(new Set(after.map(String)).size==ducks.length,"two ducks in one cell");
  return{fence:to,ducks:after};
}
const rnd=B.random(5),pick=n=>rnd()*n|0;let steps=0;
for(let n=0;n<1500;n++){
  const bars=[],ducks=[];
  for(let t=0;t<12;t++){const more=[...bars,[pick(4),1+pick(3),1+pick(3)]];if(fits(more)&&more.length<7)bars.push(more.at(-1));}
  for(let t=1+pick(4);ducks.length<t;){const d=[pick(F),pick(F)];if(!ducks.some(e=>""+e==""+d))ducks.push(d);}
  const board={bars,ducks,fence:[pick(R),pick(R)]},r=rules(board);
  let s=r.start,at={fence:board.fence,ducks:ducks.map(([x,y])=>[x+board.fence[0],y+board.fence[1]])};
  for(let t=0;t<30;t++){const d=pick(4),a=r.go(s,d),b=slow(board,at.fence,at.ducks,GO[d]);
    assert.equal(a<0,b===null);if(!b)continue;
    s=a;at=b;steps++;const read=r.read(s);
    assert.deepEqual(read.fence,at.fence);
    assert.deepEqual(read.ducks.map(([x,y])=>[x+at.fence[0],y+at.fence[1]].join()).sort(),at.ducks.map(String).sort());
    assert.equal(r.won(s),at.ducks.every(([x,y])=>POND.some(([p,q])=>p==x&&q==y)));}}
// The first board of the idea, in the pictures.
const first={bars:[[3,2,3],[0,2,1],[2,2,1]],ducks:CORNERS},r=solve(first,true);
assert.deepEqual([r.steps,r.turns,r.places,r.dead,r.tempting],[28,22,2101,0,26]);
// One long bar alone keeps two ducks on each side of it: that board has no solution.
assert.equal(solve({bars:[[3,2,3]],ducks:CORNERS}).steps,-1);
// Every level: 20 different boards, one printed set of bars, no dead ends, and the solution wins when it is played.
for(let n=1;n<5;n++){const all=B.boards(n),w=B.LEVELS[n];
  assert.equal(new Set(all.map(B.shape)).size,20);
  for(const b of all){assert(fits(b.bars)&&B.enough(b.bars)&&b.ducks.length==n&&b.r.dead==0);
    assert(b.r.steps>=w.least&&b.r.steps<=w.most);if(n==1)assert(b.r.steps<8);
    const q=rules(b);let s=q.start;b.r.path.forEach((d,i)=>{assert(!q.won(s));s=q.go(s,d);assert(s>=0);});assert(q.won(s));}
  const again=B.level(all[0].seed,n);assert.deepEqual(again.bars,all[0].bars);}
// The floor: at friction 0.2 to 0.6 the worst error stays below what the dots can take, and no push tips a duck.
for(let mu=.2;mu<.601;mu+=.05){assert(L.worst(mu)<L.allowed(mu));assert(L.force(L.worst(mu),mu)<L.tip(mu));assert(L.drag(mu)<1);}
assert(!L.hollow(30,.6).works&&L.hollow(40,.6).works);
console.log(`ok: ${steps} random steps agree with the second set of rules, 80 boards, floor`);
