// Run node test_dot.js from the repository root. No files are written.
"use strict";
const assert=require("node:assert/strict");
const html=require("node:fs").readFileSync("./docs/index.html","utf8");
for (const [,file] of html.matchAll(/<script[^>]+src="([\w-]+\.js)"/g)) {
  if (file==="viewer.js") break;
  require("./docs/"+file);
}
const G=PuzzleGeometry, near=(a,b)=>Math.abs(a-b)<.0001;

// Independent move graph. Read the existing domino anchors. A neighboring
// parallel domino makes a turn possible, an adjacent dot permits an exchange.
function neighbors(board,n) {
  const out=new Map();
  function add(indices,pattern,move) {
    const cells=Array.from(board);
    indices.forEach((j,k)=>cells[j]=pattern[k]);
    out.set(cells.join(""),move);
  }
  for (let i=0;i<board.length;i++) {
    const across=board[i]==="H";
    if (!across && board[i]!=="V") continue;
    const x=i%n+1, y=Math.floor(i/n)+1;
    const d=across?1:n, other=across?n:1;
    if (x<n && y<n && board[i+other]===board[i])
      add([i,i+1,i+n,i+n+1],across?"VVvv":"HhHh",{type:"flip",x,y});
    const axis=across?x:y, pair=across?"Hh":"Vv";
    for (const dir of [-1,1]) {
      if (dir===-1?axis===1:axis+1===n) continue;
      const from=i+(dir===-1?-d:2*d), to=from-2*dir*d, first=Math.min(from,to);
      if (board[from]!==".") continue;
      add([first,first+d,first+2*d],dir===-1?pair+".":"."+pair,
        {type:"swap",x:from%n+1,y:Math.floor(from/n)+1,toX:to%n+1,toY:Math.floor(to/n)+1});
    }
  }
  return out;
}

function bfs(goal,n) {
  const seen=new Map([[goal,0]]);
  for (const [board,depth] of seen) {
    for (const next of neighbors(board,n).keys()) if (!seen.has(next)) seen.set(next,depth+1);
  }
  return seen;
}

// A swap moves the dot two cells and preserves horizontal counts by row
// and vertical counts by column. Each flip changes two adjacent counts.
// Subtract the previous boundary's signed contribution to recover the next.
function lowerBound({n,start,goal}) {
  const a=start.indexOf("."), b=goal.indexOf(".");
  const swaps=(Math.abs(a%n-b%n)+Math.abs(Math.floor(a/n)-Math.floor(b/n)))/2;
  function flips(letter) {
    let net=0,total=0;
    for (let k=0;k<n;k++) {
      let delta=0;
      for (let j=0;j<n;j++) {
        const i=letter==="H"?k*n+j:j*n+k;
        delta+=Number(goal[i]===letter)-Number(start[i]===letter);
      }
      net=delta-net;
      total+=Math.abs(net);
    }
    assert.equal(net,0);
    return total;
  }
  return swaps+Math.max(flips("H"),flips("V"));
}

const kinds=new Set();
function verifyRoute(layout,path) {
  const {n,start,goal}=layout;
  let board=start;
  for (const move of path) {
    kinds.add(move.type);
    const choices=neighbors(board,n);
    const next=PuzzleDot.apply(board,n,move);
    assert.deepEqual(choices.get(next),move);
    board=next;
  }
  assert.equal(board,goal);
  assert.notEqual(start.indexOf("."),goal.indexOf("."));
  assert.equal(path.length,n===5?bfs(goal,n).get(start):lowerBound(layout));
}

// Read only float32 STL coordinates, rotate and overturn loose parts, then
// jumble them. Do not expose names, colors, print placement or saved poses.
function scatter(plate,seed) {
  const random=PuzzleLab.random(seed);
  const bag=plate.map(p=>{
    const bytes=new DataView(G.stl([p]));
    const quarter=random(4), sign=random(2)?-1:1, v=[];
    for (let face=0;face<bytes.getUint32(80,true);face++) for (let j=0;j<3;j++) {
      const at=96+50*face+12*j;
      let x=bytes.getFloat32(at,true),y=sign*bytes.getFloat32(at+4,true);
      for (let k=0;k<quarter;k++) [x,y]=[-y,x];
      v.push([x,y,sign*bytes.getFloat32(at+8,true)]);
    }
    return v;
  });
  for (let i=bag.length-1;i>0;i--) {
    const j=random(i+1);
    [bag[i],bag[j]]=[bag[j],bag[i]];
  }
  return bag;
}

// The broad flat foot goes underneath each raised tile. The tray's rim
// exposes less horizontal area than its underside, even with a label.
function upright(v) {
  const {lo,hi,size}=G.bounds(v);
  function area(z) {
    let sum=0;
    for (let i=0;i<v.length;i+=3) {
      const a=v[i], b=v[i+1], c=v[i+2];
      if (near(a[2],z) && near(b[2],z) && near(c[2],z))
        sum+=Math.abs((b[0]-a[0])*(c[1]-a[1])-(c[0]-a[0])*(b[1]-a[1]))/2;
    }
    return sum;
  }
  const down=area(lo[2])>area(hi[2]);
  return {size,v:v.map(([x,y,z])=>[x-lo[0]-size[0]/2,(down?1:-1)*(y-lo[1]-size[1]/2),
    down?z-lo[2]:hi[2]-z])};
}

function recover(bag,grids) {
  const parts=bag.map(upright).sort((a,b)=>b.size[0]-a.size[0]);
  const tray=parts.shift(), n=grids[0].split("\n").length;
  const [w,h,top]=tray.size, pitch=(w-5.2)/n;
  assert.ok(near(w,h));
  const north=tray.v.find(([x,y,z])=>near(z,top-1.4) && near(Math.hypot(x,y),w/2));
  assert.ok(north,"Missing rim notch");
  const angle=Math.PI/2-Math.atan2(north[1],north[0]);
  assert.ok(tray.v.some(([x,y,z])=>near(x*Math.cos(angle)-y*Math.sin(angle),0) &&
    near(x*Math.sin(angle)+y*Math.cos(angle),h/2-2.6) && near(z,top-1.4)));
  const dots=parts.filter(t=>near(t.size[0],t.size[1]));
  assert.equal(dots.length,1,"Expected one square dot tile");
  const dot=dots[0], edge=dot.size[0];
  assert.ok(near(dot.size[2],6.8) && pitch-edge>0 && pitch-edge<1);
  const crown=dot.v.filter(q=>near(q[2],6.8));
  const radius=Math.max(...crown.map(([x,y])=>Math.hypot(x,y)));
  assert.ok(near(radius,.31*pitch-.4));
  assert.ok(dot.v.some(([x,y,z])=>near(z,3.6) && near(Math.hypot(x,y),.31*pitch)));
  assert.ok(crown.every(([x,y])=>near(Math.hypot(x,y),radius) || near(Math.hypot(x,y),0)));
  for (const p of parts) if (p!==dot) {
    const [a,b,z]=p.size;
    assert.ok(near(Math.min(a,b),edge) && near(Math.max(a,b),pitch+edge) && z>6.8);
  }
  return grids.map(text=>{
    const rows=text.split("\n"), occupied=new Map(), board=[];
    assert.ok(rows.length===n && rows.every(row=>row.length===n));
    Array.from(rows.join("")).forEach((c,i)=>{
      if (!occupied.has(c)) occupied.set(c,[]);
      occupied.get(c).push(i);
    });
    assert.equal(occupied.size,parts.length);
    assert.equal(occupied.get(".")?.length,1);
    for (const [symbol,cells] of occupied) {
      const [i,j]=cells;
      if (symbol===".") { board[i]="."; continue; }
      const horizontal=j===i+1 && j%n>0;
      assert.ok(cells.length===2 && (horizontal || j===i+n),"Diagram requires an invalid tile");
      board[i]=horizontal?"H":"V"; board[j]=horizontal?"h":"v";
    }
    return board.join("");
  });
}


// Decode every seated pose directly from part positions, independent of
// move captions, colors, saved board strings or assigned domino names.
const bottom=p=>p.center[2]-p.size[2]/2;
function seated(parts,n,pitch) {
  const cells=Array(n*n).fill("?");
  function put(i,c) {
    assert.equal(cells[i],"?");
    cells[i]=c;
  }
  for (const p of parts.slice(1)) {
    assert.ok(near(bottom(p),2.4));
    const dot=p.name==="Center", horizontal=near(Math.sin(p.rotate),0);
    const x=(n-1)/2+p.center[0]/pitch-(horizontal&&!dot?0.5:0);
    const y=(n-1)/2-p.center[1]/pitch-(!horizontal&&!dot?0.5:0);
    assert.ok(near(x,Math.round(x)) && near(y,Math.round(y)));
    const i=n*Math.round(y)+Math.round(x);
    put(i,dot?".":horizontal?"H":"V");
    if (!dot) put(i+(horizontal?1:n),horizontal?"h":"v");
  }
  return cells.join("");
}

function checkMotion(r) {
  const {layout:{n,start,goal},path,walkthrough,recipe:{params:{pitch}}}=r;
  assert.equal(walkthrough.length,path.length+1);
  assert.ok(walkthrough[0].parts===r.parts);
  let board=seated(r.parts,n,pitch);
  assert.equal(board,start);
  for (let step=1;step<=path.length;step++) {
    const a=walkthrough[step-1].parts, b=walkthrough[step].parts, move=path[step-1];
    assert.equal(walkthrough[step].dotMove,move.type);
    assert.ok(PuzzleMotion.pose(r,step,0)===a && PuzzleMotion.pose(r,step,1)===b);
    const changed=a.map((p,i)=>i).filter(i=>a[i].center.some((x,j)=>!near(x,b[i].center[j])));
    assert.equal(changed.length,2);
    const top=Math.max(...a.map(p=>p.center[2]+p.size[2]/2));
    for (const t of [.2,.3,.4,.5,.6,.7,.8]) {
      const frame=PuzzleMotion.pose(r,step,t);
      for (const [i,p] of frame.entries()) {
        assert.ok(p.v===a[i].v && p.f===a[i].f && p.center.every(Number.isFinite));
        if (!changed.includes(i)) {
          assert.deepEqual(p.center,a[i].center);
          assert.equal(p.rotate,a[i].rotate);
          continue;
        }
        const between=q=>!near(q.center[0],p.center[0]) || !near(q.center[1],p.center[1]);
        const moving=between(a[i]) && between(b[i]);
        if (t===.5) assert.ok(moving);
        if (move.type==="swap" && p.name!=="Center") assert.ok(near(bottom(p),2.4));
        else if (moving) assert.ok(bottom(p)>top,"Moving tile intersects posts");
      }
    }
    board=PuzzleDot.apply(board,n,move);
    assert.equal(seated(b,n,pitch),board);
  }
  assert.equal(board,goal);
}

function build(n,mode,level,seed) {
  const r=PuzzleLab.generate("breakwater",level,1,seed,{mode,board:n+" × "+n},"name","posts");
  assert.equal(r.recipe.params.mode,mode);
  assert.equal(r.layout.n,n);
  assert.equal(r.parts.length,(n*n-1)/2+2);
  assert.ok(!r.parts.some(p=>/puck/i.test(p.name)));
  const bag=scatter(r.plate,seed);
  assert.deepEqual(recover(bag,r.diagrams),[r.layout.start,r.layout.goal]);
  if (n===5) {
    assert.throws(()=>recover(bag.slice(1),r.diagrams));
    assert.throws(()=>recover(bag,[r.diagrams[0].replace(".","A")]));
  }
  return r;
}

for (const n of [5,7,9,11,13]) {
  const fixed=build(n,"Fixed dot",1,33);
  const hardware=Buffer.from(G.stl(fixed.plate));
  assert.equal(fixed.layout.start.indexOf("."),(n*n-1)/2);
  assert.equal(fixed.layout.goal.indexOf("."),(n*n-1)/2);
  for (let level=0;level<=3;level++) {
    const r=build(n,"Moving dot",level,101+level);
    assert.ok(hardware.equals(Buffer.from(G.stl(r.plate))),
      "Changing mode, level or seed changed the printed kit");
    assert.deepEqual(r.difficulty,{value:r.path.length,unit:"moves",metric:"Shortest solution"});
    assert.equal(r.levelCounts[level],r.path.length);
    assert.equal(new Set(r.levelCounts).size,4);
    verifyRoute(r.layout,r.path);
    checkMotion(r);
  }

  const k=(n-1)/2, max=n===5?12:k*k+2*k;
  for (const d of [1,max]) {
    const q=PuzzleDot.challenge(n,1,200+d,d,d);
    assert.equal(q.path.length,d);
    verifyRoute({n,start:q.start,goal:q.goal},q.path);
    if (n===5 && d===max) {
      const component=bfs(q.goal,n);
      assert.equal(component.size,1730);
      for (const board of component.keys()) {
        const legal=PuzzleDot.frame(board,n).legal, expected=neighbors(board,n);
        assert.equal(legal.length,expected.size);
        assert.deepEqual(new Set(legal.map(m=>PuzzleDot.apply(board,n,m))),new Set(expected.keys()));
      }
    }
  }
}
assert.deepEqual(kinds,new Set(["flip","swap"]));
console.log("Breakwater Posts passed shortest paths, replay, lift clearances and shuffled fixed/moving kit recovery.");
