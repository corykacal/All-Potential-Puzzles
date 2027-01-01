// Run node test_toggles.js. All geometry and exports stay in memory.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","lettering","engrave","labels","core","three-mf","toggles"])
  require("./docs/"+name+".js");
const G=PuzzleGeometry, engine=PuzzleLab.engines.toggles;
const near=(a,b)=>Math.abs(a-b)<.001;
const all=G.range(64), bits=G.range(6);
const bank=(s,i)=>bits.slice(0,3).filter(j=>s&(1<<(3*i+j))).length;
function allowed(s,rule) {
  const a=bank(s,0),b=bank(s,1);
  if (rule==="Shell") return a+b>=1 && a+b<=5;
  return a+b>0 && (rule==="Open" || !a || !b || a+b===2);
}

// The endpoints disagree on every bit, so a shortest path needs at least
// six moves. Test every permutation of those six moves independently.
function orders(rule) {
  const found=new Set();
  function visit(s,path) {
    if (!allowed(s,rule)) return;
    if (s===56) { found.add(path); return; }
    for (const i of bits) if (!path.includes(i)) visit(s^(1<<i),path+i);
  }
  visit(7,"");
  return found;
}
function checkPath({states,count,path},solutions) {
  assert.equal(count,solutions.size);
  assert.ok(solutions.has(path.join("")));
  const expected=[7];
  for (const i of path) expected.push(expected.at(-1)^(1<<i));
  assert.deepEqual(states,expected);
}
function plane({v,f},z) {
  return f.filter(t=>t.every(i=>near(v[i][2],z))).map(t=>t.map(i=>v[i]));
}
const cross=([x,y],[a,b],[u,v])=>(a-x)*(v-y)-(b-y)*(u-x);
function covers(triangles,p) {
  return triangles.some(([a,b,c])=>{
    const signs=[cross(a,b,p),cross(b,c,p),cross(c,a,p)];
    return Math.max(...signs)<.0001 || Math.min(...signs)>-.0001;
  });
}

// Re-read the stored 3MF meshes. Require every triangle to agree with the
// binary STL. Discard names, colors, positions, ordering and assembly data.
function inventory(plate) {
  const model=Buffer.from(puzzle3mf(plate)).toString("utf8");
  const points=(text,re)=>Array.from(text.matchAll(re),m=>m.slice(1).map(Number));
  const bag=Array.from(model.matchAll(/<mesh>(.*?)<\/mesh>/gs),([,text])=>({
    v:points(text,/<vertex x="([^"]+)" y="([^"]+)" z="([^"]+)"\/>/g),
    f:points(text,/<triangle v1="(\d+)" v2="(\d+)" v3="(\d+)"\/>/g)
  }));
  assert.equal(bag.length,plate.length);
  assert.deepEqual(G.stl(bag),G.stl(plate));
  const bounds=bag.map(p=>G.bounds(p.v));
  bag.forEach((p,i)=>{
    G.check(p);
    const {lo,size}=bounds[i];
    assert.equal(lo[2],0);
    for (const q of bounds.slice(0,i)) assert.ok([0,1].some(k=>
      q.hi[k]<lo[k] || bounds[i].hi[k]<q.lo[k]),"Overlapping plate parts");
    p.v=p.v.map(v=>G.sub(v,lo));
    p.size=size;
  });
  const rand=PuzzleLab.random(578);
  for (let i=bag.length-1;i>0;i--) {
    const j=rand(i+1);
    [bag[i],bag[j]]=[bag[j],bag[i]];
  }
  return bag;
}

// A centered insert clears a through-hole iff its square footprint misses
// every projected triangle. Use the box and triangle separating axes.
function clear({v,f},x,y,width) {
  const r=width/2;
  return f.every(t=>{
    const a=t.map(i=>v[i]);
    if (a.every(p=>p[0]<x-r) || a.every(p=>p[0]>x+r) ||
        a.every(p=>p[1]<y-r) || a.every(p=>p[1]>y+r)) return true;
    return a.some(([u,w],i)=>{
      const [s,h]=a[(i+1)%3], dx=w-h, dy=s-u;
      const d=(u-x)*dx+(w-y)*dy;
      const [b,c]=a[(i+2)%3], e=(b-x)*dx+(c-y)*dy;
      const reach=r*(Math.abs(dx)+Math.abs(dy));
      return Math.min(d,e)>reach || Math.max(d,e)<-reach;
    });
  });
}

// The six post holes identify the center-facing edge of a gauge. Decode
// the five lanes from the actual openings. 1=off, 2=on, 3=either.
function gaugeCode(bar,p) {
  const [w,d,h]=bar.size;
  assert.ok(near(w,5.4*p) && near(d,1.32*p) && near(h,3.2));
  const orientations=[1,-1].filter(sign=>bits.every(i=>
    clear(bar,w/2+(i-2.5)*p,d/2+sign*.16*p,.16*p+.5)));
  assert.equal(orientations.length,1);
  const face=plane(bar,0);
  const pattern=G.range(5).map(i=>{
    const x=w/2+(i-2)*p;
    let code=0;
    for (const dir of [1,-1]) {
      const y=d/2+dir*orientations[0]*.32*p;
      if (covers(face,[x,y])) continue;
      assert.ok(clear(bar,x,y,.32*p+1),"The peg must pass through the entire gauge");
      code+=dir===1?1:2;
    }
    return code;
  }).join("");
  const label={"11111":"ZERO","11211":"ONE","33233":"ANY"}[pattern];
  const upright=orientations[0]<0?turn(bar,2):bar;
  assert.ok(label && says(plane(upright,h-.5),label,.44,w/2,d/2),"Gauge marking and cutouts disagree");
  return pattern;
}

function checkGauges(bars,p) {
  const codes=bars.map(b=>gaugeCode(b,p)).sort();
  assert.deepEqual(codes,["11111","11211","11211","33233"]);
  const [zero,one,other,any]=codes;
  function fits(gauge,mask) {
    // Each offset places both locating posts in holes one pitch apart
    // from the previous setting. Check all three occupied lanes.
    return [0,1,2].some(offset=>[0,1,2].every(i=>
      gauge[offset+i]&(mask&(1<<i)?2:1)));
  }
  for (const s of all) {
    const a=s&7, b=s>>3;
    assert.equal(fits(any,a)||fits(any,b),allowed(s,"Open"));
    assert.equal((fits(any,a)||fits(any,b)) && s!==63,allowed(s,"Shell"));
    const accepted=(fits(any,a)&&fits(zero,b)) || (fits(zero,a)&&fits(any,b)) ||
      (fits(one,a)&&fits(other,b));
    assert.equal(accepted,allowed(s,"Restricted"),"Gauge verdict for "+s);
  }
}

// Tumble with quarter turns and face reversals. Normalize the local frame
// from the bounding box, never from an assembly transform in the recipe.
function turn(part,quarter=1,flip=false) {
  const v=part.v.map(([x,y,z])=>{
    if (flip) { y=-y; z=-z; }
    for (let j=0;j<quarter;j++) [x,y]=[-y,x];
    return [x,y,z];
  });
  const {lo,size}=G.bounds(v);
  return {v:v.map(p=>G.sub(p,lo)),f:part.f,size};
}

// Compare every ink AND background pixel to the recessed triangles.
function says(ink,text,pitch,cx,cy) {
  return PuzzleLettering.raster(text).every((row,y)=>Array.from(row).every((c,x)=>
    covers(ink,[cx+(x+.47-row.length/2)*pitch,cy+(3.03-y)*pitch])===(c==="#")));
}
function recover(plate,tumble=0) {
  const bag=inventory(plate).map((a,i)=>turn(a,(i+tumble)%4,(i+tumble)%8>=4));
  const board=bag.find(a=>near(a.size[0],a.size[1]));
  const p=board.size[0]/4;
  const boards=[];
  for (const flip of [true,false]) for (const quarter of [0,1,2,3]) {
    const b=turn(board,quarter,flip);
    const notches=y=>b.v.filter(q=>near(q[1],y) && near(q[2],4.6)).length;
    if (notches(4*p)===1 && notches(0)===3) boards.push(b);
  }
  assert.equal(boards.length,1,"Find the starting bank from the rim notches");
  const b=boards[0], floor=plane(b,3), posts=plane(b,11.8);
  for (const x of [.5,3.5]) for (const y of [.99,3.01]) {
    const pin=G.bounds(posts.flat().filter(([u,v])=>Math.hypot(x*p-u,y*p-v)<.2*p));
    assert.ok(covers(posts,[x*p,y*p]) && near(pin.size[0],.16*p) && near(pin.size[1],.16*p));
  }
  const seats=[];
  let gap;
  for (const y of [2.85,1.15]) for (const x of [1,2,3]) {
    const well=G.bounds(floor.flat().filter(([u,v])=>Math.abs(u-x*p)<.5*p && Math.abs(v-y*p)<.8*p));
    gap??=well.size[0]-.72*p;
    assert.ok(near(well.size[0],.72*p+gap) && near(well.size[1],1.26*p+gap));
    seats.push(well.lo[1]+well.size[1]/2-2*p);
    assert.ok(.42*p-well.size[0]/2>.79,"Thin wall between a pocket and a locating post");
  }

  const tiles=[],bars=[];
  for (let a of bag) if (a!==board) {
    if (Math.max(...a.size)>4*p) {
      if (a.size[1]>a.size[0]) a=turn(a);
      if (!plane(a,2.7).length) a=turn(a,0,true);
      bars.push(a);
    } else {
      if (a.size[0]>a.size[1]) a=turn(a);
      if (G.bounds(plane(a,0).flat()).size[0]<.6*p) a=turn(a,0,true);
      tiles.push(a);
    }
  }
  assert.equal(tiles.length,6);
  if (plate.length===11) checkGauges(bars,p);
  else assert.equal(bars.length,0);
  // Point every peg toward the three-notch edge. Any loose tile can
  // occupy any well, so simply take them in the shuffled order.
  for (const [i,tile] of tiles.entries()) {
    const [w,d,h]=tile.size;
    assert.ok(near(w,.72*p) && near(d,1.26*p) && near(h,11));
    const head=G.bounds(plane(tile,h).flat());
    assert.ok(near(head.size[0],.32*p-1) && near(head.size[1],.32*p-1));
    const stem=G.bounds(tile.v.filter(q=>q[2]>5));
    assert.ok(near(stem.size[0],.32*p) && near(stem.size[1],.32*p));
    assert.ok(near(head.lo[0]+head.size[0]/2,w/2));
    const toward=head.lo[1]+head.size[1]/2-d/2;
    assert.ok(near(Math.abs(toward),.32*p));
    if (toward>0) tiles[i]=turn(tile,2);
    for (const x of [1,2,3]) for (const y of [1.15,2.85])
      for (const [u,v] of plane(tile,0).flat())
        assert.ok(covers(floor,[x*p+u-w/2,y*p+v-d/2]),"Tile foot misses the well");
  }
  // Read each peg from its cap after every physical half-turn. A player
  // sees victory when all six point away, independently of the bit mask.
  function read() {
    let state=0;
    const offsets=tiles.map((tile,i)=>{
      const cap=G.bounds(plane(tile,tile.size[2]).flat());
      const dy=cap.lo[1]+cap.size[1]/2-tile.size[1]/2;
      if (Math.abs(seats[i]+dy)<Math.abs(seats[i])) state|=1<<i;
      return dy;
    });
    return {state,start:offsets.every(d=>d<0),win:offsets.every(d=>d>0)};
  }
  assert.deepEqual(read(),{state:7,start:true,win:false});
  return {p,gap,read,halfTurn(i){tiles[i]=turn(tiles[i],2);}};
}

// Only after reconstructing the tray and six loose tiles do we consult
// the rule, solver path and expected positions. No gauges in this export.
function playSet(result,tumble) {
  const plate=G.plate(result.parts.slice(0,7));
  assert.equal(plate.length,7);
  const kit=recover(plate,tumble);
  const {pitch,gap,rule}=result.recipe.params;
  assert.ok(near(kit.p,pitch) && near(kit.gap,gap));
  function check(step) {
    const {state,start,win}=kit.read();
    assert.equal(state,result.layout.states[step]);
    assert.ok(allowed(state,rule));
    assert.equal(start,step===0);
    assert.equal(win,step===6,"Victory requires all six pegs facing away");
  }
  check(0);
  for (const [i,index] of result.path.entries()) { kit.halfTurn(index); check(i+1); }
  for (let i=5;i>=0;i--) { kit.halfTurn(result.path[i]); check(i); }
}

function replay(result,p,rule) {
  const seen=[], checks=[];
  for (const [i,frame] of result.walkthrough.entries()) {
    const tiles=frame.parts.filter(a=>near(a.size[0],.72*p));
    assert.equal(tiles.length,6);
    const heads=[];
    let mask=0;
    for (const tile of tiles) {
      const [x,y,z]=tile.center;
      assert.ok(near(Math.abs(y),.85*p) && near(z,8.5));
      const index=Math.round(x/p)+1+(y<0?3:0);
      const top=G.bounds(plane(G.assemble(tile),14).flat());
      const [u,w]=top.lo.map((a,k)=>a+top.size[k]/2);
      assert.ok(near(u,x) && near(Math.abs(y-w),.32*p));
      if (Math.abs(w)<Math.abs(y)) mask|=1<<index;
      heads.push([u,w]);
    }
    assert.equal(mask,frame.state);
    if (seen.at(-1)!==mask) seen.push(mask);

    if (frame.check) {
      const bars=frame.parts.filter(a=>near(a.size[0],5.4*p) && near(a.center[2],9.6));
      checks.push(bars.length);
      for (const gauge of bars) {
        const bar=G.assemble(gauge), side=Math.sign(gauge.center[1]);
        assert.ok(near(Math.abs(gauge.center[1]),.85*p));
        for (const [x,y] of heads) assert.ok(clear(bar,x,y,.32*p));
        for (const x of [-1.5,1.5]) assert.ok(clear(bar,x*p,side*1.01*p,.16*p));
      }
    }
    if (!i) continue;
    if (frame.check) {
      const parts=engine.pose(result,i,.5);
      assert.equal(parts.filter(a=>a.center[2]-a.size[2]/2>14).length,1);
      continue;
    }
    // The half-turn happens in the air, clear of seats and adjacent pegs.
    let turned=false;
    for (let t=1;t<16;t++) {
      const moving=engine.pose(result,i,t/16).filter(a=>near(a.size[0],.72*p) && Math.abs(Math.sin(a.rotate))>.001);
      for (const a of moving) {
        assert.ok(a.center[2]-a.size[2]/2>14);
        turned=true;
      }
    }
    assert.ok(turned);
  }
  assert.deepEqual(seen,result.layout.states);
  assert.deepEqual(checks,rule==="Restricted"?[1,2,1,0]:[1,0]);
}

// Classify the orders by swapping neighboring turns, independently of
// which two pegs the Workshop says are on together.
function components(solutions) {
  const unseen=new Set(solutions), groups=[];
  while (unseen.size) {
    const group=[unseen.values().next().value];
    unseen.delete(group[0]);
    for (const word of group) for (let i=1;i<word.length;i++) {
      const swap=word.slice(0,i-1)+word[i]+word[i-1]+word.slice(i+1);
      if (unseen.delete(swap)) group.push(swap);
    }
    groups.push(group.sort().join());
  }
  return groups.sort();
}

let tumble=0; // Exercise all four rotations of the tray on both faces.
for (const [rule,n,count] of [["Open",63,684],["Shell",62,648],["Restricted",23,36]]) {
  const solutions=orders(rule);
  const groups=components(solutions);
  assert.equal(groups.length,rule==="Restricted"?9:1);
  assert.equal(solutions.size,count);
  assert.equal(all.filter(s=>allowed(s,rule)).length,n);
  for (const s of all) assert.equal(engine.legal(s,rule),allowed(s,rule));
  for (const seed of [0,1,42,999999]) checkPath(engine.solve(rule,seed),solutions);
  for (const [pitch,gap,seed] of [[20,.3,0],[20,.8,23],[22,.5,42],[26,.8,999999]]) {
    const result=PuzzleLab.generate("toggles",1,1,seed,{rule,pitch,gap});
    const {layout,path}=result;
    assert.equal(layout.start,7);
    assert.equal(layout.goal,56);
    checkPath({...layout,path},solutions);
    assert.equal(result.plate.length,11);
    const full=recover(result.plate);
    assert.ok(near(full.p,pitch) && near(full.gap,gap));
    playSet(result,tumble++);
    replay(result,pitch,rule);
    const pairs=engine.handoffs(result);
    if (rule!=="Restricted") {
      assert.deepEqual(pairs,[]);
      continue;
    }
    const before=JSON.stringify(result.recipe);
    const byPair=pairs.map((pair,k)=>{
      assert.equal(pair.orders.length,4);
      assert.equal(pair.label,"A"+(1+Math.floor(k/3))+" + B"+(1+k%3));
      return pair.orders.map(order=>{
        const other=engine.previewOrder(result,order);
        checkPath({...other.layout,path:other.path},solutions);
        assert.equal(other.walkthrough[3].state,(1<<Math.floor(k/3))|(8<<(k%3)));
        assert.equal(other.walkthrough[3].parts[0],result.parts[0]);
        assert.ok(other.solution.includes(order.label.split(" ").join(", then ")));
        replay(other,pitch,rule);
        return other.path.join("");
      }).sort().join();
    });
    assert.deepEqual(byPair.sort(),groups);
    assert.equal(JSON.stringify(result.recipe),before);
    assert.throws(()=>engine.previewOrder(result,{path:[0,1,2,3,4,5]}),/Invalid peg/);
  }
  console.log(rule,n+" states,",count+" shortest transfers. Seven-part replay, reset and optional gauge checks passed.");
}
