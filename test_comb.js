// node test_comb.js — recover a scrambled Crossgrain kit from binary STL,
// then check the finite claims in research/puzzles/comb_puzzle.md from measured teeth.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","core","lettering","engrave","labels","three-mf","comb"])
  require("./docs/"+name+".js");
const G=PuzzleGeometry, names="ABCDEFGHI";
function near(actual,expected,tol=.002) {
  assert.ok(Math.abs(actual-expected)<tol,actual+" differs from "+expected);
}

// Drop the part names, colors, scale and all placement data. Give each printed
// solid a new pose after serialization, including a mix of face-up and face-down.
function scatter(plate) {
  const bag=plate.map((p,i)=>{
    const bytes=new DataView(G.stl([p])), ids=new Map(), v=[], f=[];
    const n=bytes.getUint32(80,true), angle=1.493*(i+1);
    assert.equal(bytes.byteLength,84+50*n);
    for (let j=0;j<n;j++) {
      f.push([0,1,2].map(k=>{
        const offset=84+50*j+12+12*k;
        const [x,y,z]=[0,4,8].map(m=>bytes.getFloat32(offset+m,true));
        const key=[x,y,z].join();
        if (!ids.has(key)) {
          ids.set(key,v.length);
          const a=Math.cos(angle),b=Math.sin(angle),flip=i%2?-1:1;
          v.push([x*a-y*b*flip,x*b+y*a*flip,z*flip]);
        }
        return ids.get(key);
      }));
    }
    G.check({v,f});
    return {v,f};
  });
  const rand=PuzzleLab.random(524);
  for (let i=bag.length-1;i>0;i--) {
    const j=rand(i+1);
    [bag[i],bag[j]]=[bag[j],bag[i]];
  }
  return bag;
}

// Intersect the triangles with a horizontal plane. Each edge that crosses the
// plane contributes one vertex, shared between two neighboring triangles.
function slice({v,f},z) {
  const links=new Map();
  for (const face of f) {
    const ends=[];
    face.forEach((i,k)=>{
      const j=face[(k+1)%3], a=v[i], b=v[j];
      if ((a[2]>z)===(b[2]>z)) return;
      const t=(z-a[2])/(b[2]-a[2]), id=Math.min(i,j)*v.length+Math.max(i,j);
      if (!links.has(id)) links.set(id,{p:a.map((x,d)=>x+t*(b[d]-x)),neighbors:[]});
      ends.push(id);
    });
    if (ends.length) ends.forEach((id,i)=>links.get(id).neighbors.push(ends[1-i]));
  }
  const loops=[];
  while (links.size) {
    let id=links.keys().next().value;
    const loop=[];
    while (id!==undefined) {
      const {p,neighbors}=links.get(id);
      assert.equal(neighbors.length,2);
      loop.push(p); links.delete(id);
      id=neighbors.find(j=>links.has(j));
    }
    loops.push(loop);
  }
  return loops;
}
const dist=([a,b],[c,d])=>Math.hypot(a-c,b-d);
function circle(loop) {
  const {lo,hi}=G.bounds(loop);
  const center=lo.map((x,i)=>(x+hi[i])/2);
  const radius=Math.max(...loop.map(p=>dist(p,center)));
  return {center,radius};
}

// The large post belongs at the top left. Its diagonal to the small one fixes
// both axes for the face we are currently viewing, even after a tumble.
function basis(big,small) {
  const [x,y]=G.sub(small.center,big.center), scale=Math.hypot(x,y)/Math.sqrt(800);
  const a=(x-y)/(40*scale), b=(x+y)/(40*scale);
  const center=big.center.map((t,i)=>(t+small.center[i])/2);
  function local(p) {
    const [u,v]=G.sub(p,center);
    return [(a*u+b*v)/scale,(b*u-a*v)/scale]; // right, down
  }
  return {center,local,scale};
}
function baseInfo(base) {
  const {lo,size}=G.bounds(base.v);
  const pins=slice(base,lo[2]+.87*size[2]).map(circle).sort((a,b)=>b.radius-a.radius);
  assert.equal(pins.length,18);
  const big=pins.slice(0,9), small=pins.slice(9);
  const pairs=big.map(pin=>{
    const d=hole=>dist(pin.center,hole.center);
    const [a,b]=small.slice().sort((x,y)=>d(x)-d(y));
    assert.ok(d(b)-d(a)>4,"a tile could straddle different sites");
    return basis(pin,a);
  });
  const {local,scale}=pairs[0], centers=pairs.map(pair=>local(pair.center));
  const cells=new Set(), corner=[0,1].map(i=>Math.min(...centers.map(p=>p[i])));
  for (const p of centers) {
    const grid=[(p[0]-corner[0])/46.8,(p[1]-corner[1])/49.2];
    grid.forEach(x=>{ near(x,Math.round(x)); assert.ok(x>-.01 && x<2.01); });
    cells.add(grid.map(Math.round).join());
  }
  assert.equal(cells.size,9);
  big.forEach(p=>near(p.radius,3*scale));
  small.forEach(p=>near(p.radius,2*scale));
  return scale;
}
function crossings(loops,y) {
  const xs=[];
  for (const loop of loops) loop.forEach(([a,b],i)=>{
    const [c,d]=loop[(i+1)%loop.length];
    if ((b>y)!==(d>y)) xs.push(a+(c-a)*(y-b)/(d-b));
  });
  return xs;
}
function readTile(mesh,scale,gap) {
  const {lo,hi}=G.bounds(mesh.v);
  const rings=slice(mesh,(lo[2]+hi[2])/2);
  assert.equal(rings.length,3);
  const [edge,big,small]=rings.map(loop=>({...circle(loop),loop})).sort((a,b)=>b.radius-a.radius);
  near(big.radius*2,6*scale+gap); near(small.radius*2,4*scale+gap);
  const pose=basis(big,small);
  near(pose.scale,scale);
  const outer=edge.loop.map(pose.local), swapped=outer.map(([x,y])=>[y,x]);
  const sides=[[],[],[],[]];
  for (let lane=-10;lane<=10;lane+=4) {
    function reach(offset) {
      const x=crossings([outer],lane+offset),y=crossings([swapped],lane+offset);
      return [-Math.min(...y),Math.max(...x),Math.max(...y),-Math.min(...x)];
    }
    const lengths=reach(0);
    for (const d of [-1,1]) {
      reach(1.28*d).forEach((x,i)=>near(x,lengths[i]));
      reach(1.32*d).forEach(x=>near(x,18));
    }
    lengths.forEach((t,i)=>{
      const digit=Math.round((t-18)/2.4);
      assert.ok(digit>=1 && digit<=3);
      near(t,18+digit*2.4); sides[i].push(digit);
    });
  }
  // Read the recessed glyph at the centre of each physical face. Viewing
  // the reverse with both pins aligned exchanges X and Y, without a lane reversal.
  const back=sides[0][0]===1;
  function glyph(reverse) {
    const cut=slice(mesh,reverse?lo[2]+.3:hi[2]-.3);
    const paths=cut.map(loop=>loop.map(p=>reverse?pose.local(p).reverse():pose.local(p)));
    const ink=(x,y)=>crossings(paths,y+.08).filter(t=>t>x+.08).length%2===0;
    const underlined=back!==reverse;
    assert.equal(ink(0,4.5),underlined);
    const matches=Array.from(names).filter(letter=>{
      const rows=PuzzleLettering.raster(letter);
      return rows.every((s,y)=>Array.from(s.padStart((5+s.length)/2,".").padEnd(5,"."))
        .every((c,x)=>ink(x-2,y-3-(underlined?1.5:0))===(c==="#")));
    });
    assert.equal(matches.length,1,"unreadable tile identifier");
    return matches[0];
  }
  const letter=glyph(false);
  assert.equal(glyph(true),letter);
  return [letter,back?sides.reverse():sides];
}

function fits(a,b,axis,limit) {
  return a[axis].every((d,j)=>d+b[(axis+2)%4][j]<=limit);
}
function count(tiles,x=4,y=5,both=true) {
  const cards=Object.entries(tiles).flatMap(([letter,profile])=>both?
    [[letter,profile],[letter.toLowerCase(),profile.slice().reverse()]]:[[letter,profile]]);
  const levels=Array(10).fill(0), solved=[], board=[];
  function visit(i,used) {
    levels[i]++;
    if (i===9) { solved.push(board.map(([letter])=>letter).join(""));return; }
    for (const card of cards) {
      const bit=1<<names.indexOf(card[0].toUpperCase());
      if (used&bit || (i%3 && !fits(board[i-1][1],card[1],1,x)) ||
          (i>=3 && !fits(board[i-3][1],card[1],2,y))) continue;
      board[i]=card;
      visit(i+1,used|bit);
    }
  }
  visit(0,0);
  return {levels,solved:solved.sort()};
}

const edges=G.range(9).flatMap(i=>[
  ...(i%3===2?[]:[[i,i+1,1]]),...(i>=6?[]:[[i,i+3,2]])
]);
const pairs=word=>edges.map(([a,b])=>[word[a],word[b]].sort().join(""));
const face=(tiles,c)=>tiles[c]||tiles[c.toUpperCase()].slice().reverse();
function transfer(tiles,goal,{layout,walkthrough,recipe}) {
  const board=Array.from(names), free=new Set();
  assert.equal(layout.steps.length,18);
  assert.equal(walkthrough.length,19);
  const {pitch,floor}=recipe.params,s=pitch/36;
  function seated(p,cell,reverse) {
    const world=G.assemble(p);
    near(G.bounds(world.v).lo[2],floor);
    assert.equal(Boolean(p.invert),reverse);
    const holes=slice(world,p.center[2]).map(circle).sort((a,b)=>a.radius-b.radius);
    const x=(cell%3-1)*46.8,y=(1-Math.floor(cell/3))*49.2;
    near(dist(holes[0].center,[(x+10)*s,(y-10)*s]),0);
    near(dist(holes[1].center,[(x-10)*s,(y+10)*s]),0);
  }
  board.forEach((_,i)=>seated(walkthrough[0].parts[i+1],i,false));
  let peak=0;
  layout.steps.forEach(({tile,cell,lift},k)=>{
    assert.ok(names.includes(tile) && cell>=0 && cell<9);
    if (lift) {
      assert.equal(board[cell],tile);
      board[cell]="";free.add(tile);
    } else {
      assert.equal(board[cell],"");
      assert.ok(free.delete(tile));
      board[cell]=tile.toLowerCase();
      seated(walkthrough[k+1].parts[names.indexOf(tile)+1],cell,true);
    }
    peak=Math.max(peak,free.size);
    for (const [a,b,axis] of edges) if (board[a] && board[b])
      assert.ok(fits(face(tiles,board[a]),face(tiles,board[b]),axis,axis+3));
    // The rendered witness must move exactly the tile requested at this step.
    const changed=walkthrough[k].parts.flatMap((p,j)=>
      p.center.some((x,d)=>x!==walkthrough[k+1].parts[j].center[d])?[j]:[]);
    assert.deepEqual(changed,[names.indexOf(tile)+1]);
  });
  assert.equal(peak,4);
  assert.equal(board.join(""),goal.toLowerCase());
}

function verify(result) {
  const {plate,recipe,layout}=result;
  const bag=scatter(plate);
  assert.equal(bag.length,10);
  // Two through-bores give each tile Euler characteristic -2, versus +2
  // for the post base. This identification needs no privileged bag order.
  const base=bag.find(p=>p.v.length-p.f.length/2===2);
  const scale=baseInfo(base);
  near(36*scale,recipe.params.pitch);
  const tiles=Object.fromEntries(bag.filter(m=>m!==base).map(m=>readTile(m,scale,recipe.params.gap)));
  assert.equal(Object.keys(tiles).sort().join(""),names);
  const profiles=Array.from(names,c=>tiles[c].map(s=>s.join("")));
  assert.deepEqual(profiles,layout.profiles);
  const {levels,solved}=count(tiles);
  const goal=solved[1].toUpperCase();
  assert.deepEqual(solved,[names,goal.toLowerCase()]);
  assert.deepEqual([names,goal],layout.solutions);
  for (let i=0;i<9;i++) assert.notEqual(names[i],goal[i]);
  assert.ok(!pairs(names).some(pair=>pairs(goal).includes(pair)));
  // A mixed-face contact always fails, even across a loose gap. Immediately
  // before placing the second flipped tile, its site and all neighbors
  // outside the pair must be empty, regardless of any temporary placements.
  for (const a of names) for (const b of names) if (a!==b) {
    for (const d of [1,2]) {
      assert.ok(!fits(tiles[a],face(tiles,b.toLowerCase()),d,5));
      assert.ok(!fits(face(tiles,a.toLowerCase()),tiles[b],d,5));
    }
    const cells=[names.indexOf(a),names.indexOf(b)], boundary=new Set();
    for (const [u,v] of edges) if (cells.includes(u)!==cells.includes(v))
      boundary.add(cells.includes(u)?v:u);
    assert.ok(boundary.size>=3);
  }
  // Push two wrong neighbors as far apart as their bores allow, including the
  // turn two offset bores permit. They must still collide, with room for 0.1 mm
  // of print error on each tile. See the planar errors in comb_puzzle.md.
  const tip=11.3, reach=Math.SQRT1_2*tip/(20*Math.SQRT2);
  const give=recipe.params.gap/2*(Math.hypot(.5+reach,reach)+Math.hypot(.5-reach,reach));
  assert.ok(2*give+.2<1.2*scale,"bore play could admit a wrong fit");
  transfer(tiles,goal,result);
  const archive=Buffer.from(puzzle3mf(plate));
  assert.equal(archive.toString().match(/<object /g).length,10);
  if (recipe.seed===42) {
    assert.equal(goal,"BIDHACFGE");
    assert.deepEqual(levels,[1,18,63,175,735,865,590,1104,227,2]);
    function partners(axis,limit) {
      return Array.from(names,a=>Array.from(names)
        .filter(b=>a!==b && fits(tiles[a],tiles[b],axis,limit)).length)
        .reduce((a,b)=>a+b);
    }
    assert.deepEqual([partners(1,4),partners(2,4),partners(1,5),partners(2,5)],[33,30,46,48]);
    assert.equal(count(tiles,4,4).solved.length,0);
    assert.equal(count(tiles,5,5).solved.length,640);
    assert.equal(count(tiles,4,Infinity,false).solved.length,144);
  }
  return goal;
}
const goals=new Set([
  verify(PuzzleLab.generate("comb",1,1,42)),
  verify(PuzzleLab.generate("comb",0,0,100,{pitch:30,gap:.15,floor:2.4},"specs")),
  verify(PuzzleLab.generate("comb",2,2,883,{pitch:48,gap:.6,floor:4})),
  verify(PuzzleLab.generate("comb",3,1,101,{pitch:37},"none")),
  verify(PuzzleLab.generate("comb",1,0,7,{pitch:30,gap:.6,floor:4},"none")),
  // Links saved before the allowance grew still carry 0.20 mm.
  verify(PuzzleLab.generate("comb",1,1,42,{pitch:36,gap:.2,floor:3}))
]);
assert.equal(goals.size,4);
console.log("Crossgrain recovered from shuffled STL parts, both fits and four-lift transfer verified.");
