// Run node test_reset.js from the repository root. All meshes stay in memory.
"use strict";
const assert=require("node:assert/strict");
const html=require("node:fs").readFileSync("./docs/index.html","utf8");
for (const [,file] of html.matchAll(/<script[^>]+src="([\w-]+\.js)"/g)) {
  if (file==="viewer.js") break;
  if (file!=="player.js") require("./docs/"+file);
}
const G=PuzzleGeometry;
const near=(a,b)=>Math.abs(a-b)<0.00004; // float32 at the largest plate coordinate
const same=(a,b)=>a.every((x,i)=>near(x,b[i]));
const world=p=>G.assemble({...p,v:p.v.map(q=>G.sub(q,p.origin))});
const pose=p=>[p.name,p.center,p.rotate,p.invert];

// Read the actual side walls between the sliding surface and the bottom
// of a cut. Compare every millimetre position, including the direction of Y,
// with the raster. The attached rear panel moves the tray's bounding centre.
function checkCut(tray,floor,rows,pitch) {
  const spans=new Set(), half=rows.length/2;
  const key=(x,y,vertical)=>2*(y*(rows.length+1)+x)+Number(vertical);
  for (let y=0;y<rows.length;y++) for (let x=0;x<rows.length;x++) {
    if (rows[y][x]!=="#") continue;
    for (const d of [-1,1]) {
      if (rows[y][x+d]!=="#") spans.add(key(x+(d>0),y,true));
      if (rows[y+d]?.[x]!=="#") spans.add(key(x,y+(d>0),false));
    }
  }
  assert.ok(spans.size);
  function grid(t) {
    const i=Math.round(half+t/pitch);
    assert.ok(near(t,(i-half)*pitch),"Cut shifted off its physical grid");
    return i;
  }
  for (const face of tray.f) {
    const pts=face.map(i=>tray.v[i]);
    const top=pts.filter(p=>near(p[2],floor));
    if (top.length!==2 || !pts.some(p=>near(p[2],floor-0.4))) continue;
    const [[x,y],[u,v]]=top.map(([a,b])=>[grid(a),grid(-b)]);
    assert.ok((x===u)!==(y===v));
    for (let t=0;t<Math.abs(x-u)+Math.abs(y-v);t++)
      assert.ok(spans.delete(key(Math.min(x,u)+(x===u?0:t),Math.min(y,v)+(y===v?0:t),x===u)),
        "Unexpected or duplicate recess wall");
  }
  assert.equal(spans.size,0,"Missing reset outlines");
}

// Determine the occupant of each cell from the printed pieces' bottom faces,
// independent of the grid decoder in reset.js. Every outline belongs to one
// part and runs just inside all its exposed edges. The remaining contour is
// the grip, key or center symbol. Research Ferry must leave the rest blank.
function checkAlignment(result,rows,pitch) {
  const {recipe:{family,params},layout,plate}=result;
  const n=layout.n||layout.side||5, p=params.pitch, floor=params.floor||2.4;
  const occupants=Array(n*n).fill(0);
  const pieces=plate.slice(1).filter(part=>!part.name.endsWith("puck"));
  pieces.map(world).forEach(({f,v},i)=>{
    const bottom=f.filter(t=>t.every(j=>near(v[j][2],floor))).map(t=>t.map(j=>v[j]));
    assert.ok(bottom.length);
    for (let j=0;j<n*n;j++) {
      const x=(j%n+0.5-n/2)*p, y=(n/2-0.5-Math.floor(j/n))*p;
      if (bottom.some(face=>face.every(([a,b],k)=>{
        const [c,d]=face[(k+1)%3];
        return (x-a)*(d-b)-(y-b)*(c-a)>=-0.0001;
      }))) {
        assert.equal(occupants[j],0);
        occupants[j]=i+1;
      }
    }
    assert.ok(occupants.includes(i+1));
  });
  const keyOnly=family==="ferry" && params.kit!=="Generated";
  const marker=family==="breakwater"?occupants[(n*n-1)/2]:1;
  const unit=Math.round(p/pitch), pad=(n*unit-rows.length)/2;
  assert.equal(pad,2);
  const marked=rows.map(s=>Array.from(s,c=>c==="#")), counts=new Map();
  const owner=(x,y)=>occupants[Math.floor((x+pad)/unit)+n*Math.floor((y+pad)/unit)];
  for (let y=0;y<rows.length;y++) for (let x=0;x<rows.length;x++) {
    if (!marked[y][x]) continue;
    const id=owner(x,y), queue=[[x,y]];
    assert.ok(id,"Reset mark in an empty lane");
    marked[y][x]=false;
    for (const [a,b] of queue) {
      assert.equal(owner(a,b),id,"An outline crosses pieces");
      for (const [u,v] of [[a-1,b],[a+1,b],[a,b-1],[a,b+1]]) if (marked[v]?.[u]) {
        marked[v][u]=false;
        queue.push([u,v]);
      }
    }
    counts.set(id,(counts.get(id)||0)+1);
  }
  for (let id=1;id<=pieces.length;id++)
    assert.equal(counts.get(id)||0,id===marker?2:keyOnly?0:1);
  occupants.forEach((id,j)=>{
    if (!id || (keyOnly && id!==marker)) return;
    const x=j%n, y=Math.floor(j/n), mid=unit/2-pad;
    for (const [dx,dy] of [[1,0],[0,1],[-1,0],[0,-1]]) {
      if (x+dx>=0 && x+dx<n && occupants[j+dx+n*dy]===id) continue;
      const a=x*unit+mid+dx*(mid-(dx>0)), b=y*unit+mid+dy*(mid-(dy>0));
      assert.equal(rows[b][a],"#","Missing piece boundary");
    }
  });
}

function checkNotches(r) {
  const {pitch:p,floor,side}=r.recipe.params, half=side*p/2;
  const tray=world(r.plate[0]), a=world(r.plate[1]), top=tray.size[2];
  const grip=G.bounds(a.v.filter(v=>near(v[2],a.size[2]+floor)));
  const [x,y]=grip.lo.map((v,i)=>(v+grip.hi[i])/2);
  const end=r.walkthrough.at(-1).parts[1];
  assert.ok(same([x,y],a.center) && same([half-p,y],end.center));
  const bottoms=tray.v.filter(v=>v[2]>floor+0.1 && v[2]<top-0.1);
  assert.equal(bottoms.length,10);
  // Both ends and shoulders of each V must span the full 2.6 mm rim.
  function notch(a,b,dx,dy,depth) {
    assert.ok(bottoms.some(v=>same(v,[a,b,top-depth])));
    for (const sign of [-1,1])
      assert.ok(tray.v.some(v=>same(v,[a+sign*dx,b+sign*dy,top])));
  }
  for (const edge of [half,half+2.6]) {
    notch(-edge,y,0,2.6,1.4);
    notch(x,edge,2.6,0,1.4);
    for (const step of [-1,0,1]) notch(edge,y+step*p*0.28,0,1.2,1.2);
  }
}

const cases=[
  ["sliders",{side:4,count:4,long:0,pitch:12,floor:1.6,depth:5}],
  ["sliders",{side:9,count:16,long:4,four:3,pitch:26,floor:4,depth:14}],
  ["breakwater",{board:"Turn the Tide",pitch:14}],
  ["breakwater",{board:"13 × 13",pitch:28}],
  ...["Ferry","Bend","Beam"].map(kit=>["ferry",{kit,pitch:18.5}]),
  ["ferry",{kit:"Generated",count:6,side:4,pitch:12,floor:1.6}],
  ["ferry",{kit:"Generated",count:10,side:7,pitch:30,floor:4}]
];
for (const [i,[family,params]] of cases.entries()) {
  const make=mark=>PuzzleLab.generate(family,1,1,42,params,mark);
  const plain=make("none"), r=make(i%2?"specs":"name");
  assert.deepEqual(r.layout,plain.layout);
  assert.deepEqual(r.path,plain.path);
  assert.equal(r.walkthrough.length,plain.walkthrough.length);
  r.walkthrough.forEach(({parts},j)=>{
    assert.equal(parts[0],r.parts[0]);
    assert.deepEqual(parts.slice(1).map(pose),plain.walkthrough[j].parts.slice(1).map(pose));
  });
  const floor=params.floor||2.4;
  const extra=r.parts[0].size[1]-plain.parts[0].size[1];
  assert.ok(family==="sliders"?extra===0:extra>0);
  assert.ok(near(r.parts[0].center[1],extra/2));
  assert.ok(!world(plain.plate[0]).v.some(v=>near(v[2],floor-0.4)));
  const {rows,pitch}=PuzzleReset.floor(r,r.recipe);
  assert.ok(pitch>=0.5 && pitch<=0.7);
  checkCut(world(r.plate[0]),floor,rows,pitch);
  checkAlignment(r,rows,pitch);
  if (family==="sliders") checkNotches(r);
}
console.log("Tray setup cuts, orientation, piece coverage, grip and goal notches, and walkthrough poses passed.");
