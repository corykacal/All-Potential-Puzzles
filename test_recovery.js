// node test_recovery.js — can a shuffled, single-colour kit be set up again?
// Inspect the same float32 triangles exported to STL. Sliders also uses the
// challenge grids. No part names, colors, saved poses or solutions.
// This is not an impact or wear test.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","lettering","engrave","labels","core","blocks","dials","fastener","sliders"])
  require("./docs/"+name+".js");
const G=PuzzleGeometry;
function near(x,y) {
  assert.ok(Math.abs(x-y)<.005,x+" differs from "+y);
}
function shuffled(plate) {
  const bag=plate.map(({v,f})=>{
    const {lo}=G.bounds(v);
    return {v:v.map(p=>G.sub(p,lo)),f};
  });
  const random=PuzzleLab.random(7108);
  for (let n=bag.length;n>1;n--) {
    const j=random(n);
    [bag[j],bag[n-1]]=[bag[n-1],bag[j]];
  }
  return bag;
}
const inventory=(...args)=>shuffled(PuzzleLab.generate(...args).plate);

// Use the sheet for the lanes. Only the grip is unique. Equal-length plain
// bars can be exchanged, even when their printed colors or labels differ.
function recoverSliders(bag,[start,goal]) {
  const n=start.split("\n").length;
  const items=bag.map(({v})=>({v,size:G.bounds(v).size}));
  const trays=items.filter(({size:[w,h]})=>Math.abs(w-h)<.01);
  assert.equal(trays.length,1);
  const [{v,size:[w,,z]}]=trays, pitch=(w-5.2)/n;
  const bars=items.filter(item=>item!==trays[0]);
  const depth=Math.min(...bars.map(a=>a.size[2]));
  const heights=bars.filter(a=>a.size[2]>depth+.01);
  assert.equal(heights.length,1);
  near(heights[0].size[2],depth+2);
  const lengths=bars.map(({size:[x,y]})=>{
    const count=1+Math.round(Math.abs(x-y)/pitch);
    near(Math.abs(x-y),(count-1)*pitch);
    assert.ok(count>=2 && count<=4);
    return count;
  });
  const groups=new Map();
  const grid=start.replaceAll("\n","");
  assert.equal(grid.length,n*n);
  for (const [i,ch] of [...grid].entries()) if (ch!==".") {
    if (!groups.has(ch)) groups.set(ch,[]);
    groups.get(ch).push(i);
  }
  assert.deepEqual(lengths.sort(),[...groups.values()].map(g=>g.length).sort());
  for (const cells of groups.values()) {
    const step=cells[1]-cells[0];
    assert.ok(step===n || step===1 && Math.floor(cells[0]/n)===Math.floor(cells.at(-1)/n));
    assert.ok(cells.every((j,i)=>j===cells[0]+i*step));
  }
  // Two wide V cuts intersect at the start grip. Three shallow ones on
  // the right identify the finish on the same row.
  const [a,b]=groups.get("A");
  assert.equal(b,a+1);
  near(heights[0].size[0]-heights[0].size[1],pitch);
  const row=Math.floor(a/n), left=2.6+(a%n+1)*pitch, y=w-2.6-(row+.5)*pitch;
  const dent=(x,y,d)=>v.some(([u,t,h])=>Math.abs(x-u)<.001 &&
    Math.abs(y-t)<.001 && Math.abs(z-d-h)<.001);
  assert.ok(dent(left,w,1.4) && dent(0,y,1.4));
  for (const d of [-.28,0,.28]) assert.ok(dent(w,y+d*pitch,1.2));
  const target=[...goal.replaceAll("\n","")].flatMap((c,i)=>c==="A"?[i]:[]);
  assert.deepEqual(target,[(row+1)*n-2,(row+1)*n-1]);
}

// Read the actual recesses with the underside turned toward the reader.
// Separate text lines at blank bands, then sample seven scanlines per line.
const glyphs=new Map(Array.from("ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789×/.-",
  c=>[PuzzleLettering.raster(c).join("/"),c]));
function readLabel({v,f}) {
  const ink=f.filter(face=>face.every(i=>Math.abs(v[i][2]-.6)<.001))
    .map(face=>face.map(i=>v[i]));
  const bands=[];
  for (const tri of ink) {
    const {lo,hi}=G.bounds(tri);
    bands.push({tri,start:lo[1],end:hi[1]});
  }
  const lines=[];
  for (const {tri,start,end} of bands.sort((a,b)=>a.start-b.start)) {
    if (!lines.length || start>lines.at(-1).end+.001) lines.push({start,end,faces:[]});
    const line=lines.at(-1);
    line.end=Math.max(line.end,end);
    line.faces.push(tri);
  }
  return lines.map(({start,end,faces})=>{
    const pitch=(end-start)/7, {lo,size}=G.bounds(faces.flat());
    assert.ok(pitch>=.439);
    const width=Math.round(size[0]/pitch);
    const rows=G.range(7).map(row=>{
      const y=start+(row+.47)*pitch, cells=Array(width).fill(".");
      for (const tri of faces) {
        const xs=[];
        tri.forEach(([a,b],i)=>{
          const [c,d]=tri[(i+1)%3];
          if ((b>y)!==(d>y)) xs.push(a+(c-a)*(y-b)/(d-b));
        });
        if (xs.length) cells.fill("#",Math.round((Math.min(...xs)-lo[0])/pitch),
          Math.round((Math.max(...xs)-lo[0])/pitch));
      }
      return cells.join("");
    });
    const used=x=>rows.some(row=>row[x]==="#");
    let text="";
    for (let x=0;x<width;) {
      const gap=x;
      while (x<width && !used(x)) x++;
      if (x-gap>1) text+=" ";
      const a=x;
      while (x<width && used(x)) x++;
      const key=rows.map(row=>row.slice(a,x)).join("/");
      assert.ok(glyphs.has(key),"Unreadable glyph "+key);
      text+=glyphs.get(key);
    }
    return text;
  });
}

function recoverBlocks(bag) {
  const stand=bag.find(p=>G.bounds(p.v).size[2]<5);
  const label=readLabel(stand);
  assert.ok(label.includes("SLIDE TO JOIN"));
  const target=label.join("\n").match(/(\d+) PARTS \/ (\d+)×(\d+)×(\d+)/);
  assert.ok(target,"Missing box target");
  const [count,w,h,z]=target.slice(1).map(Number);
  const parts=bag.filter(p=>p!==stand);
  assert.equal(parts.length,count);

  // Successive exposed cube edges are separated by one pitch, including
  // one narrow clearance seam. Measure this on the pieces, then compare
  // with the inside of the fitted recess on the display stand.
  const edges=parts.flatMap(({v})=>[0,1,2].map(d=>[...new Set(v.map(p=>p[d]))].sort((a,b)=>a-b)));
  const axis=edges.find(a=>a.length>=3);
  const pitch=axis[2]-axis[0],gap=axis[2]-axis[1];
  assert.ok(gap>.1 && gap<1.1);
  const recess=G.bounds(stand.v.filter(p=>Math.abs(p[2]-2.6)<.001)).size;
  near(recess[0],w*pitch+.8);
  near(recess[1],h*pitch+.8);

  // Close the print clearance by snapping each surface to cube boundaries.
  // Summing height times signed projected area gives volume in whole cells.
  let total=0;
  for (const {v,f} of parts) {
    const grid=v.map(p=>p.map(x=>{
      const n=Math.round(x/pitch);
      near(Math.min(Math.abs(x-n*pitch),Math.abs(x+gap-n*pitch)),0);
      return n;
    }));
    let cells=0;
    for (const [i,j,k] of f) {
      const [a,b,c]=[grid[i],grid[j],grid[k]];
      cells+=a[2]*G.cross(G.sub(b,a),G.sub(c,a))[2]/2;
    }
    assert.ok(Number.isInteger(cells) && cells>0);
    total+=cells;
  }
  assert.equal(total,w*h*z);
}

// Each extruded disc has two closed boundary loops. Follow the bottom
// edges of its side walls, including the complete slot cut into the rim.
function outlines({v,f}) {
  const links=new Map();
  for (const face of f) {
    const edge=face.filter(i=>v[i][2]===0);
    if (edge.length!==2) continue;
    for (const i of edge) {
      if (!links.has(i)) links.set(i,[]);
      links.get(i).push(edge.find(j=>j!==i));
    }
  }
  const loops=[];
  while (links.size) {
    const loop=[];
    let i=links.keys().next().value;
    while (i!==undefined) {
      loop.push(v[i]);
      const adjacent=links.get(i);
      links.delete(i);
      i=adjacent.find(j=>links.has(j));
    }
    loops.push(loop);
  }
  assert.equal(loops.length,2);
  return loops.sort((a,b)=>G.bounds(a).size[0]-G.bounds(b).size[0]);
}
const radius=([x,y])=>Math.hypot(x,y);
function openAt(loop,x,y) {
  let inside=false;
  loop.forEach(([a,b],i)=>{
    const [c,d]=loop[(i+1)%loop.length];
    if ((b>y)!==(d>y) && x<a+(c-a)*(y-b)/(d-b)) inside=!inside;
  });
  return !inside;
}
function readDisc(mesh,pinRadius,shaftRadius) {
  const [hole,rim]=outlines(mesh);
  const {lo,size}=G.bounds(hole);
  const centre=lo.map((x,i)=>x+size[i]/2);
  assert.ok(hole.every(p=>radius(G.sub(p,centre))>shaftRadius+.1));
  const boundary=rim.map(p=>G.sub(p,centre));

  // The closest points of the outer contour form the closed semicircle.
  // Its widest chord locates the centre of the pin at the start.
  const sorted=boundary.slice().sort((a,b)=>radius(a)-radius(b));
  const end=sorted.slice(0,sorted.findIndex((p,i)=>i && radius(p)-radius(sorted[i-1])>1));
  assert.ok(end.length>=3);
  const [a,b]=end.slice(-2), start=a.map((x,i)=>(x+b[i])/2);
  const reach=radius(start), width=radius(G.sub(a,b))/2;
  assert.ok(width>pinRadius+.1);
  near(reach,20);
  const [sx,sy]=start.map(t=>t/reach);
  const loop=boundary.map(([x,y])=>[x*sy-y*sx,x*sx+y*sy]);
  assert.ok(openAt(loop,0,reach));
  for (let i=0;i<32;i++) {
    const angle=i*G.tau/32;
    assert.ok(openAt(loop,pinRadius*Math.sin(angle),reach+pinRadius*Math.cos(angle)));
  }

  // Point the start toward +Y. The first radial stop has just one open
  // side. A clockwise bend goes right, so turn over a left-bending disc.
  const stops=[];
  loop.forEach(([x,y],i)=>{
    const [u,v]=loop[(i+1)%loop.length];
    if ((x>0)!==(u>0)) stops.push(y-x*(v-y)/(u-x));
  });
  const bend=Math.min(...stops.filter(y=>y>reach))-width;
  const up=openAt(loop,2*width,bend);
  assert.notEqual(up,openAt(loop,-2*width,bend));
  const notches=loop.filter((p,i)=>{
    const rise=k=>radius(loop[(i+k+loop.length)%loop.length])-radius(p);
    return Math.abs(rise(-1)-.8)<.005 && Math.abs(rise(1)-.8)<.005;
  });
  const angles=notches.map(([x,y])=>Math.atan2(up?-x:x,y)*360/G.tau).sort((a,b)=>a-b);
  angles.forEach((a,i)=>near(a,i*5));
  return {up,order:notches.length};
}

// The stem of either peg has the longest vertical wall on that part.
function stem({v,f}) {
  const {size}=G.bounds(v);
  let height=0,radius;
  for (const face of f) for (let i=0;i<3;i++) {
    const [x,y,z]=v[face[i]], [a,b,c]=v[face[(i+1)%3]];
    if (x===a && y===b && c-z>height) {
      height=c-z;
      radius=Math.hypot(x-size[0]/2,y-size[1]/2);
    }
  }
  return {height,radius};
}

function recoverDials(bag) {
  const discs=bag.filter(p=>G.bounds(p.v).size[2]<=4);
  const hardware=bag.filter(p=>!discs.includes(p)).sort((a,b)=>G.bounds(a.v).size[0]-G.bounds(b.v).size[0]);
  assert.equal(hardware.length,3);
  const [pin,cap,spindle]=hardware;
  const label=readLabel(spindle);
  for (const cue of ["1 NOTCH ON TOP","FIRST BEND CW","MATCH INNER ENDS","PIN OUT / NO LIFT"])
    assert.ok(label.includes(cue),"Missing physical cue "+cue);
  const stack=discs.reduce((sum,p)=>sum+G.bounds(p.v).size[2],0);
  const probe=stem(pin), shaft=stem(spindle);
  assert.ok(probe.height>stack && shaft.height>stack && shaft.height<stack+1);
  assert.ok(G.bounds(cap.v).size[0]>2*shaft.radius);

  const orders=discs.map(({v,f},i)=>{
    // Tumble the flat discs, including a mixture of face-up and face-down.
    const angle=1.73*(i+1), c=Math.cos(angle),s=Math.sin(angle);
    const h=G.bounds(v).size[2], flip=i%2===0;
    const turned=v.map(([x,y,z])=>[x*c-y*s,(flip?-1:1)*(x*s+y*c),flip?h-z:z]);
    const {up,order}=readDisc({v:turned,f},probe.radius,shaft.radius);
    assert.equal(up,!flip);
    return order;
  });
  assert.deepEqual(orders.sort((a,b)=>a-b),G.range(discs.length).map(i=>i+1));
}

for (const level of [0,1,2,3]) {
  const {plate,diagrams}=PuzzleLab.generate("sliders",level,1,42,{},level%2?"name":"none");
  recoverSliders(shuffled(plate),diagrams);
}
for (const level of [1,3]) {
  recoverBlocks(inventory("blocks",level,1,42));
  recoverDials(inventory("dials",level,1,42,undefined,undefined,undefined,true));
}
recoverBlocks(inventory("blocks",3,1,42,{assembly:"Custom box"}));
recoverBlocks(inventory("blocks",3,2,997,{assembly:"Custom box",count:12,width:10,depth:7,height:4},"specs"));
recoverDials(inventory("dials",3,0,997,{discs:6,levels:13,pairs:1},"specs",undefined,true));
console.log("Shuffled Sliders with setup grids, Interlocks targets and Dials reset cues verified.");
