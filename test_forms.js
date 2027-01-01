// Run node test_forms.js from the repository root. No files are written.
"use strict";
const assert=require("node:assert/strict");
const html=require("node:fs").readFileSync("./docs/index.html","utf8");
for (const [,file] of html.matchAll(/<script[^>]+src="([\w-]+\.js)"/g)) {
  if (file==="viewer.js") break;
  if (file!=="player.js") require("./docs/"+file);
}
const G=PuzzleGeometry;
const near=(a,b)=>Math.abs(a-b)<.0001;
const plane=({v,f},z)=>f.filter(t=>t.every(i=>near(v[i][2],z))).map(t=>t.map(i=>v[i]));
const cross=([x,y],[u,v],[a,b])=>(u-x)*(b-y)-(v-y)*(a-x);
const covered=(triangles,q)=>triangles.some(([a,b,c])=>{
  const x=cross(a,b,q),y=cross(b,c,q),z=cross(c,a,q);
  return Math.min(x,y,z)>=-.0001 || Math.max(x,y,z)<=.0001;
});

// Strip names, colors, ordering and build positions. Reconstruct connected
// shells from just the triangle coordinates in a binary STL.
function inventory(result) {
  const bytes=new DataView(G.stl(result.plate)), count=bytes.getUint32(80,true);
  assert.equal(bytes.byteLength,84+50*count);
  const ids=new Map(),points=[],parents=[],faces=[];
  function root(i) {
    while (parents[i]!==i) i=parents[i]=parents[parents[i]];
    return i;
  }
  function vertex(at) {
    const xyz=[0,4,8].map(d=>bytes.getFloat32(at+d,true)), key=xyz.join();
    if (!ids.has(key)) {
      ids.set(key,points.length); parents.push(points.length); points.push(xyz);
    }
    return ids.get(key);
  }
  for (let i=0;i<count;i++) {
    const t=[0,12,24].map(d=>vertex(96+i*50+d));
    for (const j of t.slice(1)) parents[root(j)]=root(t[0]);
    faces.push(t);
  }
  const shells=new Map(), locals=[];
  points.forEach((p,i)=>{
    const id=root(i);
    if (!shells.has(id)) shells.set(id,{v:[],f:[]});
    locals.push(shells.get(id).v.push(p)-1);
  });
  for (const t of faces) shells.get(root(t[0])).f.push(t.map(i=>locals[i]));
  assert.equal(shells.size,result.parts.length);
  const parts=[...shells.values()], rand=PuzzleLab.random(341);
  for (let i=parts.length-1;i>0;i--) {
    const j=rand(i+1);
    [parts[i],parts[j]]=[parts[j],parts[i]];
  }
  for (const part of parts) {
    const {lo,size}=G.bounds(part.v);
    assert.equal(lo[2],0);
    part.v=part.v.map(v=>G.sub(v,lo));
    part.size=size;
    G.check(part);
    part.holes=1-(part.v.length-part.f.length/2)/2;
  }
  return parts;
}

function shape(cells,n) {
  let points=cells.map(i=>[i%n,Math.floor(i/n)]);
  return G.range(4).map(()=>{
    const left=Math.min(...points.map(p=>p[0])), top=Math.min(...points.map(p=>p[1]));
    const key=points.map(([x,y])=>[x-left,y-top].join(",")).sort().join(" ");
    points=points.map(([x,y])=>[-y,x]);
    return key;
  }).sort()[0];
}
const positions=groups=>groups.map(g=>g.slice().sort((a,b)=>a-b).join(",")).sort();
function footprint(part,p,gap) {
  const [w,h]=part.size.map(d=>Math.round((d+gap)/p));
  assert.ok(near(w*p-gap,part.size[0]) && near(h*p-gap,part.size[1]));
  const base=plane(part,0);
  return shape(G.range(w*h).filter(i=>covered(base,[(i%w+.5)*p-gap/2,
    (h-.5-Math.floor(i/w))*p-gap/2])),w);
}

// Recover the shapes on the actual floor by probing each side of every
// cell. Join cells only across unmarked seams. Symbols inside cells don't
// count as edges. Ignore blank areas such as Corner Run's empty square.
function readTray(tray,n,p,guide) {
  const cuts=plane(tray,guide.floorZ), half=n*p/2, center=tray.size[0]/2;
  const lines=G.range(n*n).map(i=>{
    const x=center-half+(i%n+.5)*p,y=center+half-(Math.floor(i/n)+.5)*p;
    const d=p/2-2.5*guide.pitch;
    return [[-1,0],[1,0],[0,1],[0,-1]].map(([a,b])=>
      [-.25,.25].every(t=>covered(cuts,[x+a*d+b*t*p,y+b*d+a*t*p])));
  });
  const seen=new Set(), groups=[];
  for (let i=0;i<lines.length;i++) {
    if (seen.has(i)) continue;
    const group=[i];
    let marked=true;
    seen.add(i);
    for (const j of group) for (const [k,delta] of [-1,1,-n,n].entries()) {
      if (lines[j][k]) continue;
      const q=j+delta;
      if (!lines[q] || (k<2 && Math.floor(q/n)!==Math.floor(j/n)) || lines[q][k^1]) marked=false;
      else if (!seen.has(q)) { seen.add(q); group.push(q); }
    }
    if (marked) groups.push(group);
  }
  return groups;
}

function dominoes(board,n) {
  const groups=[];
  [...board].forEach((c,i)=>{
    if (c==="H" || c==="V") groups.push([i,i+(c==="H"?1:n)]);
    if (c===".") groups.push([i]);
  });
  return groups;
}
function roles(parts,{recipe:{family,form,params,guide,checker:recipeChecker},layout},n,p) {
  const {gap,depth}=params;
  function take(test) {
    const matches=parts.filter(test);
    assert.equal(matches.length,1,form+" must have exactly one matching part");
    return parts.splice(parts.indexOf(matches[0]),1)[0];
  }
  const tray=take(a=>near(a.size[0],n*p+5.2));
  const lid=["gate","canopy"].includes(form)?take(a=>a.size[0]>tray.size[0]):null;
  assert.equal(tray.size[1]>tray.size[0]+1,form!=="corners");
  const mask=m=>G.range(n*n).filter(j=>Math.floor(m/2**j)%2);
  let groups, outlines;
  if (family==="ferry") {
    groups=layout.packing.map(mask);
    outlines=groups;
    if (form!=="corners") {
      const key=take(a=>a.holes===1 && footprint(a,p,gap)===shape(mask(layout.start),n));
      const height=depth+(form==="gate"?recipeChecker.thickness+1.6:0);
      assert.ok(near(key.size[2],height));
      if (form==="freight") for (const crate of parts) {
        assert.ok(near(crate.size[2],depth+1.6));
        assert.ok(crate.v.some(v=>near(v[2],depth+.2)),"Missing grip grooves");
      }
      parts.push(key);
      groups=[mask(layout.start),...groups];
      outlines=params.kit==="Generated"?groups:[groups[0]];
    }
  } else {
    groups=outlines=dominoes(layout.start,n);
    const center=take(a=>near(a.size[0],p-gap) && near(a.size[1],p-gap));
    if (form==="switches") {
      const ring=plane(center,center.size[2]);
      assert.ok(!covered(ring,[center.size[0]/2,center.size[1]/2]));
      assert.ok(covered(ring,[center.size[0]/2+p*.24,center.size[1]/2]));
      for (const tile of parts) {
        const cap=plane(tile,tile.size[2]);
        assert.ok(G.bounds(cap.flat()).size[0]>1.5*p);
        assert.ok(!covered(cap,[tile.size[0]/2,tile.size[1]/2]));
      }
    } else {
      const diameter=p*(1.8-params.post/100);
      const gauge=take(a=>near(a.size[0],diameter) && near(a.size[1],diameter));
      assert.equal(gauge.size[2]>5,form==="harbor");
      assert.equal(G.bounds(plane(gauge,gauge.size[2]).flat()).size[0]<diameter/2,form==="harbor");
      for (const tile of parts) {
        const [w,h,z]=tile.size;
        const band=tile.v.filter(v=>v[2]>3.61);
        const radius=Math.max(...band.map(([x,y])=>Math.hypot(x-w/2,y-h/2)));
        assert.ok(near(radius,p*params.post/200));
        assert.equal(z>3.6+params.rise+1,form==="harbor");
      }
    }
    parts.push(center);
  }
  assert.deepEqual(parts.map(a=>footprint(a,p,gap)).sort(),groups.map(g=>shape(g,n)).sort());
  const actual=readTray(tray,n,p,guide);
  assert.deepEqual(positions(actual),positions(outlines),form+" reset map");
  return lid;
}

// Replay every axis step or paired turn, comparing the physical poses
// with the solver's cells. A lifted Ferry key is away from the tray.
function replay(r,n,p) {
  const {layout:l,path,walkthrough:frames}=r;
  const mask=m=>G.range(n*n).filter(j=>Math.floor(m/2**j)%2);
  const corners=l.form==="corners", water=typeof l.start==="string";
  const boards=water?PuzzleLab.engines.breakwater.lesson(l,path,r.recipe.params.rule==="Protected"):null;
  const groups=water?[]:l.packing.map(mask);
  assert.equal(frames.length,path.length+(water||corners?1:3));
  assert.equal(path.length,r.metric[0]);
  for (const [step,{parts}] of frames.entries()) {
    let expected;
    if (water) {
      expected=dominoes(boards[step].board,n);
      if (step===path.length) assert.equal(boards[step].board,l.goal);
    } else {
      const move=path[step-(corners?1:2)];
      if (move) {
        const [name,d]=move,i=l.pieces.indexOf(name)-(corners?0:1);
        assert.ok(i>=0);
        const delta=corners?{left:-1,right:1,up:-n,down:n}[d]:[1,-1,n,-n][d];
        groups[i]=groups[i].map(j=>{
          const k=j+delta;
          assert.ok(k>=0 && k<n*n && (Math.abs(delta)>1 || Math.floor(k/n)===Math.floor(j/n)));
          return k;
        });
      }
      expected=groups.slice();
      if (!corners && (!step || step===frames.length-1)) expected.push(mask(step?l.goal:l.start));
      if (corners && (!step || step===frames.length-1)) assert.ok(!expected.flat().includes(step?n*n-1:0));
    }
    assert.equal(new Set(expected.flat()).size,expected.flat().length);
    const actual=[];
    for (const piece of parts.slice(1)) {
      const body=G.assemble(piece), base=plane(body,r.recipe.params.floor??2.4);
      if (!base.length) continue;
      actual.push(G.range(n*n).filter(i=>covered(base,[(i%n+.5-n/2)*p,(n/2-.5-Math.floor(i/n))*p])));
    }
    assert.deepEqual(positions(actual),positions(expected));
  }
}

// Each checker and its mating projections have vertical walls throughout
// the deck thickness. Test actual cap triangles with a separating-axis test.
function overlap(a,b) {
  for (const tri of [a,b]) for (let j=0;j<3;j++) {
    const x=tri[j],y=tri[(j+1)%3];
    const pa=a.map(v=>cross(x,y,v)),pb=b.map(v=>cross(x,y,v));
    if (Math.max(...pa)<=Math.min(...pb) || Math.max(...pb)<=Math.min(...pa)) return false;
  }
  return true;
}
function checkLid(r,lid) {
  const {checker,form}=r.recipe;
  assert.equal(lid.holes,form==="gate"?1:(r.layout.n**2-1)/2);
  const rim=plane(lid,lid.size[2]).flat();
  const inside=Math.min(...rim.map(([x,y])=>Math.max(Math.abs(x-lid.size[0]/2),Math.abs(y-lid.size[1]/2))));
  assert.ok(near(inside,r.parts[0].size[0]/2+checker.play));
  assert.ok(near(lid.size[2],checker.thickness+checker.drop));
  assert.ok(checker.seatZ-checker.drop>2.4,"Lip intersects guide panel");
  assert.ok(r.parts[checker.index].invert);
  const deck=plane(lid,0).map(t=>t.map(([x,y])=>[x-lid.size[0]/2,lid.size[1]/2-y]));
  function blocked({parts}) {
    const count=lid.holes;
    return parts.slice(1,1+count).some(piece=>{
      const z=piece.center[2]+piece.size[2]/2;
      assert.ok(z>checker.seatZ+checker.thickness);
      const cap=plane(G.assemble(piece),z);
      assert.ok(cap.length);
      return cap.some(a=>deck.some(b=>overlap(a,b)));
    });
  }
  assert.ok(blocked(r.walkthrough[0]),"The lid must reject the initial position");
  assert.ok(!blocked(r.walkthrough.at(-1)),"The lid must seat over the goal");
}
for (const form of ["corners","freight","gate","harbor","switches","canopy"]) {
  const family=["corners","freight","gate"].includes(form)?"ferry":"breakwater";
  for (const level of ["freight","gate"].includes(form)?[1,3]:[1]) {
    const r=PuzzleLab.generate(family,level,1,42,{},"name",form);
    assert.equal(r.recipe.form,form);
    const n=r.layout.side||r.layout.n||5, p=r.recipe.params.pitch;
    const lid=roles(inventory(r),r,n,p);
    replay(r,n,p);
    if (lid) checkLid(r,lid);
    console.log(form,n+"x"+n,r.path.length,"moves passed");
  }
}
