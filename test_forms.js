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

function shape(cells,n,canFlip=false) {
  let points=cells.map(i=>[i%n,Math.floor(i/n)]);
  return G.range(canFlip?8:4).map(i=>{
    if (i===4) points=points.map(([x,y])=>[x,-y]);
    const left=Math.min(...points.map(p=>p[0])), top=Math.min(...points.map(p=>p[1]));
    const key=points.map(([x,y])=>[x-left,y-top].join(",")).sort().join(" ");
    points=points.map(([x,y])=>[-y,x]);
    return key;
  }).sort()[0];
}
const positions=groups=>groups.map(g=>g.slice().sort((a,b)=>a-b).join(",")).sort();
function footprint(part,p,gap,canFlip=false) {
  const [w,h]=part.size.map(d=>Math.round((d+gap)/p));
  assert.ok(near(w*p-gap,part.size[0]) && near(h*p-gap,part.size[1]));
  const base=plane(part,0);
  return shape(G.range(w*h).filter(i=>covered(base,[(i%w+.5)*p-gap/2,
    (h-.5-Math.floor(i/w))*p-gap/2])),w,canFlip);
}

// The challenge sheet supplies placement. Read its accessible grids without
// the preview colors. A dot marks bare floor, except for the fixed center
// tile in Breakwater. Equal footprints can be exchanged after a spill.
function readGrid(text,n,water) {
  const lines=text.split("\n"), groups=new Map();
  assert.equal(lines.length,n);
  assert.ok(lines.every(row=>[...row].length===n));
  [...lines.join("")].forEach((c,i)=>{
    if (c==="." && !water) return;
    if (!groups.has(c)) groups.set(c,[]);
    groups.get(c).push(i);
  });
  if (water) assert.deepEqual(groups.get("."),[(n*n-1)/2]);
  return [...groups.values()];
}

function dominoes(board,n) {
  const groups=[];
  [...board].forEach((c,i)=>{
    if (c==="H" || c==="V") groups.push([i,i+(c==="H"?1:n)]);
    if (c===".") groups.push([i]);
  });
  return groups;
}
function roles(parts,{recipe:{family,form,params,guide,checker:recipeChecker},layout,diagrams},n,p) {
  const {gap,depth}=params;
  function take(test) {
    const matches=parts.filter(test);
    assert.equal(matches.length,1,form+" must have exactly one matching part");
    return parts.splice(parts.indexOf(matches[0]),1)[0];
  }
  const tray=take(a=>near(a.size[0],n*p+5.2));
  const lid=["gate","lid"].includes(form)?take(a=>a.size[0]>tray.size[0]):null;
  assert.equal(guide,undefined,"Placement belongs on the challenge sheet");
  assert.ok(near(tray.size[1],tray.size[0]),"Unexpected tray extension");
  const floor=plane(tray,params.floor??2.4);
  const area=floor.reduce((sum,t)=>sum+cross(...t)/2,0);
  // Allow for the four 0.25 mm internal fillets and float32 rounding.
  assert.ok(Math.abs(area-(n*p)**2)<.15,"Playing surface has an unexpected recess");
  assert.equal(diagrams.length,2);
  const [start,goal]=diagrams.map(text=>readGrid(text,n,family==="breakwater"));
  const mask=m=>G.range(n*n).filter(j=>Math.floor(m/2**j)%2);
  let targets=start;
  if (family==="ferry") {
    const packing=layout.packing.map(mask);
    if (form==="corners") {
      assert.deepEqual(positions(start),positions(packing));
      assert.ok(!start.flat().includes(0) && !goal.flat().includes(n*n-1));
    } else {
      const key=take(a=>a.holes===1 && footprint(a,p,gap)===shape(mask(layout.start),n));
      const height=depth+(form==="gate"?recipeChecker.thickness+1.6:0);
      assert.ok(near(key.size[2],height));
      if (form==="grips") for (const slider of parts) {
        assert.ok(near(slider.size[2],depth+1.6));
        assert.ok(slider.v.some(v=>near(v[2],depth+.2)),"Missing grip grooves");
      }
      parts.push(key);
      const keyStart=mask(layout.start);
      assert.deepEqual(positions(goal),positions([mask(layout.goal)]));
      if (params.kit==="Generated") {
        assert.deepEqual(positions(start),positions([keyStart,...packing]));
      } else {
        // A research challenge deliberately leaves the packing to the player.
        assert.deepEqual(positions(start),positions([keyStart]));
        targets=[...start,...packing];
      }
    }
  } else {
    assert.deepEqual(positions(start),positions(dominoes(layout.start,n)));
    assert.deepEqual(positions(goal),positions(dominoes(layout.goal,n)));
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
      if (form==="lid") {
        // The locating ring is a groove, never an obstacle to the puck.
        // It needs no extra aperture in the checker lid.
        assert.ok(near(center.size[2],3.6));
        const top=plane(center,3.6), groove=plane(center,2.9), mid=(p-gap)/2;
        for (const t of G.range(16).map(i=>i*G.tau/16)) {
          const at=r=>[mid+r*p*Math.cos(t),mid+r*p*Math.sin(t)];
          assert.ok(covered(top,at(.18)) && covered(top,at(.39)));
          assert.ok(!covered(top,at(.28)) && covered(groove,at(.28)));
        }
      }
      const diameter=p*(1.8-params.post/100);
      const puck=take(a=>near(a.size[0],diameter) && near(a.size[1],diameter));
      assert.ok(near(puck.size[2],4.8));
      for (const [x,y,z] of puck.v) {
        const d=Math.hypot(2*x-diameter,2*y-diameter);
        assert.ok((near(d,0) || near(d,diameter)) && (near(z,0) || near(z,4.8)));
      }
      for (const tile of parts) {
        const [w,h,z]=tile.size;
        const band=tile.v.filter(v=>v[2]>3.61);
        assert.ok(near(z,3.6+params.rise));
        assert.ok(band.length>=32);
        for (const [x,y,t] of band) {
          const radius=Math.hypot(x-w/2,y-h/2);
          assert.ok(near(t,z) && (near(radius,0) || near(radius,p*params.post/200)));
        }
      }
    }
    parts.push(center);
  }
  const canFlip=form==="grips";
  assert.deepEqual(parts.map(a=>footprint(a,p,gap,canFlip)).sort(),targets.map(g=>shape(g,n,canFlip)).sort());
  return lid;
}

// Test both complete straight segments against the circumscribed circles
// of every post. The puck stays on the playing surface during the exit.
function checkEscape(r,n,p) {
  assert.ok(r.walkthrough.slice(0,r.path.length).every(frame=>!frame.escape));
  const frames=r.walkthrough.slice(r.path.length);
  assert.equal(frames.length,3);
  assert.ok(!frames[0].escape && frames[1].escape===true && frames[2].escape===true);
  const radius=p*(1.8-r.recipe.params.post/100)/2;
  const post=p*r.recipe.params.post/200;
  const points=frames.map(({parts})=>{
    const puck=parts.find(a=>near(a.size[0],2*radius) && near(a.size[1],2*radius));
    assert.ok(puck && near(puck.center[2]-puck.size[2]/2,6));
    return puck.center;
  });
  assert.ok(near(points[0][0],0) && near(points[0][1],0));
  const [x,y]=points[2];
  assert.ok(Math.max(Math.abs(x),Math.abs(y))>n*p/2);
  const tiles=frames[0].parts.filter(a=>near(a.size[0],2*p-r.recipe.params.gap));
  assert.equal(tiles.length,(n*n-1)/2);
  for (let i=1;i<=2;i++) {
    const [ax,ay]=points[i-1], dx=points[i][0]-ax, dy=points[i][1]-ay;
    const d2=dx*dx+dy*dy;
    assert.ok(d2>0);
    for (const {center:[x,y]} of tiles) {
      const t=Math.max(0,Math.min(1,((x-ax)*dx+(y-ay)*dy)/d2));
      assert.ok(Math.hypot(ax+t*dx-x,ay+t*dy-y)>radius+post,"Puck contacts a post");
    }
  }
}

// Replay every axis step or paired turn, comparing the physical poses
// with the solver's cells. A lifted Ferry key is away from the tray.
function replay(r,n,p) {
  const {layout:l,path,walkthrough:frames}=r;
  const mask=m=>G.range(n*n).filter(j=>Math.floor(m/2**j)%2);
  const corners=l.form==="corners", water=typeof l.start==="string";
  const boards=water?PuzzleLab.engines.breakwater.lesson(l,path,r.recipe.params.rule==="Protected"):null;
  const groups=water?[]:l.packing.map(mask);
  const exits=r.recipe.form==="posts";
  assert.equal(frames.length,path.length+(water||corners?1:3)+(exits?2:0));
  if (exits) checkEscape(r,n,p);
  assert.equal(path.length,r.metric[0]);
  for (const [step,{parts}] of frames.entries()) {
    let expected;
    if (water) {
      expected=dominoes(boards[Math.min(step,path.length)].board,n);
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
      const body=G.assemble(piece), floor=r.recipe.params.floor??2.4;
      // A flipped slider rests on its ribs. Sample its full, flat side
      // above the grooves and also check that its ribs meet the floor.
      const flipped=r.recipe.form==="grips" && piece.invert && piece!==parts[1];
      if (flipped) assert.ok(near(G.bounds(body.v).lo[2],floor));
      const base=plane(body,flipped?floor+piece.size[2]:floor);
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
  assert.ok(checker.seatZ-checker.drop>0,"Lid extends below the tray");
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
for (const form of ["corners","grips","gate","posts","switches","lid"]) {
  const family=["corners","grips","gate"].includes(form)?"ferry":"breakwater";
  const cases=["grips","gate"].includes(form)?[[1,{}],[3,{}],[1,{kit:"Generated"}]]:[[1,{}]];
  for (const [level,params] of cases) {
    const r=PuzzleLab.generate(family,level,1,42,params,"name",form);
    assert.equal(r.recipe.form,form);
    const n=r.layout.side||r.layout.n||5, p=r.recipe.params.pitch;
    const lid=roles(inventory(r),r,n,p);
    replay(r,n,p);
    if (lid) checkLid(r,lid);
    console.log(PuzzleForms.forms[family][form][0],n+"x"+n,r.path.length,"moves passed");
  }
}
