// node test_quilt_drop.js. Recover the physical setup without a saved pose.
// The printed challenge supplies only the target pattern and sweep rule.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","core","lettering","engrave","labels","three-mf",
    "quilt-search","quilt-mesh","quilt-motion","quilt"]) require("./docs/"+name+".js");
const G=PuzzleGeometry, eps=.001;
const near=(a,b)=>Math.abs(a-b)<eps;
const close=(a,b)=>assert.ok(near(a,b),a+" differs from "+b);

// Strip names, colors and assembly coordinates. Each 3MF surface must
// yield the identical binary STL and form a separate, closed shell.
function scatter(plate,n) {
  const xml=Buffer.from(puzzle3mf(plate)).toString(), bag=[], boxes=[];
  const meshes=Array.from(xml.matchAll(/<mesh>(.*?)<\/mesh>/gs),([,m])=>({
    v:Array.from(m.matchAll(/<vertex x="([^"]+)" y="([^"]+)" z="([^"]+)"\/>/g),t=>t.slice(1).map(Number)),
    f:Array.from(m.matchAll(/<triangle v1="(\d+)" v2="(\d+)" v3="(\d+)"\/>/g),t=>t.slice(1).map(Number))
  }));
  assert.deepEqual(G.stl(meshes),G.stl(plate));
  const pick=PuzzleLab.random(n);
  for (const p of meshes) {
    G.check(p);
    const b=G.bounds(p.v);
    close(b.lo[2],0);
    for (const a of boxes) assert.ok([0,1].some(k=>a.hi[k]<b.lo[k] || b.hi[k]<a.lo[k]));
    boxes.push(b);
    // Cycle through all eight face/turn choices, even for a 3 x 3 kit.
    const turn=(n+bag.length)%8, axis=pick(3);
    const q=orient(p,turn);
    bag.splice(pick(bag.length+1),0,{f:q.f,v:q.v.map(v=>v.slice(axis).concat(v.slice(0,axis)))});
  }
  return bag;
}

// Detect the thin axis and center from the mesh, then try all ways to
// lay the piece flat. All point transformations are proper 3D rotations.
function orient(p,i) {
  const {lo,size}=G.bounds(p.v), z=size.indexOf(Math.min(...size));
  const v=p.v.map(point=>{
    const coord=k=>point[k]-lo[k]-size[k]/2;
    let x=coord((z+1)%3), y=coord((z+2)%3), h=coord(z);
    if (i>=4) {y=-y;h=-h;}
    for (let j=0;j<i%4;j++) [x,y]=[-y,x];
    return [x,y,h];
  });
  return {v,f:p.f};
}

// Check the whole projected square against every triangle above the
// pocket floor using the two square axes and the three edge normals.
function clear({v,f},x,y,r,minZ=3) {
  return f.every(t=>{
    if (t.every(i=>v[i][2]<=minZ+eps)) return true;
    const tri=t.map(i=>v[i]);
    const outside=(a,b)=>{
      const d=r*(Math.abs(a)+Math.abs(b));
      return tri.every(([u,w])=>(u-x)*a+(w-y)*b>=d)
        || tri.every(([u,w])=>(u-x)*a+(w-y)*b<=-d);
    };
    return outside(1,0) || outside(0,1) || tri.some(([u,w],k)=>{
      const [s,h]=tri[(k+1)%3];
      return (!near(w,h) || !near(s,u)) && outside(w-h,s-u);
    });
  });
}

function pockets(board) {
  // The center of one outer lip dips to floor height. This identifies
  // both the working face and the top even with engraving turned off.
  const trays=[];
  for (let i=0;i<8;i++) {
    const p=orient(board,i);
    const {lo,hi,size}=G.bounds(p.v);
    if (p.v.some(([x,y,z])=>near(x,0) && near(y,hi[1]) && near(z-lo[2],3)))
      trays.push({f:p.f,v:p.v.map(([x,y,z])=>[x,y,z-lo[2]]),size});
  }
  assert.equal(trays.length,1,"The tray needs one distinct top edge");
  const tray=trays[0], [w,h,thickness]=tray.size;
  close(thickness,4.5);
  // Connected patches of level triangles identify wells, regardless of
  // triangulation or extra grid cuts around the notch.
  const patches=[];
  let area=0;
  for (const t of tray.f) if (t.every(i=>near(tray.v[i][2],3))) {
    const [a,b,c]=t.map(i=>tray.v[i]);
    area+=G.cross(G.sub(b,a),G.sub(c,a))[2]/2;
    const patch=new Set(t);
    for (let i=patches.length-1;i>=0;i--) if (t.some(j=>patches[i].has(j))) {
      for (const j of patches.splice(i,1)[0]) patch.add(j);
    }
    patches.push(patch);
  }
  const wells=patches.map(p=>G.bounds(Array.from(p,i=>tray.v[i])));
  const width=wells[0].size[0], seats=[];
  close(area/wells.length/width,width);
  for (const {lo,size} of wells) {
    close(size[0],width); close(size[1],width);
    const x=lo[0]+width/2, y=lo[1]+width/2;
    assert.ok(clear(tray,x,y,width/2-eps),"Well blocked above floor");
    for (const [dx,dy] of [[0,1],[0,-1],[1,0],[-1,0]])
      assert.ok(!clear(tray,x+dx,y+dy,width/2-.5),"Missing wall");
    seats.push([x,y]);
  }
  seats.sort(([x,y],[a,b])=>near(y,b)?x-a:b-y);
  const cols=seats.filter(p=>near(p[1],seats[0][1])).length, rows=seats.length/cols;
  assert.equal(rows,3);
  assert.ok(cols===3 || cols===4);
  const pitch=w/cols;
  close(h/rows,pitch);
  seats.forEach(([x,y],i)=>{
    close(x,(i%cols+.5)*pitch-w/2);
    close(y,h/2-(Math.floor(i/cols)+.5)*pitch);
  });
  return {cols,rows,pitch,width,seats};
}

// Probe all eight visible notch sites through the whole tile. Require an
// open patch at exactly one site on both faces.
const sites=[[-1,2],[1,2],[2,1],[2,-1],[1,-2],[-1,-2],[-2,-1],[-2,1]];
function read(p) {
  const [a,b,h]=G.bounds(p.v).size;
  close(a,b); close(h,6);
  const at=x=>a*(Math.abs(x)===1 ? .25*x : .21*x);
  const missing=sites.filter(([u,w])=>clear(p,at(u),at(w),.025*a,-Infinity));
  assert.equal(missing.length,1,"A single notch must be legible on either face");
  return missing[0].join();
}
function reset(bag) {
  const span=p=>Math.max(...G.bounds(p.v).size);
  const [board,...loose]=bag.slice().sort((a,b)=>span(b)-span(a));
  const kit=pockets(board);
  assert.equal(kit.seats.length,loose.length,"Incorrect tile count");
  const tiles=loose.map(p=>{
    const poses=G.range(8).map(i=>orient(p,i)), codes=poses.map(read);
    assert.equal(new Set(codes).size,8,"Tile has a hidden face or orientation");
    const w=span(p);
    close(w,kit.pitch-6);
    kit.gap??=(kit.width-w)/2;
    close((kit.width-w)/2,kit.gap);
    assert.ok(kit.gap>=.3-eps && kit.gap<=.6+eps);
    return poses[codes.indexOf("-1,2")];
  });
  return {...kit,tiles};
}

// A row flips each selected solid about its own east-west axis. A column
// uses the rising diagonal. No spin, cell exchange or state lookup.
function sweep(kit,{axis,mask},rule) {
  assert.ok(axis==="R" || axis==="C");
  const row=axis==="R", n=row?kit.rows:kit.cols;
  const choices=G.range(n).map(i=>1<<i);
  if (rule==="Neighbors") for (let i=0;i<n-1;i++) choices.push(3<<i);
  assert.ok(choices.includes(mask),"Invalid selection");
  kit.tiles.forEach((p,i)=>{
    const line=row?Math.floor(i/kit.cols):i%kit.cols;
    if (mask&(1<<line)) p.v=p.v.map(([x,y,z])=>row?[x,-y,-z]:[y,x,-z]);
  });
}
function replay(kit,r) {
  const {pitch,gap,sweeps}=r.recipe.params;
  close(pitch,kit.pitch); close(gap,kit.gap);
  assert.equal(kit.cols,r.layout.cols); assert.equal(kit.rows,r.layout.rows);
  assert.equal(r.layout.start,0);
  // test_pdf.js checks the actual Win diagram against this challenge mask.
  const target=kit.tiles.map((_,i)=>r.layout.goal&(1<<i)?"1,-2":"-1,2");
  const win=()=>kit.tiles.every((p,i)=>read(p)===target[i]);
  function compare(step) {
    const [, ...tiles]=r.walkthrough[step].parts;
    assert.equal(tiles.length,kit.tiles.length);
    tiles.forEach((p,i)=>{
      const [x,y]=kit.seats[i], mesh=G.assemble(p);
      const centered={f:mesh.f,v:mesh.v.map(v=>G.sub(v,[x,y,6]))};
      const {lo,hi}=G.bounds(centered.v);
      for (const d of [0,1]) {close(lo[d],-kit.width/2+kit.gap); close(hi[d],kit.width/2-kit.gap);}
      close(lo[2],-3); close(hi[2],3);
      assert.equal(read(centered),read(kit.tiles[i]));
    });
    assert.equal(win(),step===r.path.length);
  }
  compare(0);
  r.path.forEach((move,i)=>{ sweep(kit,move,sweeps); compare(i+1); });
  // A notch on the correct edge but the wrong half must not pass.
  const first=kit.tiles[0], mirror=()=>{first.v=first.v.map(([x,y,z])=>[-x,y,-z]);};
  mirror(); assert.ok(!win()); mirror(); assert.ok(win());
  for (let i=r.path.length-1;i>=0;i--) { sweep(kit,r.path[i],sweeps); compare(i); }
  assert.ok(kit.tiles.every(p=>read(p)==="-1,2"));
}

let run=0;
for (const cols of [3,4]) for (let pitch=28;pitch<=34;pitch++) for (let i=0;i<7;i++) {
  const gap=(6+i)/20, seed=42+run, sweeps=pitch<31?"Single":"Neighbors";
  const mark=i===0?"name":i===6?"specs":"none";
  const r=PuzzleLab.generate("quilt",run%4,1,seed,{cols,sweeps,pitch,gap},mark);
  const bag=scatter(r.plate,run++);
  const kit=reset(bag);
  if (run===1) {
    const small=p=>Math.max(...G.bounds(p.v).size)<40;
    const short=bag.slice();
    short.splice(short.findIndex(small),1);
    assert.throws(()=>reset(short),/Incorrect tile count/);
    const wrong=bag.slice();
    wrong[wrong.findIndex(small)]=G.extrude([G.rectangle(22,22)],6);
    assert.throws(()=>reset(wrong),/single notch/);
  }
  replay(kit,r);
}
console.log(run,"Quilt drops passed. Eight tile orientations, shuffled exports, fits, sweeps, near misses and resets.");
