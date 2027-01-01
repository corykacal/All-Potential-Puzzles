// node --test classics/bridges/test.js
"use strict";
const test=require("node:test"), assert=require("node:assert/strict"), path=require("node:path");
const docs=path.join(__dirname,"../../docs");
require(path.join(docs,"geometry.js")); require(path.join(docs,"core.js"));
require("../lib/solid.js"); require("../lib/check.js");
require("./bridges-mesh.js"); require("./bridges.js");
const E=PuzzleLab.engines.bridges, M=E.model, B=BridgesMesh, C=PuzzleCheck, deg=Math.PI/180;
const make=(level,seed,size=1,set={})=>PuzzleLab.generate("bridges",level,size,seed,set,"none");
const kit=make(1,42), d=kit.dims, [board]=kit.parts;
const pucks=kit.parts.slice(1,23), pegs=kit.parts.slice(23,29), arches=kit.parts.slice(29);
// Motion that carries something standing at slot pose a to pose b.
const go=(a,b,dz=0)=>({rotate:b[2]-a[2],pivot:[a[0],a[1]],dx:b[0]-a[0],dy:b[1]-a[1],dz});
const home=s=>B.slotPose(s,d), at=(ring,i)=>B.pose(ring,i,d);
const placeOf=(ring,i)=>M.rings[ring][(i%12+12)%12];
const first=kit.layout.start[0], bridgeHome=b=>at(b.ring,b.gate+.5);
const moveArch=b=>go(bridgeHome(kit.layout.bridges[0]),bridgeHome(b));

// Written apart from the engine: tracks as lists of names, one step at a time.
function plain(layout,limit=Infinity) {
  const left=["Y","p","q","X",..."abcdefgh"], right=["X","r","s","Y",..."ijklmnop".toUpperCase().slice(0,8)];
  const names=[...left,right[1],right[2],...right.slice(4)];
  const stops=[left,right].map((_,r)=>layout.bridges.filter(b=>b.ring===r).map(b=>b.gate));
  const key=s=>[...s].sort().join(" "), goal=key(["X","Y","p","q","r","s"]);
  const begin=key(layout.start.map(i=>names[i])), seen=new Map([[begin,0]]);
  let wave=[begin];
  for (let depth=0;wave.length && depth<=limit;depth++) {
    if (wave.includes(goal)) return depth;
    const next=[];
    for (const text of wave) for (const [r,track] of [left,right].entries()) for (const dir of [1,-1]) {
      let now=text.split(" ");
      for (let n=1;n<12;n++) {
        // The peg at place i crosses gate i going up and gate i-1 going down.
        if (now.some(p=>track.includes(p) && stops[r].includes(dir>0?track.indexOf(p):track.indexOf(p)-1))) break;
        now=now.map(p=>track.includes(p)?track[(track.indexOf(p)+dir+12)%12]:p);
        const k=key(now);
        if (!seen.has(k)) { seen.set(k,depth+1); next.push(k); }
      }
    }
    wave=next;
  }
  return -1;
}

test("the slot names of the second solver cover 22 places",()=>{
  assert.equal(new Set(M.rings.flat()).size,22);
  for (let s=0;s<22;s++) for (const ring of [0,1]) {
    const i=M.rings[ring].indexOf(s);
    if (i>=0) assert.ok(Math.hypot(at(ring,i)[0]-home(s)[0],at(ring,i)[1]-home(s)[1])<1e-9);
  }
});
test("seeds repeat and give different boards",()=>{
  const seen=new Set();
  for (let seed=1;seed<=24;seed++) {
    const p=E.defaults(seed%4,1), a=M.design(p,seed), b=M.design(p,seed);
    assert.deepEqual([a.bridges,a.start],[b.bridges,b.start]);
    // Half turn swaps the rings. A mirror sends gate g to 14-g.
    const forms=[b=>b,b=>[1-b[0],b[1]],b=>[b[0],14-b[1]],b=>[1-b[0],14-b[1]]]
      .map(f=>a.bridges.map(b=>f([b.ring,b.gate]).join(":")).sort().join());
    seen.add(forms.sort()[0]);
  }
  assert.ok(seen.size>=18,seen.size+" distinct bridge layouts");
});
test("two solvers agree and every bridge matters",()=>{
  for (const level of [0,1,2,3]) for (const seed of [3,8]) {
    const p=E.defaults(level,1), a=M.design(p,seed), layout={bridges:a.bridges,start:M.unpack(a.start)};
    assert.equal(E.solve(a.start,a.bridges).length,p.turns);
    assert.equal(plain(layout),p.turns);
    for (const b of a.bridges) assert.notEqual(M.explore(a.bridges.filter(c=>c!==b)).layers.join(),a.explored.layers.join());
    assert.equal(M.rote(a.start,a.explored.block),null);
  }
});
test("meshes are sound and fit the bed at every size",()=>{
  for (const size of [0,1,2]) for (const gap of [.2,.45]) {
    const r=make(1,7,size,{gap});
    for (const p of r.parts) PuzzleGeometry.check(p);
    assert.ok(r.extent[0]<=220 && r.extent[1]<=220,"plate "+r.extent.map(x=>x.toFixed(1)));
    assert.deepEqual(C.collisions([r.parts[0],...r.parts.slice(1,23),...r.parts.slice(23,29)],{},{tol:.02}),[]);
  }
});
test("nothing touches at the start and the fits have real gaps",()=>{
  const used=kit.parts.slice(0,29+kit.layout.bridges.length);
  assert.deepEqual(C.collisions(used,{},{tol:.02}),[]);
  const i=kit.layout.start[0];
  assert.ok(C.clearance(pucks[i],pegs[0],null,{limit:1})<.01,"the peg rests on its puck");
  assert.ok(C.clearance(pegs[0],pucks[i],{dz:-.01},{limit:1})<.02);
});
test("a whole ring turns through both crossings",()=>{
  for (const ring of [0,1]) {
    const moving=M.rings[ring], still=M.rings[1-ring].filter(s=>!moving.includes(s));
    let least=9, next=9;
    for (let k=0;k<=12;k++) for (let i=0;i<12;i++) {
      const s=moving[i], pose=go(home(s),at(ring,i+k/12));
      assert.equal(C.overlap(board,pucks[s],pose,{tol:.02}),null,"track, place "+(i+k/12));
      for (const o of still) if (Math.hypot(at(ring,i+k/12)[0]-home(o)[0],at(ring,i+k/12)[1]-home(o)[1])<1.5*d.pitch)
        least=Math.min(least,C.clearance(pucks[s],pucks[o],null,{poseA:pose,limit:least}));
      const u=moving[(i+1)%12];
      next=Math.min(next,C.clearance(pucks[s],pucks[u],go(home(u),at(ring,i+1+k/12)),{poseA:pose,limit:next}));
    }
    assert.ok(least>.08,"passing gap "+least); assert.ok(next>.25,"neighbour gap "+next);
  }
});

// Worst free play. All the slack of a ring may collect beside a crossing.
const poly=(p,half=d.half,flat=d.flat)=>{
  const c=Math.cos(p[2]), s=Math.sin(p[2]);
  return B.octagon(half,flat).map(([x,y])=>[p[0]+c*x-s*y,p[1]+s*x+c*y]);
};
// Largest separation over all edge normals, with the normal's angle.
function apart(a,b) {
  let best=[-Infinity,0];
  for (const [P,Q] of [[a,b],[b,a]]) P.forEach((p,i)=>{
    const q=P[(i+1)%P.length], l=Math.hypot(q[0]-p[0],q[1]-p[1]), n=[(q[1]-p[1])/l,(p[0]-q[0])/l];
    const gap=Math.min(...Q.map(z=>(z[0]-p[0])*n[0]+(z[1]-p[1])*n[1]));
    if (gap>best[0]+1e-9) best=[gap,Math.atan2(n[1],n[0])];
  });
  return best;
}
const slack=12*apart(poly(at(0,5)),poly(at(0,6)))[0], play=slack/d.pitch;
test("slack is under half a step and under the puck's corner cut",()=>{
  assert.ok(slack<d.pitch/2 && slack<d.half-d.flat-1.5,"slack "+slack);
});
test("a straying puck is wedged aside, never met flat, in both directions",()=>{
  // Puck o of the resting ring has drifted toward the crossing by all the slack
  // while the turning ring also runs early or late by all of its own.
  let met=0, steepest=0;
  for (const dir of [1,-1]) for (const o of [1,2,4,11]) for (let e=-play;e<=play;e+=play/8) {
    let drift=e;
    for (let u=-play;u<=1+play;u+=.005) for (const i of [0,3,2,5,1,4,11,10]) {
      const A=poly(at(0,i+dir*u));
      let n=0;
      for (;;) {
        const [gap,angle]=apart(A,poly(at(1,o+drift)));
        if (gap>=0) break;
        assert.ok(Math.abs(drift)>1e-9 && n++<2000,"no way past at place "+(i+dir*u));
        // Contact faces measured against the resting ring's own direction.
        const along=at(1,o+drift)[2]+Math.PI/2, lean=Math.acos(Math.min(1,Math.abs(Math.cos(angle-along))));
        met++; steepest=Math.max(steepest,lean);
        drift=Math.abs(drift)<.002?0:drift-Math.sign(drift)*.002;
      }
    }
  }
  assert.ok(met>0); assert.ok(steepest/deg<66,"steepest wedge "+steepest/deg);
});
test("a late puck in a crossing is steered by the track corners",()=>{
  // The crossing puck stands off the other track by the slack, then that ring turns.
  // Its corner cut must meet the wall corner, so sliding back along its own track frees it.
  for (const i of [0,3]) for (const e of [-play,play]) for (const dir of [1,-1]) {
    const s=placeOf(0,i), other=i===0?3:0, centred=C.overlap(board,pucks[s],go(home(s),at(1,other+dir*.5)),{tol:.02});
    assert.equal(centred,null);
    const off=at(0,i+e), ahead=at(1,other+dir*.02), here=at(1,other);
    const shifted=[off[0]+ahead[0]-here[0],off[1]+ahead[1]-here[1],off[2]];
    assert.equal(C.overlap(board,pucks[s],go(home(s),off),{tol:.02}),null);
    assert.equal(C.overlap(board,pucks[s],go(home(s),shifted),{tol:.05}),null,"flat face meets the wall");
  }
});

test("replay every turn with the real solids",()=>{
  for (const [level,seed] of [[0,5],[2,42]]) {
    const r=make(level,seed), n=r.layout.bridges.length, pu=r.parts.slice(1,23), pe=r.parts.slice(23,29), br=r.parts.slice(29,29+n);
    let now=M.pack(r.layout.start), worst=99;
    r.walkthrough.slice(1).forEach((f,k)=>{
      const steps=6*Math.abs(f.move.places);
      const before=r.walkthrough[k].parts;
      for (let j=1;j<=steps;j++) {
        const parts=E.pose(r,k+1,j/steps), pose=(list,from)=>list.map((p,i)=>{
          const a=p.center, b=parts[from+i].center;
          return {rotate:parts[from+i].rotate-p.rotate,pivot:[a[0],a[1]],dx:b[0]-a[0],dy:b[1]-a[1]};
        });
        const up=pose(pu,1), ep=pose(pe,23);
        for (const b of br) {
          ep.forEach((q,i)=>assert.equal(C.overlap(b,pe[i],q,{tol:.02}),null,"peg meets bridge"));
          up.forEach((q,i)=>assert.equal(C.overlap(b,pu[i],q,{tol:.02}),null,"puck meets bridge"));
        }
        for (let i=0;i<6;i++) for (let q=0;q<i;q++) worst=Math.min(worst,
          Math.hypot(parts[23+i].center[0]-parts[23+q].center[0],parts[23+i].center[1]-parts[23+q].center[1]));
      }
      assert.equal(before.length,f.parts.length);
      now=f.state;
      const shown=f.parts.slice(23,29).map(p=>M.rings.flat().findIndex((s)=>Math.hypot(home(s)[0]-p.center[0],home(s)[1]-p.center[1])<1e-6));
      assert.equal(M.pack(shown.map(i=>M.rings.flat()[i])),now);
    });
    assert.equal(now,M.eye); assert.ok(worst>2*d.peg+2,"pegs stay "+worst+" apart");
  }
});
test("a bridge stops a peg squarely on both sides and lets a low puck by",()=>{
  for (const b of M.sockets) for (const side of [0,1]) {
    const arch=arches[0], ap=moveArch(b), from=b.gate+side, sign=side?-1:1;
    const peg=u=>go(home(first),at(b.ring,from+sign*u));
    assert.equal(C.overlap(arch,pegs[0],peg(0),{poseA:ap}),null);
    let hit=0; while (hit<1 && !C.overlap(arch,pegs[0],peg(hit),{poseA:ap,tol:.02})) hit+=.01;
    assert.ok(hit>.03 && hit<.1,"contact after "+(hit*d.pitch).toFixed(1)+" mm");
    for (const u of [.3,.5]) assert.ok(C.overlap(arch,pegs[0],peg(u),{poseA:ap}));
    const s=placeOf(b.ring,b.gate);
    for (let u=0;u<=1;u+=.125) assert.ok(C.clearance(arch,pucks[s],go(home(s),at(b.ring,b.gate+u),.35),{poseA:ap,limit:2})>1);
  }
});
test("a leaning peg and a leaning bridge still meet",()=>{
  // Most lean the two clearances allow, in opposite directions, plus a rocking puck.
  const lean=Math.atan(2*(d.hole-d.stem)/d.stemLength)+Math.atan(2*d.fit/d.pinLength), b=kit.layout.bridges[0];
  const [x,y,a]=bridgeHome(b), pegLow=d.top+d.rise;
  assert.ok(lean/deg<6,"lean "+lean/deg);
  assert.ok(pegLow<d.top+d.span-1 && pegLow+d.pegHeight>d.top+d.span+d.beam+2);
  const inHole=d.stemLength, inBoard=d.pinLength;
  assert.ok(inHole>d.span+d.beam/2-d.rise,"stem is longer than the lever arm of the push");
  assert.ok(inBoard>=d.span+d.beam/2,"bridge pin is longer than its lever arm");
  const radial=[Math.cos(a),Math.sin(a),0], p=at(b.ring,b.gate+.5);
  const base=go(home(first),p), pivot=[p[0],p[1],pegLow];
  const lying=C.world(pegs[0]), moved={...lying,v:lying.v.map(([vx,vy,vz])=>{
    const c=Math.cos(base.rotate),s=Math.sin(base.rotate),[u,w]=[vx-base.pivot[0],vy-base.pivot[1]];
    return [base.pivot[0]+c*u-s*w+base.dx,base.pivot[1]+s*u+c*w+base.dy,vz];
  })};
  for (const t of [-10*deg,10*deg]) assert.ok(C.overlap(arches[0],moved,{rotate:t,axis:radial,pivot}),"rides under at 10 degrees");
});
test("a bridge fits its own two sockets and no other pair",()=>{
  const ends=M.sockets.flatMap((b,i)=>[-1,1].map(e=>{const [x,y,a]=bridgeHome(b); return {i,x:x+e*d.leg*Math.cos(a),y:y+e*d.leg*Math.sin(a),a};}));
  let near=99;
  ends.forEach((p,i)=>ends.slice(0,i).forEach(q=>{
    if (p.i!==q.i) near=Math.min(near,Math.abs(Math.hypot(p.x-q.x,p.y-q.y)-2*d.leg)+9*Math.abs(Math.sin(2*(p.a-Math.atan2(p.y-q.y,p.x-q.x)))));
  }));
  assert.ok(near>1.5,"closest wrong pair misses by "+near);
  // Turned end for end it is the same bridge. Every gate takes it both ways.
  for (const b of M.sockets) for (const turn of [0,Math.PI]) {
    const q=moveArch(b); q.rotate+=turn;
    assert.equal(C.overlap(board,arches[0],q,{tol:.02}),null);
  }
});
test("pucks stay in at rest and load through the wide gap",()=>{
  const s=placeOf(0,7), lift=(i,z,x=0,y=0)=>{
    const q=go(home(s),at(0,i),z); q.dx+=x; q.dy+=y; return C.overlap(board,pucks[s],q,{tol:.02});
  };
  for (const e of [-play,0,play]) for (let i=0;i<12;i++) for (let k=0;k<9;k++)
    assert.ok(lift(i+e,i%3 || i>3?2:4,d.gap*(k%3-1),d.gap*(Math.floor(k/3)-1)),"comes out at place "+(i+e));
  for (let i=0;i<12;i++) assert.ok(C.overlap(board,pucks[placeOf(1,i)],{dz:i===0||i===3?4:2},{tol:.02}));
  for (let z=0;z<=14;z+=.5) assert.equal(lift(7.5,z),null);
  // With the left ring half a place round, the other pucks already in do not mind.
  for (let i=0;i<12;i++) for (const o of M.rings[1].filter(s=>!M.rings[0].includes(s)))
    assert.ok(apart(poly(at(0,i+.5)),poly(home(o)))[0]>0);
  // Fill order: drop in, turn left, and hand over at a crossing.
  const full=Array(22).fill(false), turn=(ring,n)=>{
    const was=M.rings[ring].map(s=>full[s]); M.rings[ring].forEach((s,i)=>{full[s]=was[(i-n+12)%12];});
  };
  for (let n=0;n<22;n++) {
    const queue=[full.join("")], seen=new Set(queue), parse=k=>k.match(/true|false/g).forEach((v,i)=>{full[i]=v==="true";});
    for (const k of queue) {
      parse(k);
      if (!full[placeOf(0,7)]) break;
      for (const [r,q] of [[0,1],[0,-1],[1,1],[1,-1]]) { parse(k); turn(r,q); const t=full.join(""); if (!seen.has(t)) { seen.add(t); queue.push(t); } }
    }
    assert.ok(!full[placeOf(0,7)]); full[placeOf(0,7)]=true;
  }
  assert.ok(full.every(Boolean));
});
test("drop test: the board and sheet are enough",()=>{
  // Six goal places border the raised eye. All others are plainly farther.
  const eye=B.almond(d)[0], gap=s=>Math.min(...eye.map(p=>Math.hypot(p[0]-home(s)[0],p[1]-home(s)[1])));
  const ranked=[...Array(22).keys()].sort((a,b)=>gap(a)-gap(b));
  assert.deepEqual(ranked.slice(0,6).sort((a,b)=>a-b),[...M.eyeSlots].sort((a,b)=>a-b));
  assert.ok(gap(ranked[6])>gap(ranked[5])+8,"next nearest "+gap(ranked[5])+" then "+gap(ranked[6]));
  // Shuffled solids without names sort by size alone.
  const rand=PuzzleLab.random(9), kinds=new Map();
  for (const p of kit.parts.map(p=>[rand(1e6),p]).sort((a,b)=>a[0]-b[0]).map(x=>x[1])) {
    const t=rand(628)/100,c=Math.cos(t),s=Math.sin(t),f=rand(2)?1:-1;
    const v=p.v.map(([x,y,z])=>[c*x-s*y*f,s*x+c*y*f,z*f]);
    let volume=0; for (const [a,b,e] of p.f) volume+=PuzzleGeometry.dot(v[a],PuzzleGeometry.cross(v[b],v[e]))/6;
    const k=Math.round(volume); kinds.set(k,(kinds.get(k)||0)+1);
  }
  assert.deepEqual([...kinds.values()].sort((a,b)=>a-b),[1,4,6,22]);
  // The wide gap tells the two ends of the track apart.
  const wide=at(0,7.5), w=d.neck+1.6, other=at(1,7.5);
  const wall=(p,q)=>C.world(board).v.some(v=>Math.abs(v[2]-d.top)<1e-6 && Math.hypot(v[0]-p[0],v[1]-p[1])<q);
  assert.ok(!wall(wide,d.half-.5)); assert.ok(wall(other,w));
  // The sheet shows the start and the bridges and nothing else.
  const sheet=E.diagram(kit.layout);
  assert.equal(sheet.match(/class="peg"/g).length,6);
  assert.equal(sheet.match(/class="bridge"/g).length,kit.layout.bridges.length);
  assert.equal(plain(kit.layout),kit.path.length);
});
test("model, solids and sheet put each bridge between the same two pucks",()=>{
  const far=(p,q)=>Math.hypot(p[0]-q[0],p[1]-q[1]);
  for (const seed of [1,2,3]) {
    const r=make(2,seed), sheet=E.diagram(r.layout), q=B.dims({pitch:20,gap:.3});
    const drawn=[...sheet.matchAll(/class="bridge"[^>]* d="M([^Z]+)Z/g)].map(m=>m[1].split("L").map(x=>x.split(" ").map(Number)));
    r.layout.bridges.forEach((b,i)=>{
      const want=[M.rings[b.ring][b.gate],M.rings[b.ring][b.gate+1]].sort((x,y)=>x-y);
      const c=drawn[i].reduce((a,p)=>[a[0]+p[0]/drawn[i].length,a[1]-p[1]/drawn[i].length],[0,0]);
      for (const spot of [r.parts[29+i].center,c]) {
        const near=[...Array(22).keys()].sort((x,y)=>far(B.slotPose(x,q),spot)-far(B.slotPose(y,q),spot));
        assert.deepEqual(near.slice(0,2).sort((x,y)=>x-y),want);
        const [u,v,w]=near.map(x=>far(B.slotPose(x,q),spot));
        assert.ok(Math.abs(u-v)<.2 && w>2*v,"distances "+[u,v,w]);
      }
    });
  }
});
