// node test_dial_branches.js. Checks Dials against its printed triangles.
// A second solver reads only the exported discs and the pin radius.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","lettering","engrave","labels","core","dials","fastener","motion","dial-assembly"])
  require("./docs/"+name+".js");
const G=PuzzleGeometry, {engines:{dials},generate}=PuzzleLab;
const key=(a,b)=>a<b?a+" "+b:b+" "+a;

// The outline of a disc at mid height: every vertical wall, as segments.
// The bevels at the bed lie below it and only widen the slots.
function walls(part) {
  const {v,f}=G.assemble(part), zs=v.map(p=>p[2]);
  const mid=(Math.min(...zs)+Math.max(...zs))/2, out=[];
  for (const face of f) {
    const cut=[];
    for (let i=0;i<3;i++) {
      const a=v[face[i]],b=v[face[(i+1)%3]];
      if ((a[2]>mid)===(b[2]>mid)) continue;
      const t=(mid-a[2])/(b[2]-a[2]);
      cut.push([a[0]+t*(b[0]-a[0]),a[1]+t*(b[1]-a[1])]);
    }
    if (cut.length===2) out.push(cut);
  }
  return shape(out);
}
// Sort the segments into squares and rows, so that a query reads only a few.
const square=4;
function shape(segments) {
  const near=new Map(), rows=new Map();
  const put=(map,k,s)=>{ if (!map.has(k)) map.set(k,[]); map.get(k).push(s); };
  for (const s of segments) {
    const [[a,b],[c,d]]=s, cell=x=>Math.floor(x/square);
    for (let i=cell(Math.min(a,c)-square);i<=cell(Math.max(a,c)+square);i++)
      for (let j=cell(Math.min(b,d)-square);j<=cell(Math.max(b,d)+square);j++) put(near,i+" "+j,s);
    for (let j=Math.floor(Math.min(b,d));j<=Math.floor(Math.max(b,d));j++) put(rows,j,s);
  }
  return {segments,near,rows};
}
function distance([x,y],[[a,b],[c,d]]) {
  const u=c-a,v=d-b,t=Math.max(0,Math.min(1,((x-a)*u+(y-b)*v)/(u*u+v*v||1)));
  return Math.hypot(x-a-t*u,y-b-t*v);
}
// Distances beyond one square are reported as one square.
const room=(p,{near})=>(near.get(p.map(x=>Math.floor(x/square)).join(" "))??[])
  .reduce((m,s)=>Math.min(m,distance(p,s)),square);
function solid([x,y],{rows}) {
  let inside=false;
  for (const [[a,b],[c,d]] of rows.get(Math.floor(y))??[])
    if ((b>y)!==(d>y) && x<a+(c-a)*(y-b)/(d-b)) inside=!inside;
  return inside;
}
const turns=720, step=.25, polar=(r,i)=>[r*Math.sin(i*G.tau/turns),r*Math.cos(i*G.tau/turns)];

// The pin fits at a radius when its disc can be turned to an open angle.
// Discs turn independently, so a state is one open arc of every disc.
function arcs(segments,r,pin) {
  const open=G.range(turns).map(i=>{
    const p=polar(r,i);
    return !solid(p,segments) && room(p,segments)>pin;
  });
  const first=open.indexOf(false);
  if (first<0) return [new Set(G.range(turns))];
  const list=[];
  let now=null;
  for (let k=1;k<=turns;k++) {
    const i=(first+k)%turns;
    if (!open[i]) now=null;
    else { if (!now) list.push(now=new Set()); now.add(i); }
  }
  return list;
}
// Least radial travel from the starting holes to beyond the last rim.
function travel(discs,pin,reach) {
  const table=[], from=20, rows=Math.round((reach-from)/step), low=Math.round(2/step);
  for (let k=-low;k<=rows;k++) table.push(discs.map(d=>arcs(d,from+k*step,pin)));
  const meet=(a,b)=>{ for (const x of a) if (b.has(x)) return true; return false; };
  const home=table[low].map(list=>list.findIndex(a=>a.has(0)));
  assert.ok(home.every(i=>i>=0));
  let front=[[low,home]], far=0;
  const seen=new Set([low+":"+home]);
  while (front.length) {
    const next=[];
    for (const [k,at] of front) {
      if (k===table.length-1) return far*step;
      for (const q of [k-1,k+1]) if (table[q]) {
        let states=[[]];
        at.forEach((a,i)=>{
          const fits=table[q][i].flatMap((b,j)=>meet(table[k][i][a],b)?[j]:[]);
          states=states.flatMap(s=>fits.map(j=>[...s,j]));
        });
        for (const s of states) {
          const id=q+":"+s;
          if (!seen.has(id)) { seen.add(id); next.push([q,s]); }
        }
      }
    }
    front=next; far++;
  }
  return Infinity;
}

// Read a loose disc with no help from names, colors or poses.
function read(segments) {
  const clear=G.range(turns).map(i=>{
    const p=polar(20,i);
    return solid(p,segments)?0:room(p,segments);
  });
  const best=Math.max(...clear), i=clear.indexOf(best);
  const rivals=clear.filter((c,j)=>c>best-.3 && Math.min((j-i+turns)%turns,(i-j+turns)%turns)>8);
  assert.equal(rivals.length,0,"Only the starting hole is that wide.");
  const open=d=>!solid(polar(20,i+d*turns/30),segments);
  assert.notEqual(open(1),open(-1));
  return {angle:i/turns*360,up:open(1)};
}

function closed({v,f}) {
  const edges=new Map();
  for (const t of f) for (let i=0;i<3;i++) {
    const a=t[i],b=t[(i+1)%3], k=key(a,b);
    edges.set(k,(edges.get(k)??0)+(a<b?1:-1));
  }
  assert.ok([...edges.values()].every(n=>n===0));
}

let margin=Infinity, error=0;
for (const [level,size,seed] of [[0,1,42],[1,1,42],[2,1,42],[3,1,42],[1,0,7],[1,2,997]]) {
  const r=generate("dials",level,size,seed,{},"specs"), {params,fastener}=r.recipe;
  assert.equal(r.recipe.version,2);
  assert.ok(fastener && r.layout.branched && r.layout.tracks.every(dials.sound));
  for (const p of r.plate) { closed(p); assert.ok(p.volume>0 && G.bounds(p.v).lo[2]===0); }
  const n=params.discs, pin=params.diameter/2, home=r.walkthrough[0].parts;
  const flat=home.slice(0,n).map(walls), reach=20+r.layout.tracks[0].levels.at(-1)*params.pitch;
  // Replay every drawn frame between the real walls.
  const path=r.walkthrough;
  for (let s=1;s<path.length;s++) for (let k=0;k<=12;k++) {
    const parts=PuzzleMotion.pose(r,s,k/12), [x,y]=parts.at(-1).center;
    flat.forEach((segments,i)=>{
      const a=home[i].rotate-parts[i].rotate, c=Math.cos(a), t=Math.sin(a);
      const p=[x*c-y*t,x*t+y*c];
      assert.ok(!solid(p,segments),"The pin runs into a disc.");
      margin=Math.min(margin,room(p,segments)-pin);
    });
  }
  const end=path.at(-1).parts.at(-1).center;
  assert.ok(Math.hypot(end[0],end[1])>20+r.layout.tracks[0].levels.at(-1)*params.pitch-1);
  // The mesh solver may cut each reversal short by the play in the slot.
  const least=travel(flat,pin,reach+2*step)/params.pitch;
  error=Math.max(error,Math.abs(least-r.metric[0]));
  console.log("Level",level,"size",size,"crossings",r.metric[0],"from the mesh",least.toFixed(2),"turns",r.difficulty.value);
  // A pin wider than the slot never gets out.
  assert.equal(travel(flat,pin+params.gap,reach+2*step),Infinity);
  // Drop test: tumbled discs give back their top face and starting hole.
  flat.forEach((segments,i)=>{
    const turn=1.1*(i+1), c=Math.cos(turn), t=Math.sin(turn);
    for (const flip of [1,-1]) {
      const loose=shape(segments.segments.map(s=>s.map(([x,y])=>[flip*(x*c-y*t),x*t+y*c])));
      assert.equal(read(loose).up,flip===1);
    }
  });
}
console.log("Least clearance",margin.toFixed(3),"mm, largest crossing difference",error.toFixed(2));
// Every route between the same two ends has the same parity of crossings,
// so a difference below two proves that no shorter route exists.
assert.ok(margin>.15 && error<2);

// At one size each level needs more crossings and more turns than the last.
const seen=new Set();
for (const seed of [3,42,999999]) {
  let last=[0,0];
  for (let level=0;level<4;level++) {
    const r=dials.build(dials.defaults(level,1),level,seed);
    assert.ok(r.metric[0]>last[0] && r.difficulty.value>last[1]);
    last=[r.metric[0],r.difficulty.value];
    assert.ok(r.secondary[0]>0);
    assert.deepEqual(r.layout,dials.build(dials.defaults(level,1),level,seed).layout);
    for (const t of r.layout.tracks) {
      const id=JSON.stringify(t);
      assert.ok(!seen.has(id));
      seen.add(id);
    }
  }
}

// The thinnest wall through the solid, measured straight across from each edge.
function thinnest(shape) {
  let least=Infinity;
  for (const [a,b] of shape.segments) {
    const m=[(a[0]+b[0])/2,(a[1]+b[1])/2], l=Math.hypot(b[0]-a[0],b[1]-a[1]);
    let d=[(b[1]-a[1])/l,(a[0]-b[0])/l];
    if (!solid([m[0]+d[0]*.01,m[1]+d[1]*.01],shape)) d=d.map(x=>-x);
    for (const [p,q] of shape.segments) {
      const e=[q[0]-p[0],q[1]-p[1]], det=d[1]*e[0]-d[0]*e[1];
      if (Math.abs(det)<1e-9) continue;
      const v=[p[0]-m[0],p[1]-m[1]], t=(v[1]*e[0]-v[0]*e[1])/det, u=(d[0]*v[1]-d[1]*v[0])/det;
      if (t>1e-4 && u>=0 && u<=1) least=Math.min(least,t);
    }
  }
  return least;
}
const thin=[[0,{}],[0,{diameter:3.8,gap:.5}],[1,{}],[2,{}]].map(([size,extra])=>{
  const r=dials.build({...dials.defaults(1,size),...extra},1,42);
  return Math.min(...r.parts.slice(0,2).map(p=>thinnest(walls(p))));
});
console.log("Thinnest walls",thin.map(x=>x.toFixed(2)).join(", "),"mm");
assert.ok(thin.every(x=>x>1.2));

// Every move in Try it stays inside the real walls, and a refused move would
// not. The suggested route wins, and no gates stand in line at the start.
const {practice}=dials;
for (const [level,seed] of [[0,3],[1,42],[3,7]]) {
  const r=generate("dials",level,1,seed), {tracks}=r.layout, n=tracks.length;
  const home=r.walkthrough[0].parts, flat=home.slice(0,n).map(walls), pin=r.recipe.params.diameter/2;
  const before=JSON.stringify(r.layout), actions=[{slide:1},{slide:-1},...tracks.flatMap((_,disc)=>[{disc,turn:1},{disc,turn:-1}])];
  const free=(from,to)=>PuzzleGeometry.range(13).every(k=>{
    const parts=PuzzleMotion.pose({recipe:r.recipe,walkthrough:[from,to]},1,k/12), [x,y]=parts.at(-1).center;
    return flat.every((shape,i)=>{
      const a=home[i].rotate-parts[i].rotate, c=Math.cos(a), t=Math.sin(a), p=[x*c-y*t,x*t+y*c];
      return !solid(p,shape) && room(p,shape)>=pin;
    });
  });
  const exits=tracks.map(t=>t.spokes.find(s=>s.outer<0).tick);
  exits.forEach((a,i)=>exits.slice(i+1).forEach(b=>assert.ok(Math.abs(((a-b)%24+36)%24-12)>=4)));
  let state=practice.start(tracks), refused=0;
  const route=practice.route(tracks,state);
  for (const move of route) {
    assert.ok(!practice.solved(state));
    const from=practice.frame(r,state,"");
    for (const action of actions) {
      const {state:next,why}=practice.act(tracks,state,action);
      if (!why) { assert.ok(free(from,practice.frame(r,next,""))); continue; }
      refused++;
      assert.equal(next,state);
      const wrong={...state,heading:state.heading.map((h,i)=>h+(i===action.disc?2*action.turn:0)),level:state.level+(action.slide||0)};
      assert.ok(!free(from,practice.frame(r,wrong,"")),"Try it refuses a move that the parts allow.");
    }
    state=practice.act(tracks,state,move).state;
  }
  assert.ok(practice.solved(state) && refused>0);
  assert.equal(JSON.stringify(r.layout),before);
  const [end,goal]=[practice.frame(r,state,"").parts,r.walkthrough.at(-1).parts].map(p=>p.at(-1).center);
  end.forEach((x,i)=>assert.ok(Math.abs(x-goal[i])<1e-9));
  console.log("Try it, level",level,"takes",route.length,"moves.");
}

// The kit lies on 220 mm beds with room between parts. Compare the filled
// shapes on a 1 mm grid, without using the outlines of the packer.
function shadow(p) {
  const cells=new Set();
  for (const f of p.f) {
    const [a,b,c]=f.map(i=>p.v[i]), area=(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
    if (Math.abs(area)<1e-9) continue;
    const xs=[a,b,c].map(q=>q[0]), ys=[a,b,c].map(q=>q[1]);
    for (let x=Math.ceil(Math.min(...xs));x<=Math.max(...xs);x++) for (let y=Math.ceil(Math.min(...ys));y<=Math.max(...ys);y++) {
      const side=(p,q)=>((q[0]-p[0])*(y-p[1])-(q[1]-p[1])*(x-p[0]))/area;
      if (side(a,b)>=0 && side(b,c)>=0 && side(c,a)>=0) cells.add(x*1000+y);
    }
  }
  return cells;
}
for (const [level,size,seed,beds] of [[0,0,42,1],[1,0,7,1],[0,1,3,1],[1,1,42,1],[2,0,42,2],[2,1,42,2],[3,1,42,3],[3,2,7,3]]) {
  const r=generate("dials",level,size,seed,{},"name");
  assert.ok(r.plates.length<=beds,"Dials needs "+r.plates.length+" beds at level "+level+", size "+size);
  assert.deepEqual(r.plates.flat().map(p=>p.name).sort(),r.parts.map(p=>p.name).sort());
  if (r.plates.length===1) assert.equal(r.plate,r.plates[0]);
  for (const bed of r.plates) {
    const {lo,size:s}=G.bounds(bed.flatMap(p=>p.v)), shapes=bed.map(shadow);
    assert.ok(Math.min(...lo)>=0 && lo[0]+s[0]<=216.001 && lo[1]+s[1]<=216.001);
    shapes.forEach((a,i)=>shapes.slice(i+1).forEach(b=>{
      for (const c of a) for (let x=-2;x<=2;x++) for (let y=-2;y<=2;y++) assert.ok(!b.has(c+1000*x+y),"Parts crowd each other on the bed.");
    }));
  }
}

// A saved link to the first design still opens that design.
const old=generate("dials",1,1,42,{},"name",undefined,true);
assert.equal(old.recipe.version,1);
assert.ok(!old.layout.branched && old.layout.tracks[0].ticks);
console.log("Dials branches, clearances, levels and setup cues passed.");
