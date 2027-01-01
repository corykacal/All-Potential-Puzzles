// node test_relay_reset.js. Recover a setup from loose float32 plate meshes.
// Parts have settled flat, either side up. No impact or friction simulation.
"use strict";
const assert=require("node:assert/strict");
for (const name of ["geometry","lettering","engrave","core","wire","relay","relay-motion","relay-token"])
  require("./docs/"+name+".js");
const G=PuzzleGeometry, {sin,cos,hypot}=Math, degree=G.tau/360;
const near=(a,b)=>Math.abs(a-b)<.001;
const rotate=(x,y,t)=>[x*cos(t)-y*sin(t),x*sin(t)+y*cos(t)];

function scatter(plate,trial) {
  const random=PuzzleLab.random(trial+521);
  const bag=plate.map(({v,f},i)=>{
    const t=random(360)*degree, sign=(trial+i)%2?1:-1;
    const dx=random(500), dy=random(500);
    const points=v.map(([x,y,z])=>[...rotate(x+dx,sign*(y+dy),t),sign*z]);
    const {lo,hi,size}=G.bounds(points);
    const faces=f.map(face=>face.map(j=>points[j]));
    // The token has a shallow inset on just one face. The wires have
    // planar triangles only on their clipped underside.
    const up=size[2]<4 ? !points.some(p=>near(p[2],lo[2]+.6)) :
      faces.some(tri=>tri.every(p=>near(p[2],lo[2])));
    for (const p of points) {
      p[0]-=(lo[0]+hi[0])/2;
      p[1]=(p[1]-(lo[1]+hi[1])/2)*(up?1:-1);
      p[2]=up?p[2]-lo[2]:hi[2]-p[2];
    }
    return {points,faces,size};
  });
  for (let n=bag.length;n>1;n--) {
    const j=random(n);
    [bag[j],bag[n-1]]=[bag[n-1],bag[j]];
  }
  return bag;
}

// Project triangles into XY. Ignore vertical walls with zero projected area.
function projection(faces) {
  const edge=([a,b],[c,d],x,y)=>(c-a)*(y-b)-(d-b)*(x-a);
  const triangles=faces.filter(([a,b,c])=>Math.abs(edge(a,b,...c))>1e-7);
  return (x,y)=>triangles.some(([a,b,c])=>{
    if (x<Math.min(a[0],b[0],c[0]) || x>Math.max(a[0],b[0],c[0])) return false;
    const s=edge(a,b,x,y),t=edge(b,c,x,y),u=edge(c,a,x,y);
    return Math.min(s,t,u)>=-1e-6 || Math.max(s,t,u)<=1e-6;
  });
}
function readToken({faces,size}) {
  const dark=projection(faces.filter(f=>f.every(p=>near(p[2],size[2]-.6))));
  // The longest edge on the blank side is a straight edge of the square.
  const back=faces.filter(f=>f.every(p=>near(p[2],0)));
  const [u,v]=back.flatMap(f=>f.map((p,i)=>G.sub(f[(i+1)%3],p)))
    .reduce((a,b)=>hypot(...a)>hypot(...b)?a:b);
  for (const i of G.range(4)) {
    const angle=Math.atan2(v,u)+i*Math.PI/2;
    const ink=(x,y)=>dark(...rotate(.46*x,.46*(73-y),angle));
    const text=(s,y)=>PuzzleLettering.raster(s).every((row,j)=>
      [...row].every((c,k)=>ink(k-(row.length-1)/2,y+j)===(c==="#")));
    if (!text("RELAY",0)) continue;
    const legend=text("DOT = START",107)?107:118;
    assert.ok(text("DOT = START",legend) && text("UPRIGHT / GAP TO HUB",legend+11)
      && text("REVERSE TO RESET",legend+22));
    const [cy,R]=legend===107?[64,38]:[70,43];
    return (r,t,side=0,extra=0)=>{ const [x,y]=rotate(r*R+extra,side,t); return ink(x,cy-y); };
  }
  assert.fail("Cannot orient the token by its lettering");
}

// Three extreme points on the wire crowns determine the outer circle even
// when a gate breaks its silhouette. Heights and radii come from the mesh.
function wire({points,size}) {
  const crown=points.filter(p=>near(p[2],size[2]));
  const extreme=(axis,dir)=>crown.reduce((a,b)=>dir*a[axis]>dir*b[axis]?a:b);
  const [x,y]=extreme(0,1), [u,v]=G.sub(extreme(1,1),[x,y,0]), [s,t]=G.sub(extreme(1,-1),[x,y,0]);
  const d=2*(u*t-v*s), a=u*u+v*v, b=s*s+t*t;
  const cx=x+(a*t-b*v)/d, cy=y+(b*u-a*s)/d;
  const polar=crown.map(([X,Y])=>[hypot(X-cx,Y-cy),Math.atan2(Y-cy,X-cx)]);
  const rails=new Set(polar.map(([r])=>r.toFixed(2))).size;
  return {cx,cy,rails,R:hypot(x-cx,y-cy),angles:polar.map(p=>p[1]).sort((a,b)=>a-b)};
}

function recover(bag) {
  const token=bag.find(p=>p.size[2]<4), ink=readToken(token);
  const [frame,ring]=bag.filter(p=>p!==token).sort((a,b)=>b.size[0]-a.size[0]);
  const {cx,cy,rails,R}=wire(frame), pitch=R/rails;
  const {R:L,angles,cx:ox,cy:oy}=wire(ring);
  assert.ok(near(2*L,R));
  const gaps=angles.map((a,i)=>(angles[i+1]??angles[0]+G.tau)-a);
  const gap=Math.max(...gaps), split=angles[gaps.indexOf(gap)]+gap/2;
  assert.ok(gaps.filter(a=>a>gap/2).length===1);

  // Sweep a circle crossing the uncut roots of the spokes. Match all
  // possible alignments to the token, checking every intact and open gate.
  const bed=projection(frame.faces.filter(f=>f.every(p=>near(p[2],0))));
  const beam=G.range(360).map(i=>bed(cx+1.2*pitch*cos(i*degree),cy+1.2*pitch*sin(i*degree)));
  const axes=[];
  for (let i=0;i<360;i++) if (beam[i] && !beam.at(i-1)) {
    let j=i;
    while (beam[(j+1)%360]) j++;
    axes.push((i+j)*degree/2);
  }
  const n=axes.length, step=G.tau/n, gates=[], pockets=[];
  assert.ok(n===3 || n===4);
  const cell=(k,j)=>k===0?"hub":k===rails?"out":k*n+(j+n)%n;
  for (let k=1;k<=rails;k++) for (let j=0;j<n;j++)
    gates.push([k,(j+.5)*step,cell(k-1,j),cell(k,j)]);
  for (let k=1;k<rails;k++) for (let j=0;j<n;j++) {
    gates.push([k+.5,j*step,cell(k,j-1),cell(k,j)]);
    if (ink((k+.5)/rails,(j+.5)*step)) pockets.push([(k+.5)*pitch,(j+.5)*step,cell(k,j)]);
  }
  const cuts=gates.flatMap(([r,t],i)=>ink(r/rails,t)?[]:[i]);
  const solid=projection(frame.faces);
  const matches=axes.filter(a=>gates.every(([r,t],i)=>
    solid(cx+r*pitch*cos(t+a),cy+r*pitch*sin(t+a))===!cuts.includes(i)));
  assert.equal(matches.length,1,"Ambiguous or mismatched frame");
  assert.equal(pockets.length,1);
  const [r,t,start]=pockets[0];
  // Search from outside through only the openings read back from the kit.
  const paths=new Map([["out",[]]]);
  for (const [here,path] of paths) for (const i of cuts) {
    const [,,a,b]=gates[i];
    if (a!==here && b!==here) continue;
    const next=a===here?b:a;
    if (!paths.has(next)) paths.set(next,[...path,i]);
  }
  assert.ok(paths.has(start),"No threading route to the dot");
  // The arrowhead is wider than the tail and lies closer to the hub.
  const width=s=>G.range(11).filter(i=>ink(1,t,i-5,s)).length;
  assert.ok(width(8)>=5 && width(12)>0 && width(12)<=3);

  // Turn the measured split onto the inward radius and stand its plane up.
  // This reconstructs the target pose, not a way to insert a loose ring.
  const tube=Math.max(...ring.points.map(([x,y])=>hypot(x-ox,y-oy)))-L;
  const upright=ring.points.map(([x,y,z])=>{
    const [u,v]=rotate(x-ox,y-oy,-split);
    return [...rotate(r+L-u,z-ring.size[2]+tube,t),v];
  });
  return {cuts,r,t,upright,reset:paths.get(start)};
}

// Compare all points independently of ordering or assembly metadata.
function samePose(actual,expected) {
  const byX=(a,b)=>a[0]-b[0];
  expected.sort(byX);
  assert.equal(actual.length,expected.length);
  let left=0;
  for (const [x,y,z] of actual.sort(byX)) {
    while (left<expected.length && expected[left][0]<x-.001) left++;
    let i=left;
    while (i<expected.length && near(x,expected[i][0]) &&
      !(near(y,expected[i][1]) && near(z,expected[i][2]))) i++;
    assert.ok(i<expected.length && near(x,expected[i][0]),"Incorrect split-ring pose");
  }
}
const cases=[[0,{sectors:3,crossings:3,pitch:18}],[1,{crossings:5}],
  [2,{rails:3,crossings:9}],[3,{rails:4,crossings:13,pitch:30}],
  [2,{rails:3,sectors:3,crossings:7}],[3,{rails:4,sectors:3,crossings:10}]];
for (const [index,[level,params]] of cases.entries()) for (const trial of [0,1]) {
  const result=PuzzleLab.generate("relay",level,1,42,params,trial?"specs":"name");
  const bag=scatter(result.plate,trial+2*index);
  const {cuts,r,t,upright,reset}=recover(bag);
  const {motions}=result.layout;
  assert.deepEqual(cuts,result.layout.cuts);
  assert.deepEqual(reset,result.layout.route.slice().reverse());
  assert.ok(near(r,motions[0][0]) && near(t,motions[0][1]));
  samePose(upright,G.assemble(result.walkthrough[0].parts[1]).v);
  if (level===1 && !trial) {
    // A different five-crossing frame has identical rail and spoke counts.
    const other=scatter(PuzzleLab.generate("relay",1,1,43,params,"name").plate,73);
    const wrong=bag.filter(p=>p.size[2]>=4).concat(other.filter(p=>p.size[2]<4));
    assert.throws(()=>recover(wrong),/mismatched frame/);
  }
}
console.log("Relay gate alignment, rethreading order, start pocket and inward split recovered from shuffled meshes.");
