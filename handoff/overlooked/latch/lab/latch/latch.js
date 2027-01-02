// A printed latch that clicks in by itself and comes out only while a button is held in.
//
//   node lab/latch/latch.js coupon.stl [--set gap=.4]    writes all five parts on one plate
//
// Seen from above, in mm. The pawl turns about a post at the origin. The latch slides along x from 0
// (out) to `stroke` (in). The button slides along -y from 0 (out) to `press` (in). All moving parts lie
// in one layer, so this plan is the whole mechanism and everything prints flat without supports.
// README.md says what each part does and what was checked.
"use strict";
const path=require("node:path"),fs=require("node:fs");
for (const f of ["geometry","solid"]) require(path.join(__dirname,"../../docs",f+".js"));
const G=PuzzleGeometry,S=PuzzleSolid,{union,difference,intersection,rect,disc,transform,layers,stack}=S;

const standard={
  gap:.35,       // air on each side of every sliding face, also above and below
  stroke:10,     // travel of the latch
  press:6,       // travel of the button
  tooth:2.2,     // height of the tooth on the latch
  ramp:35,       // slope of its front, degrees
  land:1.2,      // length of its flat top
  rear:13,       // where its steep face stands while the latch is out
  arm:20,        // from the post to the steep face of the pawl
  edge:-9.5,     // the side of the latch on which the pawl rests
  wide:9,        // width of the latch
  high:6,        // thickness of latch, button and pawl
  plate:1.2,     // floor and lid
  leaf:1.6,      // thickness of the spring
  root:-18,      // where the spring leaves the tail of the pawl
  touch:18,      // where it leans on the wall
  preload:.6,    // how far it is bent while the pawl is down
  pin:1.75       // the owner's pin is a piece of filament
};
const rad=a=>a*Math.PI/180, box=p=>G.bounds(p.flat().map(q=>[...q,0]));
// Width across the flats.
const hexagon=(x,y,w)=>[Array.from({length:6},(_,i)=>{ const t=(i+.5)*Math.PI/3,r=w/Math.sqrt(3); return [x+r*Math.cos(t),y+r*Math.sin(t)]; })];

function design(set={}) {
  for (const k of Object.keys(set)) if (!(k in standard)) throw Error("Unknown size "+k);
  const o={...standard,...set},g=o.gap,slope=Math.tan(rad(o.ramp)),crest=o.edge+o.tooth;
  const wall=2.4,post=3,bore=post+.3,boss=5.8,low=boss+1.2,top=low+o.leaf,inner=top+1-o.preload;
  const toe=o.rear+o.land+o.tooth/slope,end=toe+.4;      // where the tooth and the latch end while it is out
  const x0=-26,x1=end+o.stroke,y0=o.edge-o.wide-g,handle=x0-wall-o.stroke-7;

  // Latch: a bar with one tooth. Its blunt end meets the wall when it is in.
  const latch=union(rect(handle,o.edge-o.wide,end,o.edge),rect(handle,o.edge-o.wide-2,handle+4,o.edge+2),
    [[[o.rear,o.edge-1],[o.rear,crest],[o.rear+o.land,crest],[toe,o.edge],[toe,o.edge-1]]]);

  // Pawl: a rocker on a post. The tip drops behind the tooth and the button pushes the tail.
  const tip=o.edge+.05,flat=1.6,under=crest+.7,hole=[13.4,-3.2];
  const body=difference(union(disc(0,0,boss,72),
    [[[3,5],[-3,-5],[o.arm-flat-(under-tip)/slope,under],[o.arm-flat,tip],[o.arm,tip],[o.arm,-1.2],[o.arm-2,.2]]],
    [[[-22,-1.6],[0,-4.6],[0,4.6],[o.root,low],[o.root,top],[-22,top]]]),disc(0,0,bore,72),disc(...hole,(o.pin+.4)/2,24));
  // The spring is a beam held at its root and pushed at its nub. `bend` is the push in mm.
  const L=o.touch-o.root;
  function spring(bend) {
    const y=x=>{ const u=Math.max(0,x-o.root); return -bend*(u<L?(3*L*u*u-u**3)/(2*L**3):1+1.5*(u-L)/L); };
    const xs=Array.from({length:25},(_,i)=>o.root-1+(L+1.6)*i/24);
    return union([[...xs.map(x=>[x,low+y(x)]),...xs.map(x=>[x,top+y(x)]).reverse()]],disc(o.touch,top+y(o.touch),1,24));
  }
  // The bend that keeps the nub on the wall when the pawl has turned by `turn`. Turn 0 is down.
  const bend=turn=>{
    let a=0,b=12;
    for (let i=0;i<40;i++) { const m=(a+b)/2; if (o.touch*Math.sin(turn)+(top-m)*Math.cos(turn)+1>inner) a=m; else b=m; }
    return b;
  };
  const pawl=turn=>transform(union(body,spring(bend(turn))),{rotate:turn});

  // Button: a blunt nose for the tail, a collar that keeps it in the box, a cap that stops it.
  const nose=top+3,collar=nose+1.6,roof=collar+2.5,bx=-21;
  const button=union(rect(bx-.6,nose,bx+2.6,collar+1),rect(bx-4.5,collar,bx+3.8,collar+2.4),
    rect(bx-3,collar+1,bx+3,roof+wall+o.press+1),rect(bx-4.5,roof+wall+o.press,bx+4.5,roof+wall+o.press+4));

  // Box. The rib guides the latch, and its end stops the tooth when the latch is pulled out.
  const rib=rect(x0-1,o.edge+g,o.rear-.05,o.edge+g+1.9);
  const room=union(rect(x0,y0,x1,o.edge+g),difference(rect(x0,o.edge+g-1,x1,inner),rib),rect(x0,inner-1,bx+5,roof));
  const gates=union(rect(x0-wall-1,y0,x0+1,o.edge+g),rect(bx-3-g,roof-1,bx+3+g,roof+wall+1));
  const pegs=[[x0+4,y0-wall-1.6],[x1-2,y0-wall-1.6],[x1-2,inner+wall+1.6],[bx+10.5,inner+wall+1.6]],ear=3.8;
  const outline=union(rect(x0-wall,y0-wall,x1+wall,inner+wall),rect(x0-wall,inner-1,bx+5+wall,roof+wall),...pegs.map(([x,y])=>disc(x,y,ear,40)),
    ...pegs.map(([x,y],i)=>rect(x-ear,i<2?y:y-3.2,x+ear,i<2?y+3.2:y)));
  const d={...o,slope,crest,wall,post,bore,boss,low,top,inner,toe,end,x0,x1,y0,handle,tip,hole,L,nose,roof,bx,pegs,
    latch,body,spring,bend,pawl,button,room,outline,walls:union(difference(outline,room,gates),disc(0,0,post,64))};
  const hits=(a,b)=>S.area(intersection(a,b));
  // The least turn of the pawl, from `from` on, that clears the latch at x and the button at y.
  d.turn=(x,y=0,from=0)=>{
    const a=transform(latch,{dx:x}),b=transform(button,{dy:-y}),other=union(a,b),free=t=>hits(transform(body,{rotate:t}),other)<1e-4;
    if (free(from)) return from;
    let lo=from,hi=from+.002; while (!free(hi)) { lo=hi; hi+=.004; if (hi>.4) throw Error("The pawl jams at "+x+", "+y); }
    for (let i=0;i<12;i++) { const m=(lo+hi)/2; if (free(m)) hi=m; else lo=m; }
    return hi;
  };
  d.open=d.turn(0,o.press);                               // turn while the button is in
  d.rise=t=>o.arm*Math.sin(t)+tip*Math.cos(t)-tip;        // how far that lifts the tip
  const c=Math.cos(d.open),s=Math.sin(d.open);
  d.hang=[hole[0]*c-hole[1]*s,hole[0]*s+hole[1]*c];       // the pin goes here while the button is in
  return d;
}

/* ---------- solids ---------- */

const level=d=>d.plate+d.gap;                             // underside of the moving parts
const flip=region=>region.map(l=>l.map(([x,y])=>[x,-y]).reverse());
function solids(d) {
  const T=d.high,storey=T+2*d.gap,h=d.plate,bar=region=>stack([{region,z0:0,z1:T,c0:.4}]);
  const ribs=(x,y)=>union(...[0,1,2].map(k=>{ const t=k*2*Math.PI/3,c=Math.cos(t),s=Math.sin(t); return [[[1.5,-.9],[2.1,-.3],[2.1,.3],[1.5,.9]].map(([a,q])=>[x+a*c-q*s,y+a*s+q*c])]; }));
  const pinned=disc(...d.hang,(d.pin+.4)/2,24);
  const tray=layers([{region:difference(d.outline,pinned),z0:0,z1:h},
    {region:d.walls,z0:h,z1:h+storey-5.4},{region:difference(d.walls,...d.pegs.map(([x,y])=>hexagon(x,y,4))),z0:h+storey-5.4,z1:h+storey},
    {region:disc(0,0,d.post,64),z0:h+storey-1,z1:h+storey+1}]);
  // The test print has windows, so that the click can be seen and less plastic is used.
  const windows=union(rect(16.2,d.edge-5,d.x1-1.5,d.inner-3),rect(d.x0+5,d.y0+2,11,d.edge-1.5),rect(-13,6.6,17,d.inner-.6));
  const lid=layers([{region:flip(difference(d.outline,pinned,windows,disc(0,0,d.post+.2,64))),z0:0,z1:h},
    ...d.pegs.flatMap(([x,y])=>[{region:hexagon(x,-y,3.66),z0:h-.4,z1:h+4.8},{region:flip(ribs(x,y)),z0:h-.4,z1:h+3.6}])]);
  return {Tray:tray,Lid:lid,Latch:bar(d.latch),Button:bar(d.button),Pawl:pawlSolid(d)};
}
// Without an argument the spring is straight, as printed. Otherwise the pawl stands at `turn`.
// Only the body has a cut foot. The spring touches nothing with its sides.
function pawlSolid(d,turn) {
  const t=turn||0,spring=d.spring(turn===undefined?0:d.bend(t)),foot=S.offset(d.body,-.3,12);
  const put=r=>transform(r,{rotate:t});
  return layers([{region:put(union(foot,spring)),z0:0,z1:.4},{region:put(union(d.body,spring)),z0:.4,z1:d.high}]);
}
const paint={Tray:"#3b6c91",Lid:"#528fb5",Latch:"#eeaa3d",Button:"#dd7152",Pawl:"#2a9b8c"};
// Parts as they print, each with its place in the finished latch.
function parts(d) {
  const all=solids(d),z=level(d);
  return Object.entries(all).map(([name,mesh])=>{
    const {lo,size}=G.bounds(mesh.v),mid=lo.map((x,i)=>x+size[i]/2);
    if (name==="Lid") { mid[1]=-mid[1]; mid[2]=d.plate+d.high+2*d.gap+d.plate-size[2]/2; }
    else if (name!=="Tray") mid[2]+=z;
    return G.part(name,mesh,paint[name],mid,0,name==="Lid");
  });
}
// The finished latch with the latch at x, the button at y and the pawl turned by `turn`.
function posed(d,x,y,turn=d.turn(x,y)) {
  const z=level(d),move=(p,dx,dy)=>({...p,v:p.v.map(q=>[q[0]+dx,q[1]+dy,q[2]])});
  return parts(d).map(p=>{
    const w=G.assemble(p),base={name:p.name,color:p.color,v:w.v,f:w.f};
    if (p.name==="Latch") return move(base,x,0);
    if (p.name==="Button") return move(base,0,-y);
    if (p.name==="Pawl") { const m=pawlSolid(d,turn); return {...base,v:m.v.map(q=>[q[0],q[1],q[2]+z]),f:m.f}; }
    return base;
  });
}

/* ---------- forces ---------- */

// E in N/mm2. Friction of printed PLA on steel was measured between 0.1 and 0.5, see the note.
const stiff={PLA:[2600,3050],PETG:[1650,1900]};
function spring(d,turn,E) {
  const b=d.bend(turn),force=E*d.high*d.leaf**3*b/(4*d.L**3);
  const lever=d.touch*Math.cos(turn)-(d.top-b)*Math.sin(turn);
  return {bend:b,strain:1.5*d.leaf*b/d.L**2,force,torque:force*lever};
}
// Push on the latch that lifts the pawl over the tooth, at the top of the ramp.
function click(d,E,mu) {
  const t=d.turn(d.arm-1.6-d.rear-d.land-.05),{torque}=spring(d,t,E),a=rad(d.ramp)-t,px=(d.arm-1.6)*Math.cos(t)-d.tip*Math.sin(t),py=(d.arm-1.6)*Math.sin(t)+d.tip*Math.cos(t);
  // Push N across the ramp and friction mu N along it, on the pawl.
  const fx=Math.sin(a)+mu*Math.cos(a),fy=Math.cos(a)-mu*Math.sin(a),N=torque/(px*fy-py*fx);
  return N*(fx+mu*fy);
}
// Turning the pawl out while the latch is pulled with F newtons costs this much at the button.
function pressUnderPull(d,F,E,mu) {
  const t=spring(d,0,E).torque,y=(d.tip+d.crest)/2;
  return (t+F*(-y)+mu*F*d.arm)/(-d.bx-2);
}
// How far the steep face may lean before a hard pull pushes the pawl out, without any friction.
const safeLean=d=>Math.atan2(-(d.tip+d.crest)/2,d.arm)*180/Math.PI;

module.exports={design,standard,solids,parts,posed,pawlSolid,level,spring,click,pressUnderPull,safeLean,stiff,box,G,S};

if (require.main===module) {
  const args=process.argv.slice(2),set={}; let out;
  for (let i=0;i<args.length;i++) if (args[i]==="--set") { const [k,v]=args[++i].split("="); set[k]=+v; } else out=args[i];
  if (!out) { console.error("Name the file to write, for example: node lab/latch/latch.js coupon.stl"); process.exit(1); }
  const plate=G.plate(parts(design(set)));
  fs.writeFileSync(out,Buffer.from(G.stl(plate)));
  const {size}=G.bounds(plate.flatMap(p=>p.v));
  console.log("Wrote "+out+", "+size.map(x=>x.toFixed(1)).join(" x ")+" mm, "+(plate.reduce((s,p)=>s+p.volume,0)/1000).toFixed(1)+" cm3 if solid.");
}
