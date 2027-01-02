// Printed parts for the gear maze, in mm. Tray, wheels and puck print as they
// stand. Discs and pins print upside down. Overhangs are 45 degree steps.
// Wheel and disc are separate: a wheel's teeth reach under its neighbour's
// disc, so one-piece gears could not be dropped in one at a time.
(() => {
  "use strict";
  if (!globalThis.PuzzleSolid && typeof require==="function") require("../lib/solid.js");
  const {disc,rect,union,difference,transform,layers}=PuzzleSolid;
  const range=n=>Array.from({length:n},(_,i)=>i), M=3, pressure=25*Math.PI/180;
  const step=.25, slope=9, kinds=[12,15,16,18,20,24];
  const z={floor:2.4,gear:2.8,teeth:6.8,shelf:6.6,puck:6.9,lip:9,boss:10.4,top:12.6,groove:.8};
  const puck={flange:5.2,stem:2.9,knob:6}, rim=.25;
  const post=5.2, bearing=.15, play=.2, fit=.08;   // radial, tooth, key
  const wait=6;                    // puck centre past the pitch circle at the start
  const shank=2.4, bore=2.6, lug=3.8, head=6.6;
  const boss=t=>M*t/2-9;

  // One involute gear, a tooth centred on angle 0. Play is taken off the
  // tooth thickness at the pitch circle.
  function teeth(t) {
    const R=M*t/2, base=R*Math.cos(pressure), tip=R+M*.95, root=R-M*1.2;
    const inv=r=>{ const a=Math.acos(Math.min(1,base/r)); return Math.tan(a)-a; };
    const half=r=>(Math.PI/2*M-play)/(2*R)+inv(R)-inv(Math.max(r,base));
    const lo=Math.max(root,base), flank=range(9).map(i=>lo+(tip-lo)*i/8);
    const polar=(r,a)=>[r*Math.cos(a),r*Math.sin(a)], loop=[];
    for (const k of range(t)) {
      const c=2*Math.PI*k/t;
      if (root<base-.01) loop.push(polar(root,c-half(base)));
      for (const r of flank) loop.push(polar(r,c-half(r)));
      for (const r of flank.toReversed()) loop.push(polar(r,c+half(r)));
      if (root<base-.01) loop.push(polar(root,c+half(base)));
      loop.push(polar(root,c+Math.PI/t));
    }
    return [loop];
  }
  // Timing lines. At home a groove runs from each axle to each neighbour's
  // axle, straight across the mesh. One tooth out breaks the line by 9.4 mm.
  const marks=(layout,k)=>layout.links.flatMap(e=>e.a===k?[e.angle]:e.b===k?[e.angle+180]:[]);
  const line=(a,from,to,w=1)=>transform(rect(from,-w,to,w),{rotate:a*Math.PI/180});
  // Two keys. Their spacing differs for every tooth count, so a disc fits one
  // wheel, one way round.
  const keys=(t,grow)=>[0,60+20*kinds.indexOf(t)].map(a=>line(a,boss(t)-1.8-grow,boss(t)+1.5,1.5+grow));

  function wheel(layout,k) {
    const g=layout.gears[k], tooth=2*Math.PI*(g.grid/360+(g.dir<0?.5:0))/g.t, hole=disc(0,0,post+bearing);
    const plate=difference(transform(teeth(g.t),{rotate:tooth}),hole), B=boss(g.t);
    const hub=difference(disc(0,0,B),...keys(g.t,0),hole);
    return {name:"Wheel "+g.t,color:PuzzleLab.colors[2],mesh:layers([
      {z0:z.gear,z1:z.teeth-z.groove,region:plate},
      {z0:z.teeth-z.groove,z1:z.teeth,region:difference(plate,...marks(layout,k).map(a=>line(a,B+.6,M*g.t/2+4)))},
      {z0:z.teeth,z1:z.boss,region:hub}])};
  }
  function cover(layout,k,p) {
    const g=layout.gears[k], R=M*g.t/2, B=boss(g.t), wide=puck.flange+p.clearance;
    const spots=g.pockets.map(U=>U/g.t*Math.PI/180), full=disc(0,0,R-rim,144);
    const cut=reach=>spots.map(a=>disc(R*Math.cos(a),R*Math.sin(a),reach,48));
    const well=difference(disc(0,0,B+fit),...keys(g.t,-fit)), eye=disc(0,0,post+.4);
    const reach=h=>h<z.lip-1e-9?wide:wide-Math.min(slope,Math.round((h-z.lip)/step)+1)*step;
    // Past a pocket near the rim, drop the crumb of groove left beyond it.
    const lines=marks(layout,k).map(a=>difference(line(a,head+1,R+1),...cut(wide-slope*step+1.2))
      .filter(loop=>Math.min(...loop.map(q=>Math.hypot(...q)))<head+1.5));
    const edges=[z.teeth+.05,...range(slope+1).map(i=>z.lip+i*step),z.boss+.1,z.top-z.groove,z.top].sort((a,b)=>a-b).filter((h,i,all)=>!i || h-all[i-1]>1e-6);
    return {name:"Disc "+g.t,color:PuzzleLab.colors[1],flip:true,mesh:layers(edges.slice(1).map((z1,i)=>{
      const z0=edges[i], region=difference(full,...cut(reach(z0)),z0<z.boss?well:eye);
      // Grooves stop short of a pocket, so no thin slivers are left.
      return {z0,z1,region:z0<z.top-z.groove-1e-9?region:difference(region,...lines)};
    }))};
  }
  function outline(gears) {
    const pts=gears.flatMap(g=>disc(g.x,g.y,M*g.t/2+GearMaze.channel+4,96)[0]).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    const side=list=>{
      const h=[];
      for (const p of list) {
        while (h.length>1 && (h.at(-1)[0]-h.at(-2)[0])*(p[1]-h.at(-2)[1])-(h.at(-1)[1]-h.at(-2)[1])*(p[0]-h.at(-2)[0])<=1e-6) h.pop();
        h.push(p);
      }
      return h.slice(0,-1);
    };
    return [[...side(pts),...side(pts.toReversed())]];
  }
  function lane({gears},d,half) {
    const g=gears[d.g];
    return transform(rect(M*g.t/2,-half,M*g.t/2+150,half),{rotate:d.angle*Math.PI/180,dx:g.x,dy:g.y});
  }
  function tray(layout,p) {
    const {gears,enter,door}=layout, edge=outline(gears), wide=puck.flange+p.clearance;
    const discs=r=>gears.map(g=>disc(g.x,g.y,r)), rings=reach=>gears.map(g=>disc(g.x,g.y,M*g.t/2+reach,144));
    const wall=half=>difference(edge,...rings(half),lane(layout,enter,half),lane(layout,door,half));
    const well=difference(edge,...rings(M+.6));
    // A pin drops through the slot, then a quarter turn hooks it under here.
    const slot=gears.map(g=>union(disc(g.x,g.y,bore),rect(g.x-lug-.2,g.y-1.4,g.x+lug+.2,g.y+1.4)));
    const posts=union(...discs(post)), seat=union(...discs(8)), low=1.25, hook=6;
    const body=(h,region)=>difference(region,...slot,...(h<low+hook*step-1e-9
      ?discs(lug+.3-Math.max(0,Math.round((h-low)/step)+1)*step):[]));
    const edges=[0,...range(hook+1).map(i=>low+i*step),z.floor,z.gear-.1,z.shelf,
      ...range(slope+1).map(i=>z.lip+i*step),z.top].sort((a,b)=>a-b).filter((h,i,all)=>!i || h-all[i-1]>1e-6);
    const slabs=edges.slice(1).map((z1,i)=>{
      const h=edges[i], reach=h<z.lip-1e-9?wide:wide-Math.min(slope,Math.round((h-z.lip)/step)+1)*step;
      const solid=h<z.floor-1e-9?edge:h<z.gear-.1-1e-9?union(well,seat):union(h<z.shelf-1e-9?well:wall(reach),posts);
      return {z0:h,z1,region:body(h,solid)};
    });
    return {name:"Tray",mesh:layers(slabs),color:PuzzleLab.dark};
  }
  // Locked: the lugs and the coin slot stand across the entry slot.
  function pin(g) {
    const arms=reach=>union(disc(0,0,shank),rect(-1.2,-reach,1.2,reach));
    const s=[{z0:.3,z1:1,region:arms(lug)}];
    for (const i of range(5)) s.push({z0:1+i*step,z1:1+(i+1)*step,region:arms(lug-(i+1)*step)});
    s.push({z0:2.25,z1:z.top+.25,region:disc(0,0,shank)},{z0:z.top+.25,z1:z.top+1.45,region:disc(0,0,head)},
      {z0:z.top+1.45,z1:z.top+2.65,region:difference(disc(0,0,head),rect(-.9,-head-1,.9,head+1))});
    return {name:"Pin "+g.t,mesh:layers(s),color:PuzzleLab.dark,flip:true};
  }
  function token() {
    const top=z.lip-.1, s=[{z0:z.puck,z1:top,region:disc(0,0,puck.flange)}];
    for (const i of range(slope)) s.push({z0:top+i*step,z1:top+(i+1)*step,region:disc(0,0,puck.flange-(i+1)*step)});
    s.push({z0:top+slope*step,z1:15.4,region:disc(0,0,puck.stem)});
    for (const i of range(11)) s.push({z0:15.4+i*step,z1:15.4+(i+1)*step,region:disc(0,0,puck.stem+(i+1)*step)});
    s.push({z0:15.4+11*step,z1:23,region:disc(0,0,puck.knob)});
    return {name:"Puck",mesh:layers(s),color:PuzzleLab.colors[0]};
  }
  // Parts in world position at home, with the puck waiting in a doorway.
  function world(layout,p={clearance:.8}) {
    const at=({mesh,...rest},x,y)=>({...rest,v:mesh.v.map(([a,b,c])=>[a+x,b+y,c]),f:mesh.f});
    const d=layout.enter, g=layout.gears[d.g];
    return [at(tray(layout,p),0,0),...layout.gears.map((g,k)=>at(wheel(layout,k),g.x,g.y)),
      ...layout.gears.map((g,k)=>at(cover(layout,k,p),g.x,g.y)),
      ...layout.gears.map(g=>at(pin(g),g.x,g.y)),at(token(),...GearMaze.xy(g,d.angle,M*g.t/2+wait))];
  }
  function parts(layout,p) {
    return world(layout,p).map(({name,v,f,color,flip})=>{
      const b=PuzzleGeometry.bounds(v), center=b.size.map((w,i)=>b.lo[i]+w/2);
      return PuzzleGeometry.part(name,{v:flip?v.map(([x,y,h])=>[x,-y,-h]):v,f},color,center,0,!!flip);
    });
  }
  globalThis.GearMesh={teeth,world,parts,z,puck,lane,outline,marks,keys,boss,play,bearing,fit,lug,wait};
})();
