// Loop. XY distances are in cell widths, heights in mm. Each rib is part
// of its supporting solid, including both banks of the crossing.
(() => {
  "use strict";
  const G=PuzzleGeometry, radius=.39, half=.045, margin=.32;
  const floor=2.8, deck=6, track=7.8, soffit=10, bridge=11.8;
  const dot=6.9, flag=7.2, grip=12.2;
  const pennant=[[-.065,-.08],[-.025,-.08],[-.025,-.005],[.070,-.005],[.070,.078],[-.065,.078]];
  const turn=([x,y])=>[-y,x], flip=([x,y])=>[-x,-y];
  const arc=(x,y,r,a,b,n=12)=>G.range(n+1).map(i=>{
    const t=a+(b-a)*i/n;
    return [x+r*Math.cos(t),y+r*Math.sin(t)];
  });

  // Lay down top patches, then pair their coincident plan edges by
  // elevation. At the crossing there are two separate intervals of solid
  // above the same footprint, with a clear space between them.
  function finish(mesh,base) {
    const edges=new Map();
    for (const f of mesh.f) for (let i=0;i<3;i++) {
      const a=mesh.v[f[i]], b=mesh.v[f[(i+1)%3]];
      const left=a[0]<b[0] || a[0]===b[0] && a[1]<b[1];
      const key=(left?[a[0],a[1],b[0],b[1]]:[b[0],b[1],a[0],a[1]]).join();
      if (!edges.has(key)) edges.set(key,[]);
      edges.get(key).push([a,b]);
    }
    const at=([x,y],z)=>[x,y,z];
    // Split shared vertical edges at the deck and tunnel ceiling.
    const column=(lo,hi)=>[lo,...[base,soffit].filter(z=>lo[2]<z && z<hi[2]).map(z=>at(lo,z)),hi];
    for (const list of edges.values()) {
      if (list.length===1) {
        const [a,b]=list[0], u=at(a,0), v=at(b,0);
        mesh.tri([0,0,0],v,u);
        list.push([v,u]);
      }
      if (list.length%2) throw Error("Unexpected seam on Loop.");
      list.sort(([a,b],[c,d])=>a[2]+b[2]-c[2]-d[2]);
      for (let j=0;j<list.length;j+=2) {
        const [v,u]=list[j], [a,b]=list[j+1];
        if (u[2]===a[2] && v[2]===b[2]) continue;
        const l=column(u,a), r=column(v,b);
        if (v[2]!==b[2]) for (let k=1;k<r.length;k++) mesh.tri(u,r[k-1],r[k]);
        if (u[2]!==a[2]) for (let k=1;k<l.length;k++) mesh.tri(l[k-1],b,l[k]);
      }
    }
    return mesh;
  }

  // Small cells share a local drawing API. Use the existing polygon
  // triangulator for the spaces between circular edges and the handle.
  function patch(mesh,pitch,transform) {
    return (points,height,underside=false)=>{
      const outline=points.map(p=>transform(p).map(q=>q*pitch));
      if (points.length<=4) {
        const face=outline.map((p,i)=>[...p,Array.isArray(height)?height[i]:height]);
        if ((G.normal(...face)[2]<0)!==underside) face.reverse();
        if (face.length===3) mesh.tri(...face);
        else mesh.quad(...face);
      } else {
        const cap=G.extrude([outline],1);
        for (const f of cap.f) if (f.every(i=>cap.v[i][2]===1))
          mesh.tri(...f.map(i=>[cap.v[i][0],cap.v[i][1],height]));
      }
    };
  }
  function ribbon(draw,left,right,top) {
    const shared=i=>Math.hypot(...G.sub(left[i],right[i]))<1e-8;
    for (let i=1;i<left.length;i++) {
      const points=[left[i-1],left[i]];
      if (!shared(i)) points.push(right[i]);
      if (!shared(i-1)) points.push(right[i-1]);
      draw(points,top);
    }
  }
  const ring=(r,k)=>{
    const a=Math.asin(half/r);
    return arc(0,0,r,k*Math.PI/2+a,(k+1)*Math.PI/2-a,16);
  };
  // Join each pair of perpendicular ports with a smooth quarter bend.
  // The raised handle runs parallel to the two diagonal portions.
  function elbow(draw,r,rotor) {
    const h=Math.sqrt(r*r-half*half), base=rotor?deck-floor:deck, top=rotor?track-floor:track;
    const inner=arc(h,h,h-half,-Math.PI/2,-Math.PI,16);
    const outer=arc(h,h,h+half,-Math.PI/2,-Math.PI,16);
    const middle=ring(r,1), end=middle.length>>1;
    const body=[...middle.slice(end).map(flip),...outer.slice(1,-1),...middle.slice(0,end+1)];
    const handle=(w)=>arc(.23,0,w,0,Math.PI/2,6)
      .concat(arc(-.23,0,w,Math.PI/2,Math.PI,6))
      .map(([x,y])=>[(x+y)*Math.SQRT1_2,(y-x)*Math.SQRT1_2]);
    const low=handle(.07), high=handle(.05);
    for (const rotate of [p=>p,flip]) {
      const paint=(ps,z)=>draw(ps.map(rotate),z);
      paint([[h,-half],[r,0],[h,half]],top);
      paint([[-half,h],[0,r],[half,h]],top);
      ribbon(paint,inner,outer,top);
      ribbon(paint,inner,ring(r,0),base);
      paint(rotor?body.concat(low.slice().reverse()):body,base);
      if (rotor) {
        for (let i=1;i<low.length;i++) paint([low[i-1],low[i],high[i],high[i-1]],
          [grip-.75,grip-.75,grip,grip]);
        paint(high,grip);
      }
    }
  }

  function surround(draw,active,start,goal) {
    // Keep the clearance at every intermediate yaw. The longest rim chord
    // is half a port wide. Its apothem must clear the disk's circumradius
    // by the requested gap, even when a disk vertex points at its midpoint.
    const r=active?radius/Math.cos(Math.asin(half/radius)/2):radius;
    const h=Math.sqrt(r*r-half*half);
    for (let i=0;i<4;i++) {
      const port=[[h,-half],[.5,-half],[.5,half],[h,half],[r,0]];
      const point=p=>{for (let j=0;j<i;j++) p=turn(p);return p;};
      draw(port.map(point),track);
      if (active) {
        draw([[h,-half],[r,0],[h,half]].map(point),floor);
        draw(ring(r,i),floor);
      }
    }
    if (active) {
      // Rim arcs and the four port caps leave a central octagon.
      draw([[h,-half],[h,half],[half,h],[-half,h],[-h,half],[-h,-half],[-half,-h],[half,-h]],floor);
    }
    for (const u of [-1,1]) for (const v of [-1,1]) {
      const sign=([x,y])=>[u*x,v*y];
      const a=ring(r,0), mid=a.length>>1;
      const east=[...a.slice(0,mid+1).reverse(),[.5,half],[.5,.5]];
      const north=[[.5,.5],[half,.5],...a.slice(mid).reverse()];
      const home=active && v===-1 && u===(start?-1:1);
      const win=active && v===1 && start!==goal && u===(goal?1:-1);
      if (!(home || win)) {
        draw(east.map(sign),deck); draw(north.map(sign),deck);
        continue;
      }
      // Split the annulus along the cue so each half is a simple polygon.
      let mark=home?G.circle(.065,24):pennant.map(sign);
      if (win && u<0) mark.reverse();
      mark=mark.map(([x,y])=>[x+.355,y+.355]);
      const s=mark.map(([x,y])=>x+y);
      const near=s.indexOf(Math.min(...s)), far=s.indexOf(Math.max(...s));
      const between=(i,j)=>i<=j?mark.slice(i,j+1):mark.slice(i).concat(mark.slice(0,j+1));
      draw(east.concat(between(near,far).reverse()).map(sign),deck);
      draw(north.concat(between(far,near).reverse()).map(sign),deck);
      draw(mark.map(sign),home?dot:flag);
    }
  }

  // Only the short horizontal span is bridged. Its underside is 2.2 mm
  // above the north-south rib, never sharing vertices with that rib.
  function overpass(draw) {
    const x=[-.5,-.28,-.095,-half,half,.095,.28,.5];
    for (const sign of [-1,1]) {
      draw([[-half,half],[half,half],[half,.5],[-half,.5]].map(([u,v])=>[u,v*sign]),track);
      for (const side of [-1,1]) draw([[half,half],[.095,half],[.28,half],[.5,half],[.5,.5],[half,.5]]
        .map(([u,v])=>[u*side,v*sign]),deck);
    }
    for (let i=0;i<x.length-1;i++) {
      const a=x[i], b=x[i+1], corners=[[a,-half],[b,-half],[b,half],[a,half]];
      if (i===1 || i===5) {
        const z=i===1?[track,bridge]:[bridge,track];
        draw(corners,[...z,z[1],z[0]]);
      } else {
        draw(corners,i===3 || i===0 || i===6?track:deck);
        if (i>=2 && i<=4) {
          draw(corners,bridge);
          draw(corners,soffit,true);
        }
      }
    }
  }

  // Walk the rim clockwise. Alternate bends towards the next and previous
  // port. Only pairs spanning a corner need the extra quarter turn.
  function border(mesh,pitch,cols,rows,shift) {
    const side=(x,y,h)=>[[x,y],[x+h,y],[x+h,y+h],[x,y+h]];
    const bend=(d,corner)=>corner?
      [[0,.2+d],...arc(.06,.06,.14+d,Math.PI/2,0),[.2+d,0]]:
      [[-d,0],...arc(.14,.06,.14+d,Math.PI,Math.PI/2),[.5,.2+d]];
    let port=0;
    for (let edge=0;edge<4;edge++) {
      const width=edge%2?rows:cols, depth=edge%2?cols:rows;
      const map=(x,u)=>patch(mesh,pitch,([s,t])=>{
        let p=[x+s*u,depth/2+t];
        for (let i=0;i<edge;i++) p=flip(turn(p));
        return p;
      });
      let next;
      for (let i=0;i<width;i++,port++) {
        next=(port+shift)%2===0;
        const draw=map(i-(width-1)/2,next?1:-1);
        const inner=bend(-half,false), outer=bend(half,false);
        ribbon(draw,inner,outer,track);
        draw([...inner,[.5,0]],deck);
        draw([[-.5,0],...outer,[.5,margin],[-.5,margin]],deck);
      }
      const corner=map(width/2,1);
      if (!next) corner(side(0,0,margin),deck);
      else {
        const inner=bend(-half,true), outer=bend(half,true);
        ribbon(corner,inner,outer,track);
        corner([[0,0],...inner],deck);
        corner([[0,margin],...outer,[margin,0],[margin,margin]],deck);
      }
    }
  }
  function parts(layout,pitch,gap) {
    const {cols,rows,active,crossing,start,goal,shift}=layout;
    const base=new G.Mesh(), rotor=new G.Mesh();
    elbow(patch(rotor,pitch,p=>p),radius-gap/pitch,true);
    finish(rotor,deck-floor);
    const knobs=[];
    for (let i=0;i<rows*cols;i++) {
      const x=i%cols-(cols-1)/2, y=(rows-1)/2-Math.floor(i/cols);
      const bit=1<<i, switched=!!(start&bit), loose=!!(active&bit);
      const map=([u,v])=>[x+u,y+v], draw=patch(base,pitch,map);
      if (crossing&bit) { overpass(draw); continue; }
      surround(draw,loose,switched,!!(goal&bit));
      if (!loose) elbow(patch(base,pitch,p=>map(switched?turn(p):p)),radius,false);
      else knobs.push(G.part("Knob "+(knobs.length+1),rotor,PuzzleLab.colors[0],
        [x*pitch,y*pitch,floor+grip/2],switched?Math.PI/2:0));
    }
    border(base,pitch,cols,rows,shift);
    const board=G.part("Board",finish(base,deck),PuzzleLab.dark,[0,0,bridge/2]);
    return [board,...knobs];
  }
  globalThis.LoopMesh={parts,floor,deck,track,bridge,dot,flag,grip,radius,half,margin,pennant};
})();
