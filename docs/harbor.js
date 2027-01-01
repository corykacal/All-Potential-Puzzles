// Breakwater's Harbor pieces. The entire contact band is identical to the
// standard game. All decoration above it fits inside the same radial bounds.
(() => {
  "use strict";
  const G=PuzzleGeometry;

  function lighthouse(tile,r,rise,puckHeight) {
    const [w,d,h]=tile.size, cx=w/2, cy=d/2, base=h-rise;
    const water=base+puckHeight, m={v:[],f:[]}, wall=[];
    // Reuse the exact platform and polygonal post. Replace only the top
    // fan, limiting the vertical contact wall to the puck's full height.
    const lower=tile.v.map(([x,y,z])=>{
      if (z===h && Math.hypot(x-cx,y-cy)<r/2) return -1;
      const i=m.v.push([x,y,z===h?water:z])-1;
      if (z===h) wall.push(i);
      return i;
    });
    for (const face of tile.f) {
      if (!face.every(i=>tile.v[i][2]===h)) m.f.push(face.map(i=>lower[i]));
    }
    const azimuth=i=>Math.atan2(m.v[i][1]-cy,m.v[i][0]-cx);
    wall.sort((a,b)=>azimuth(a)-azimuth(b));
    // Thin the upper rings to sixteen sectors. Match the fine contact
    // polygon to the first ring with one closed annulus, without T-joints.
    const stride=wall.length/16;
    const directions=G.range(16).map(i=>azimuth(wall[i*stride]));
    let prev=wall;
    function ring(radius,z) {
      const next=directions.map(a=>m.v.push([cx+radius*Math.cos(a),cy+radius*Math.sin(a),z])-1);
      const step=prev.length/next.length;
      next.forEach((p,i)=>{
        const end=(i+1)*step;
        for (let j=i*step;j<end;j++) m.f.push([prev[j],prev[(j+1)%prev.length],p]);
        m.f.push([p,prev[end%prev.length],next[(i+1)%next.length]]);
      });
      prev=next;
    }
    // Battered shaft, raised band, gallery, lantern and pitched roof.
    // Each ledge flares outward by less than its vertical travel.
    const shaft=base+rise+1.5+0.26*r;
    const stripe=water+0.43*(shaft-water), band=0.8+0.07*r;
    ring(0.86*r,water+0.55);
    ring(0.75*r,stripe-0.45);
    ring(0.75*r+0.36,stripe);
    ring(0.72*r+0.36,stripe+band);
    ring(0.72*r,stripe+band);
    ring(0.56*r,shaft);
    const gallery=shaft+0.32*r, lamp=gallery+0.85;
    ring(0.84*r,gallery);
    ring(0.84*r,lamp);
    ring(0.49*r,lamp);
    const eaves=lamp+1.3+0.24*r, roof=eaves+0.25*r+0.55;
    ring(0.49*r,eaves);
    ring(0.69*r,roof-0.55);
    ring(0.69*r,roof);
    const finial=Math.max(0.8,0.13*r), tip=roof+0.5*r+1.3;
    ring(finial,tip-0.9);
    ring(finial,tip);
    const top=m.v.push([cx,cy,tip])-1;
    prev.forEach((p,i)=>m.f.push([top,p,prev[(i+1)%prev.length]]));
    const part=G.part(tile.name,m,tile.color,tile.center);
    globalThis.PuzzleViewer?.highlight?.(part,([,,z])=>
      (z>=stripe-1e-5 && z<=stripe+band+1e-5) || (z>=lamp-1e-5 && z<=eaves+1e-5));
    return part;
  }

  // The tugboat's deck and wheelhouse are convex polygons. Sample each
  // on the same rays as the puck so the loft stays a single shell.
  function tugboat(puck) {
    const [w,,h]=puck.size, r=w/2, rays=G.circle(1);
    const contour=points=>rays.map(([x,y])=>{
      let t=Infinity;
      points.forEach(([a,b],i)=>{
        const [c,d]=points[(i+1)%points.length], cross=x*(d-b)-y*(c-a);
        if (cross>0) t=Math.min(t,(a*d-b*c)/cross);
      });
      return [r*x*t,r*y*t];
    });
    const hull=contour([[0.94,0],[0.75,0.24],[0.4,0.41],[-0.54,0.43],
      [-0.78,0.35],[-0.84,0.25],[-0.84,-0.25],[-0.78,-0.35],[-0.54,-0.43],
      [0.4,-0.41],[0.75,-0.24]]);
    const cabin=contour([[0.31,0.21],[0.21,0.29],[-0.44,0.29],[-0.5,0.23],
      [-0.5,-0.23],[-0.44,-0.29],[0.21,-0.29],[0.31,-0.21]]);
    const scale=(ring,k)=>ring.map(([x,y])=>[x*k,y*k]);
    const deck=h+0.6+0.12*r, windows=deck+0.65, roof=windows+0.6+0.09*r;
    const top=roof+0.5+0.09*r, funnel=top+1+0.21*r;
    const m=G.loft([G.circle(r),0],[G.circle(r),h],
      [scale(hull,0.9),h],[hull,deck-0.55],[hull,deck],
      [scale(hull,0.88),deck],[scale(hull,0.88),deck-0.4],
      [cabin,deck-0.4],[cabin,windows],[scale(cabin,0.92),windows],
      [scale(cabin,0.92),roof],[scale(cabin,1.06),top-0.5],[scale(cabin,1.06),top],
      [G.circle(0.17*r),top],[G.circle(0.17*r),funnel],
      [G.circle(0.065*r),funnel],[G.circle(0.065*r),funnel-0.85]);
    const part=G.part(puck.name,m,puck.color,puck.center);
    globalThis.PuzzleViewer?.highlight?.(part,([,,z])=>z>=windows-1e-5 && z<=roof+1e-5);
    return part;
  }

  function build(result,recipe) {
    const {pitch,post,rise}=recipe.params;
    const tile=result.parts.find(p=>p.name.startsWith("Domino "));
    const puck=result.parts.find(p=>p.name==="Small puck");
    const tower=lighthouse(tile,pitch*post/200,rise,puck.size[2]);
    const boat=tugboat(puck);
    // Keep the identity, orientation, color and underside of every pose.
    // The first frame shares the parts list, and stationary pieces are
    // reused across later frames. Only one copy of each mesh is needed.
    const poses=new Map();
    for (const parts of new Set([result.parts,...result.walkthrough.map(s=>s.parts)])) {
      parts.forEach((p,i)=>{
        const shape=p.name.startsWith("Domino ")?tower:p.name==="Small puck"?boat:null;
        if (!shape) return;
        if (!poses.has(p)) {
          const {v,f,size}=shape, center=p.center.slice();
          center[2]+=(size[2]-p.size[2])/2;
          poses.set(p,{...p,v,f,size,center});
        }
        parts[i]=poses.get(p);
      });
    }
  }
  globalThis.PuzzleHarbor={build};
})();
