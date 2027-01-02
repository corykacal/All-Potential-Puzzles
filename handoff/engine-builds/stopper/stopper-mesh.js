// Printed parts for Stopper, in mm: a box with a ragged hole, a bright rim that
// frames the hole, a floor, and blocks made of cubes with their edges cut at 45
// degrees. Box and rim print top side down, the rest as it lies. No supports.
(() => {
  "use strict";
  if (!globalThis.PuzzleSolid && typeof require==="function") require("../../../docs/solid.js");
  const {rect,union,difference,offset,layers,stack}=PuzzleSolid;
  const wall=5, base=3.2, bevel=1.3, ledge=2;
  // The rim stands `lip` above the box. `grip` is the upright wall that is pressed in.
  const lip=1.5, wide=2.8, grip=1.5, step=.3;
  const gap=.17, crush=.1;                                 // Press fits: air, and how far a rib bites
  const sizes=p=>{
    const P=p.pitch, e=p.clearance/2, half=1.5*P+e;
    return {P,e,half,out:half+wall,top:base+4*P-2*e,deck:base+4*P-2*e-lip,roof:base+3*P+e};
  };

  // Cubes joined by square necks. Where 2 x 2 or 2 x 2 x 2 cubes meet, the
  // groove between them is filled. Every building brick is a closed set of
  // faces, and two bricks that touch share a whole face, which cancels out.
  function cubes(cells,P,e,b=bevel) {
    const has=new Set(cells.map(c=>c.join())), faces=new Map(), h=P/2-e, i=h-b, u=e+b;
    const key=p=>p.map(x=>Math.round(x*1e4)).join();
    const add=poly=>{
      const k=poly.map(key).sort().join("|");
      if (faces.has(k)) faces.delete(k); else faces.set(k,poly);
    };
    // Place coordinates given along axis d and the two after it.
    const put=(o,d,a,s,t)=>{ const q=[0,0,0]; q[d]=o[d]+a; q[(d+1)%3]=o[(d+1)%3]+s; q[(d+2)%3]=o[(d+2)%3]+t; return q; };
    const square=(o,d,a,r=i)=>[put(o,d,a,-r,-r),put(o,d,a,r,-r),put(o,d,a,r,r),put(o,d,a,-r,r)];
    const face=(poly,out)=>{   // Turn a face so that it looks along `out`.
      const n=PuzzleGeometry.normal(...poly.slice(0,3)), good=n[0]*out[0]+n[1]*out[1]+n[2]*out[2]>0;
      add(good?poly:poly.slice().reverse());
    };
    const sides=[-1,1];
    for (const c of cells) {
      const o=c.map(x=>(x+.5)*P);
      for (let d=0;d<3;d++) {
        for (const s of sides) face(square(o,d,s*h),put([0,0,0],d,s,0,0));
        for (const s of sides) for (const t of sides) {
          const look=put([0,0,0],d,0,s,t);
          face([put(o,d,-i,s*h,t*i),put(o,d,i,s*h,t*i),put(o,d,i,s*i,t*h),put(o,d,-i,s*i,t*h)],look);
          for (const a of sides) face([put(o,d,a*i,s*h,t*i),put(o,d,a*i,s*i,t*h),put(o,d,a*(h-b/2),s*(h-b/2),t*(h-b/2))],look);
        }
      }
      for (let d=0;d<3;d++) {
        const n=c.slice(); n[d]++;
        const e1=(d+1)%3, e2=(d+2)%3, near=(x,...m)=>{ const q=x.slice(); m.forEach(k=>q[k]++); return q; };
        const all=(...list)=>list.every(q=>has.has(q.join()));
        if (has.has(n.join())) {                                  // Neck
          const m=put(o,d,P/2,0,0);
          for (const s of sides) face(square(m,d,s*e),put([0,0,0],d,s,0,0));
          for (const [k,l] of [[e1,e2],[e2,e1]]) for (const s of sides) {
            const pt=(a,t)=>{ const q=m.slice(); q[d]+=a; q[k]+=s*i; q[l]+=t; return q; }, out=[0,0,0]; out[k]=s;
            face([pt(-e,-i),pt(e,-i),pt(e,i),pt(-e,i)],out);
          }
        }
        const ring=[[e,u],[-e,u],[-u,e],[-u,-e],[-e,-u],[e,-u],[u,-e],[u,e]];
        if (all(near(c,e1),near(c,e2),near(c,e1,e2))) {           // Groove between 2 x 2 cubes
          const m=put(o,d,0,P/2,P/2);
          ring.forEach(([s,t],k)=>{ const [a,g]=ring[(k+1)%8]; face([put(m,d,-i,s,t),put(m,d,i,s,t),put(m,d,i,a,g),put(m,d,-i,a,g)],put([0,0,0],d,0,s+a,t+g)); });
          for (const s of sides) face(ring.map(([a,g])=>put(m,d,s*i,a,g)),put([0,0,0],d,s,0,0));
        }
      }
      const cube=[0,1,2,3,4,5,6,7].map(k=>[c[0]+(k&1),c[1]+(k>>1&1),c[2]+(k>>2&1)]);
      if (cube.every(q=>has.has(q.join()))) {                     // Point between 2 x 2 x 2 cubes
        const m=o.map(x=>x+P/2), ring=[[e,u],[-e,u],[-u,e],[-u,-e],[-e,-u],[e,-u],[u,-e],[u,e]];
        for (let d=0;d<3;d++) for (const s of sides) {
          face(ring.map(([a,g])=>put(m,d,s*u,a,g)),put([0,0,0],d,s,0,0));
          for (const x of sides) for (const y of sides)
            face([put(m,d,s*u,x*e,y*u),put(m,d,s*u,x*u,y*e),put(m,d,s*(e+b/2),x*(e+b/2),y*(e+b/2))],put([0,0,0],d,0,-x,-y));
        }
      }
    }
    const m=new PuzzleGeometry.Mesh();
    for (const poly of faces.values()) for (let k=1;k<poly.length-1;k++) m.tri(poly[0],poly[k],poly[k+1]);
    const lo=[0,1,2].map(k=>Math.min(...m.v.map(p=>p[k])));
    return {v:m.v.map(p=>p.map((x,k)=>x-(k===2?lo[2]:0))),f:m.f};
  }

  const round=(w,r)=>[PuzzleGeometry.rectangle(w,w,r)];
  // The hole, one cell at a time, grown by the play on every side.
  const mouth=(hole,{P,e},more=0)=>union(...hole.map(([x,y])=>rect((x-1.5)*P-e-more,(y-1.5)*P-e-more,(x-.5)*P+e+more,(y-.5)*P+e+more)));
  // Drawn hole side down. z=0 is the top of the box in play. The seat of the rim
  // narrows at 45 degrees, so it prints without supports.
  function box(hole,p) {
    const s=sizes(p), full=round(2*s.out,5), room=rect(-s.half,-s.half,s.half,s.half);
    const H=s.deck, lid=s.deck-s.roof, seat=rect(-s.half-ledge,-s.half-ledge,s.half+ledge,s.half+ledge);
    const eye=p.pitch*.36, windows=r=>union(rect(-r,-s.out-1,r,s.out+1),rect(-s.out-1,-r,s.out+1,r));
    const body=difference(full,room), slabs=[];
    let z=0;
    const layer=(to,region,more)=>{ slabs.push({region,z0:z,z1:to,...more}); z=to; };
    layer(grip,difference(full,mouth(hole,s,wide+gap)),{c0:.4});
    for (let k=1;wide+gap-k*step>.05;k++) layer(grip+k*step,difference(full,mouth(hole,s,wide+gap-k*step)));
    layer(lid,difference(full,mouth(hole,s)));
    // Eight-sided windows, one in the middle of every wall.
    const mid=lid+1.5*s.P, cut=eye*.45, n=4;
    layer(mid-eye,body);
    for (let k=0;k<n;k++) layer(mid-eye+(k+1)*cut/n,difference(body,windows(eye-cut+(k+.5)*cut/n)));
    layer(mid+eye-cut,difference(body,windows(eye)));
    for (let k=0;k<n;k++) layer(mid+eye-cut+(k+1)*cut/n,difference(body,windows(eye-(k+.5)*cut/n)));
    layer(H-base,body);
    layer(H,difference(full,seat),{c1:.5});
    return stack(slabs);
  }
  // The bright frame of the hole. Drawn top side down, like the box. Its lower
  // part is a wedge, which finds the seat by itself.
  function rim(hole,p) {
    const s=sizes(p), inner=mouth(hole,s,.1), ring=w=>difference(mouth(hole,s,w),inner), at=s.P/2+s.e+wide;
    const has=new Set(hole.map(String)), ribs=far=>hole.flatMap(([x,y])=>[[1,0],[-1,0],[0,1],[0,-1]].filter(([a,b])=>!has.has([x+a,y+b].join())).map(([a,b])=>{
      const cx=(x-1)*s.P+a*at, cy=(y-1)*s.P+b*at, u=a?far:.5, v=b?far:.5;
      return rect(cx-(a>0||!a?a?.6:u:far),cy-(b>0||!b?b?.6:v:far),cx+(a<0?.6:u),cy+(b<0?.6:v));
    }));
    const slabs=[{region:ring(wide),z0:0,z1:lip+.3,c0:.5},{region:union(ring(wide),...ribs(gap+crush)),z0:lip+.3,z1:lip+grip-.5},
      {region:union(ring(wide),...ribs((gap+crush)/2)),z0:lip+grip-.5,z1:lip+grip-.2},{region:ring(wide),z0:lip+grip-.2,z1:lip+grip}];
    for (let k=1;wide-k*step>.95;k++) slabs.push({region:ring(wide-k*step),z0:lip+grip+(k-1)*step,z1:lip+grip+k*step});
    return stack(slabs);
  }
  // The floor is pressed in from below. Two thin ribs on every side grip the seat.
  function floor(p) {
    const s=sizes(p), w=s.half+ledge-gap, eye=p.pitch*.36;
    const ribs=far=>[-.5,.5].flatMap(t=>[rect(-w-far,t*w-.5,w+far,t*w+.5),rect(t*w-.5,-w-far,t*w+.5,w+far)]);
    const hole=[PuzzleGeometry.circle(eye,8).map(([x,y])=>{ const a=Math.PI/8,c=Math.cos(a),d=Math.sin(a); return [x*c-y*d,x*d+y*c]; })];
    const plate=difference(rect(-w,-w,w,w),hole), ribbed=far=>difference(union(rect(-w,-w,w,w),...ribs(far)),hole);
    return stack([{region:plate,z0:0,z1:.6,c0:.5},{region:ribbed((gap+crush)/2),z0:.6,z1:.9},{region:ribbed(gap+crush),z0:.9,z1:base-.9},
      {region:ribbed((gap+crush)/2),z0:base-.9,z1:base-.6},{region:plate,z0:base-.6,z1:base,c1:.5}]);
  }
  globalThis.StopperMesh={cubes,box,rim,floor,sizes,wall,base,bevel,lip,wide,grip,gap,crush,ledge};
  if (typeof module==="object" && module.exports) module.exports=globalThis.StopperMesh;
})();
