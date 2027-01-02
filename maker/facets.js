// False Twin A from research/puzzles/twin_family.md. All profiles lie between F and R.
// The ideal body fits are exact. Relief truncates only the exposed end pads.
(() => {
  "use strict";
  const {engines,colors,random}=PuzzleLab, G=PuzzleGeometry;
  const profiles=["Seeded","Square","Octagon","12 sides","16 sides"];
  const clusters=[
    [[0,0,0],[0,1,0],[0,2,0],[1,2,0],[0,0,1]],
    [[1,2,1],[1,3,1],[2,3,1]]
  ];
  const labels="ABCD", box=[4,4,2];
  // Each copy starts with its two-high tip at a corner. These diagonal
  // matrices have determinant +1. The product of the signs is always 1.
  const signs=[[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]];
  const locate=(p,axes)=>p.map((x,k)=>axes[k]>0?x:box[k]-1-x);
  const round=x=>Math.round(x*1e6)/1e6;

  // In a sector where |x| is largest, the active bound is
  // |x| + max_theta(y cos(theta) + z sin(theta)) <= L.
  // The sampled norm is symmetric and 1-Lipschitz in each component.
  // Swapping a larger coordinate into the leading term cannot lower the sum.
  // Cut at pad corners AND at the four diagonals where the next axis changes.
  function rays(sides) {
    const rays=[];
    for (let i=0;i<2*sides;i++) {
      if (!(i%2) && (4*i)%(2*sides)!==sides) continue;
      // Reflect one octant exactly. Independent trig calls can put two
      // copies of the same vertex on opposite sides of a rounding tie.
      const step=i%(sides/2), octant=Math.min(step,sides/2-step);
      const a=octant*Math.PI/sides, dominant=Math.cos(a);
      const minor=4*octant===sides?dominant:Math.sin(a);
      let [u,v]=4*step<=sides?[dominant,minor]:[minor,dominant];
      for (let quarter=Math.floor(2*i/sides);quarter>0;quarter--) [u,v]=[-v,u];
      const norm=i%2?Math.cos(Math.PI/sides):1;
      rays.push({u,v,norm,dominant});
    }
    return rays;
  }

  function cluster(cells,pitch,neck,gap,rays) {
    const half=pitch/2, end=(pitch-gap)/2, L=half+neck/2;
    const inside=new Set(cells.map(p=>p.join()));
    const v=[], f=[], index=new Map();
    function vertex(p) {
      const key=p.join();
      if (!index.has(key)) { index.set(key,v.length); v.push(p); }
      return index.get(key);
    }
    for (const cell of cells) for (let k=0;k<3;k++) for (const sign of [-1,1]) {
      const next=cell.slice();
      next[k]+=sign;
      const joined=inside.has(next.join());
      const seam=cell.join()==="1,2,0" && k===2 && sign===1;
      const cap=joined || seam?half:end;
      function point(h,u=0,w=0) {
        const p=cell.map(x=>x*pitch);
        p[k]+=sign*round(h);
        p[(k+1)%3]+=Math.sign(u)*round(Math.abs(u));
        p[(k+2)%3]+=Math.sign(w)*round(Math.abs(w));
        return vertex(p.map(round));
      }
      function ring(height,extent) {
        return rays.map(({u,v,norm,dominant})=>{
          const t=height===null?L/(norm+dominant):extent/norm;
          return point(height===null?t*dominant:height,t*u,t*v);
        });
      }
      function tri(a,b,c) {
        f.push(sign===1?[a,b,c]:[c,b,a]);
      }
      function band(lower,upper) {
        lower.forEach((a,i)=>{
          const j=(i+1)%lower.length;
          tri(a,lower[j],upper[j]);
          tri(a,upper[j],upper[i]);
        });
      }
      const rim=ring(null), pad=ring(cap,L-cap);
      band(rim,pad);
      if (joined) continue; // The neighboring node shares the rim of this pad.
      // Move the cut gap/2 into the crown. Transfer that thin expanding
      // collar to the foot, so all three crown pads start on the print bed.
      const face=seam && gap?ring(half+gap/2,L-end):pad;
      if (face!==pad) band(pad,face);
      const center=point(seam?half+gap/2:cap);
      face.forEach((a,i)=>tri(center,a,face[(i+1)%face.length]));
    }
    return {v,f};
  }

  // Same positive-axis split convention as blocks.js. The moving group
  // approaches the held group from +axis. Test every shared voxel line.
  function joins(pieces) {
    const path=[[2,1,2],[4,8,2],[12,3,0]];
    const group=mask=>pieces.flatMap((p,i)=>mask&(1<<i)?p:[]);
    const sites=group(15);
    if (new Set(sites.map(p=>p.join())).size!==32 ||
        sites.some(p=>p.some((x,k)=>x<0 || x>=box[k]))) throw Error("Invalid facet packing");
    for (const [moving,held,axis] of path) {
      const fixed=group(held);
      for (const p of group(moving))
        if (fixed.some(q=>q[axis]>p[axis] && q.every((x,k)=>k===axis || x===p[k])))
          throw Error("Blocked facet slide");
    }
    return path;
  }

  function instructions(pieces,pitch) {
    const grid=[];
    pieces.forEach((cells,i)=>{
      for (const [x,y,z] of cells) grid[x+4*y+16*z]=labels[i];
    });
    const layer=z=>[3,2,1,0].map(y=>grid.slice(16*z+4*y,16*z+4*y+4).join("")).join("\n");
    return "Bottom layer\n"+layer(0)+"\n\nTop layer\n"+layer(1)+
      "\n\nLook down on both layers, back row first. Each letter is one glued piece. The grid spacing is "+pitch+" mm."+
      "\n\n1. Put A’s two-high tip at front left with its foot down. Point the long row toward the back. Turn B upside down at back left, long row toward the front. Lower B straight onto A."+
      "\n2. In open space put D’s tip at back right, foot down and long row toward the front. Turn C upside down at front right, long row toward the back. Lower C onto D."+
      "\n3. Keep both pairs together and level. Align their front rows, then slide C+D straight left into A+B. Stop when both layers form squares.";
  }

  engines.facets={
    title:"Facets",subtitle:"Build the open lattice",
    fields:[["profile","Pad shape",profiles],["pitch","Grid spacing (mm)",12,22,0.5],
      ["ratio","Spacing ÷ neck width",2.5,4,0.05],["gap","Part gap (mm)",0,0.8,0.05]],
    defaults:(level,size)=>({profile:"Seeded",pitch:[12,15,19][size],ratio:3,gap:0.35}),
    build({profile,pitch,ratio,gap},level,seed) {
      const sides=4*(profile==="Seeded"?1+random(seed)(4):profiles.indexOf(profile));
      const neck=pitch/ratio, directions=rays(sides);
      const meshes=clusters.map(cells=>cluster(cells,pitch,neck,gap,directions));
      const pieces=signs.map(s=>clusters.flat().map(p=>locate(p,s)));
      const path=joins(pieces);
      const parts=signs.flatMap((s,i)=>meshes.map((mesh,j)=>{
        const {lo,hi}=G.bounds(mesh.v);
        const center=s.map((sign,k)=>sign*(lo[k]+hi[k]-(box[k]-1)*pitch)/2);
        return G.part(labels[i]+(j?" crown":" foot"),mesh,colors[i],center,s[0]<0?Math.PI:0,s[2]<0);
      }));
      const volume=meshes.reduce((sum,m)=>sum+G.check(m),0);
      const clues=[
        "Each two-high tip belongs at a corner. Build two pairs, then slide the pairs together.",
        "Two pieces can move as one. Look for a partner for each piece.",
        ""
      ];
      const layout={sides,neck:round(neck),pieces,clusters:clusters.map(c=>c.map(p=>p.slice())),
        bondHeight:pitch}; // Measured from the foot's print bed, not its first center.
      return {parts,layout,path,metric:[sides,"sides per pad"],
        secondary:[Math.round(100*volume/(8*pitch**3))+"%","of block volume"],
        rules:"Fit four identical pieces into two aligned 4 × 4 layers. Leave the channels open. The exact, zero-gap model has two fits up to rotation. Only one can be assembled from loose pieces. Extra clearance can change the lock. Difficulty controls hints. "+clues[level],
        print:"Print four feet and four crowns as laid out. Test one pair first. Check adhesion on the separate starting pads and preview the 45° slopes, especially the corners. Add local support if needed. "+
          "With the tall end of a foot at front left, point its long row away from you. The foot ends in a step to the right. Bond the first node of a crown on top of that step so the crown runs one node farther back, then one to the right. Center the flat pads and align their edges. Keep glue inside the joint. Repeat for all four pieces. "+
          "Neck width "+Number(neck.toFixed(2))+" mm. "+(gap?
            "Nominal part gap "+gap+" mm. Physical fit is untested.":
            "Zero gap is for the reference geometry. Choose clearance before printing."),
        solution:instructions(pieces,pitch)};
    }
  };
})();
