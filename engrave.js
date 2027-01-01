// Recess a bitmap into a flat convex surface with continuous stock beneath.
(() => {
  "use strict";
  function engrave(part, rows, pitch, depth, plane) {
    const [w,h,z]=part.size, m=rows[0]?.length;
    if (!m || rows.some(s=>s.length!==m || /[^.#]/.test(s)) ||
        !(pitch>0 && pitch*m<w && pitch*rows.length<h && depth>0 && depth<z))
      throw Error("Check label width, height and engraving depth.");
    const floor=plane>0;
    const v=[], f=[], original=new Map(), next=new Map();
    function copy(i) {
      if (!original.has(i)) original.set(i,v.push(part.v[i].slice())-1);
      return original.get(i);
    }
    // The floor and underside have opposite winding. Traverse both perimeters
    // counterclockwise during construction, then reverse only the new floor.
    for (const face of part.f) {
      if (face.every(i=>part.v[i][2]===plane)) continue;
      const ids=face.map(copy);
      f.push(ids);
      ids.forEach((a,i)=>{
        const b=ids[(i+1)%3];
        if (v[a][2]===plane && v[b][2]===plane) {
          if (floor) next.set(b,a);
          else next.set(a,b);
        }
      });
    }
    const retained=f.length;
    const ring=[...next.keys()], cx=w/2, cy=h/2;
    const corners=[[1,-1],[1,1],[-1,1],[-1,-1]].map(([x,y])=>
      [cx+x*m*pitch/2,cy+y*rows.length*pitch/2]);
    for (const [a,b] of next) {
      const [x,y]=v[a], [u,t]=v[b];
      if (corners.some(([i,j])=>(u-x)*(j-y)-(t-y)*(i-x)<=1e-6))
        throw Error("The engraving reaches the edge of the print.");
    }

    // Integer tenths of a pixel make adjacent strip seams agree exactly.
    const W=10*m, H=10*rows.length, points=new Map(), walls=new Map();
    // A tray map can have hundreds of identical scanlines. Collapse them
    // into bands, retaining a one-pixel row either side of diagonal bevels.
    const breaks=new Set([0,H]);
    for (let j=1;j<rows.length;j++) {
      const a=rows[j-1], b=rows[j];
      if (a===b) continue;
      breaks.add(j*10);
      for (let x=1;x<m;x++) {
        if (a[x]!==a[x-1] && a[x]===b[x-1] && a[x-1]===b[x]) {
          breaks.add(j*10-10);
          breaks.add(j*10+10);
          break;
        }
      }
    }
    const yy=[...breaks].sort((a,b)=>a-b), n=yy.length-1;
    rows=yy.slice(0,n).map(y=>rows[y/10]);
    function point([x,y],cut=false) {
      const key=(y*(W+1)+x)*2+Number(cut);
      if (!points.has(key)) points.set(key,v.push([
        cx+(x-W/2)*pitch/10,cy+(y-H/2)*pitch/10,plane+(cut?(floor?-depth:depth):0)
      ])-1);
      return points.get(key);
    }
    // Where two strokes meet diagonally, connect them with a small bevel.
    // This avoids a four-face vertical edge at the meeting point.
    const changes=(r,x)=>r>=0 && r<n && rows[r][x]!==rows[r][x-1];
    function edge(r,x,j) {
      const diagonal=x>0 && x<m && changes(j-1,x) && changes(j,x) &&
        rows[j-1][x]!==rows[j][x];
      return 10*x+(diagonal?(rows[r][x]==="#"?-2:2):0);
    }
    const seams=Array.from({length:n+1},(_,j)=>{
      const xs=new Set([0,W]);
      for (let x=1;x<m;x++) for (const r of [j-1,j])
        if (changes(r,x)) xs.add(edge(r,x,j));
      return [...xs].sort((a,b)=>a-b).map(x=>[x,yy[j]]);
    });
    // One polygon per horizontal run. A run's centre sees its whole
    // boundary, including any 45-degree bevels at its four corners.
    for (let r=0;r<n;r++) {
      for (let a=0,b;a<m;a=b) {
        for (b=a+1;b<m && !changes(r,b);b++);
        const strip=j=>{
          const lo=edge(r,a,j), hi=edge(r,b,j);
          return seams[j].filter(([x])=>x>=lo && x<=hi);
        };
        const bevel=(x,j)=>edge(r,x,j)===10*x?[]:[[10*x,yy[j]+(j===r?2:-2)]];
        const loop=[...strip(r),...bevel(b,r),...bevel(b,r+1),
          ...strip(r+1).reverse(),...bevel(a,r+1),...bevel(a,r)];
        const cut=rows[r][a]==="#", ids=loop.map(p=>point(p,cut));
        const centre=ids.length===4?null:point([5*(a+b),(yy[r]+yy[r+1])/2],cut);
        if (centre===null) f.push([ids[0],ids[2],ids[1]],[ids[0],ids[3],ids[2]]);
        ids.forEach((i,k)=>{
          const j=(k+1)%ids.length, u=ids[j];
          if (centre!==null) f.push([i,centre,u]);
          if (cut && !walls.delete(u+","+i))
            walls.set(i+","+u,[i,u,loop[k],loop[j]]);
        });
      }
    }
    for (const [i,j,a,b] of walls.values())
      f.push([i,j,point(b)],[i,point(b),point(a)]);

    // Fan each edge of the patch to a supporting vertex of the convex
    // perimeter. Fill the gaps using the corresponding patch corner.
    const sides=[seams.map(s=>s.at(-1)),seams[n].slice().reverse(),
      seams.map(s=>s[0]).reverse(),seams[0]];
    const anchors=[p=>p[0],p=>p[1],p=>-p[0],p=>-p[1]].map(score=>
      ring.reduce((a,b)=>score(v[b])>score(v[a])?b:a));
    sides.forEach((side,i)=>{
      let u=anchors[i];
      for (let j=1;j<side.length;j++) f.push([point(side[j-1]),point(side[j]),u]);
      const corner=point(side.at(-1));
      for (let j=0;u!==anchors[(i+1)%4];j++) {
        if (j>=ring.length || !next.has(u)) throw Error("Invalid base perimeter.");
        f.push([u,corner,next.get(u)]);
        u=next.get(u);
      }
    });
    if (floor) for (let i=retained;i<f.length;i++) f[i].reverse();
    return {...part,v,f};
  }
  // The underside reads upright after a half-turn about X.
  globalThis.engraveBottom=(part,rows,pitch,depth=.6)=>engrave(part,rows,pitch,depth,0);
  globalThis.engraveFloor=(part,rows,pitch,depth=.4)=>{
    // A lofted tray's top cap is a fan around its floor centre. Any existing
    // lettering on the underside remains strictly below that centre.
    const [w,h]=part.size;
    let plane=0;
    for (const [x,y,z] of part.v)
      if (Math.abs(x-w/2)<1e-6 && Math.abs(y-h/2)<1e-6) plane=Math.max(plane,z);
    if (!plane || part.v.some(p=>p[2]<plane && p[2]>=plane-depth))
      throw Error("The map is too deep for this tray floor.");
    return engrave(part,rows.slice().reverse(),pitch,depth,plane);
  };
})();
