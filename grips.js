// Ribbed grips for Ferry. Keep the original slider contact surfaces and
// replace patches of the top skin with corrugated, inset container roofs.
(() => {
  "use strict";
  const G=PuzzleGeometry, rise=1.6;

  // Standardize the print orientation before choosing the hatches. A
  // mirrored L needs to turn over during setup, retaining the same ribs.
  function orient(mask,n) {
    // Undo the assembly turn, then the flip. The mask can exceed 32 bits.
    let points=G.range(n*n).filter(i=>Math.floor(mask/2**i)%2)
      .map(i=>[i%n,n-1-Math.floor(i/n)]);
    let best;
    for (let turn=0;turn<4;turn++) {
      for (const invert of [false,true]) {
        const xy=points.map(([x,y])=>[x,invert?-y:y]);
        const left=Math.min(...xy.map(q=>q[0])), bottom=Math.min(...xy.map(q=>q[1]));
        const ids=xy.map(([x,y])=>x-left+n*(y-bottom)).sort((a,b)=>a-b);
        const code=ids.reduce((sum,i)=>sum+2**i,0);
        if (!best || code<best.code || code===best.code && best.invert && !invert)
          best={ids,code,rotate:turn*Math.PI/2,invert};
      }
      points=points.map(([x,y])=>[y,-x]);
    }
    return best;
  }

  // Cover each polyomino with large rectangular hatches.
  function hatches(ids,n) {
    const cells=new Set(ids);
    const result=[];
    while (cells.size) {
      let best,area=0;
      for (const id of cells) {
        const x=id%n, y=Math.floor(id/n);
        let w=n-x;
        for (let h=1;h<=n-y;h++) {
          let run=0;
          while (run<w && cells.has(id+(h-1)*n+run)) run++;
          if (!run) break;
          w=run;
          if (w*h>area) { area=w*h; best={x,y,w,h}; }
        }
      }
      const {x,y,w,h}=best;
      for (let a=0;a<w;a++) for (let b=0;b<h;b++) cells.delete(x+a+n*(y+b));
      result.push(best);
    }
    return result;
  }

  function gripMesh(part,boxes,pitch,gap) {
    const v=[], f=[], ids=new Map(), body=part.size[2], high=body+rise;
    function index(point) {
      const p=point.map(x=>Math.round(x*1e6)/1e6), key=p.join();
      if (!ids.has(key)) { ids.set(key,v.length); v.push(p); }
      return ids.get(key);
    }
    // Leave the original narrow webs between hatches intact. Each cut
    // follows existing cell boundaries, so no triangle straddles a cut.
    for (const face of part.f) {
      const pts=face.map(i=>part.v[i]);
      if (pts.every(p=>p[2]===body)) {
        const x=(pts[0][0]+pts[1][0]+pts[2][0])/3, y=(pts[0][1]+pts[1][1]+pts[2][1])/3;
        if (boxes.some(b=>x>b.x*pitch && x<(b.x+b.w)*pitch-gap &&
                           y>b.y*pitch && y<(b.y+b.h)*pitch-gap)) continue;
      }
      f.push(pts.map(index));
    }
    // Stitch parallel rows, including all the original perimeter seams.
    function strip(a,b) {
      let i=0,j=0;
      while (i+1<a.length || j+1<b.length) {
        if ((i+1)/(a.length-1)<=(j+1)/(b.length-1)) {
          f.push([a[i],a[i+1],b[j]]); i++;
        } else {
          f.push([a[i],b[j+1],b[j]]); j++;
        }
      }
    }
    const seams=count=>Array.from({length:count},(_,i)=>[i*pitch,(i+1)*pitch-gap]).flat();
    for (const box of boxes) {
      const vertical=box.h>box.w;
      const xs=seams(Math.max(box.w,box.h)), ys=seams(Math.min(box.w,box.h));
      const length=xs.at(-1), width=ys.at(-1);
      function at(x,y,z) {
        const [u,w]=vertical?[width-y,x]:[x,y];
        return index([box.x*pitch+u,box.y*pitch+w,z]);
      }
      // The perimeter rail and rib crests share a plane so a flipped
      // slider still has a broad, stable footprint during free packing.
      const bevel=.6, rail=1.8, run=length-2*rail;
      const grooves=Math.max(2,Math.round(run/5));
      const period=run/(grooves-.4), flank=.45;
      const ribs=[[bevel,high]];
      for (let k=0;k<grooves;k++) {
        const a=rail+k*period, b=a+.6*period;
        ribs.push([a,high],[a+flank,body+.2],[b-flank,body+.2],[b,high]);
      }
      ribs.push([length-bevel,high]);
      const edge=y=>[at(bevel,y,high),at(length-bevel,y,high)];
      const row=(y,flat)=>ribs.map(([x,z])=>at(x,y,flat?high:z));
      const rows=[
        xs.map(x=>at(x,0,body)),edge(bevel),row(rail,true),row(rail+flank,false),
        row(width-rail-flank,false),row(width-rail,true),edge(width-bevel),
        xs.map(x=>at(x,width,body))
      ];
      for (let i=1;i<rows.length;i++) strip(rows[i-1],rows[i]);
      const inner=rows.slice(1,-1);
      strip(inner.map(r=>r[0]),ys.map(y=>at(0,y,body)));
      strip(ys.map(y=>at(length,y,body)),inner.map(r=>r.at(-1)));
    }
    return {v,f,size:[part.size[0],part.size[1],high]};
  }

  function build(result,recipe) {
    const {packing,side=5,pieces}=result.layout, {pitch,gap}=recipe.params;
    const meshes=new Map(), poses=new Map();
    packing.forEach((mask,i)=>{
      const part=result.parts.find(p=>p.name===pieces[i+1]);
      const {ids,rotate,invert}=orient(mask,side);
      const cells=ids.map(j=>[j%side,Math.floor(j/side),0]);
      const body=G.part(part.name,G.bevel(G.blocks(cells,pitch,gap,part.size[2])),part.color,part.center);
      meshes.set(part.name,{...gripMesh(body,hatches(ids,side),pitch,gap),rotate,invert});
    });
    function fit(part) {
      if (!meshes.has(part.name)) return part;
      if (!poses.has(part)) {
        const [x,y,z]=part.center;
        poses.set(part,{...part,...meshes.get(part.name),center:[x,y,z+rise/2]});
      }
      return poses.get(part);
    }
    result.parts=result.parts.map(fit);
    for (const frame of result.walkthrough) frame.parts=frame.parts.map(fit);
    result.print+=" Print the sliders flat side down. The ribs rise 1.6 mm and can face down during setup. Lift the smooth key clear of the ribs before carrying it across the tray.";
  }

  globalThis.PuzzleGrips={build};
})();
