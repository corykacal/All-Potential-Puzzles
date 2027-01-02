// A perforated tray and reversible square masks. All dimensions in mm.
(() => {
  "use strict";
  const G=PuzzleGeometry, floor=2.8, wall=3, depth=.6;

  // Engrave the solid bands either side of the apertures. The rectangular
  // perimeter follows every grid break so the new underside welds exactly.
  function strip(mesh,xs,ys,lines,pixel) {
    const ring=[...xs.slice(0,-1).map(x=>[x,ys[0]]), ...ys.slice(0,-1).map(y=>[xs.at(-1),y]),
      ...xs.slice(1).reverse().map(x=>[x,ys.at(-1)]), ...ys.slice(1).reverse().map(y=>[xs[0],y])];
    const mid=(ys[0]+ys.at(-1))/2, loop=ring.map(([x,y])=>[x,y-mid]);
    const stock=G.part("Band",G.loft([loop,0],[loop,1]),PuzzleLab.dark,[0,0,0]);
    const words=lines.map(PuzzleLettering.raster), width=Math.max(...words.map(w=>w[0].length));
    const blank=".".repeat(width), rows=[];
    for (const word of words) {
      if (rows.length) rows.push(blank);
      const left=".".repeat(Math.floor((width-word[0].length)/2));
      for (const row of word) rows.push((left+row).padEnd(width,"."));
    }
    const cap=engraveBottom(stock,rows,pixel,depth);
    for (const face of cap.f) if (face.every(i=>cap.v[i][2]<1))
      mesh.tri(...face.map(i=>{
        const [x,y,z]=cap.v[i];
        return [xs[0]+x,ys[0]+y,z];
      }));
  }

  function maskMesh(mask,{side:n,count,pitch:p,gap,thickness},tray,label) {
    const mesh=new G.Mesh(), half=(n+1)*p/2+(tray?gap/2:0);
    const inner=G.range(n).flatMap(i=>{
      const center=(i-(n-1)/2)*p;
      return [center-.28*p,center+.28*p];
    });
    const axis=[-half,...inner,half];
    if (tray) { axis.unshift(-half-wall); axis.push(half+wall); }
    const end=axis.length-2, first=tray?2:1;
    const base=tray?floor:thickness, rim=floor+(count-1)*thickness-.6;
    // Two openings clear the whole side of every plate down to the seat.
    const grip=inner.find(y=>y>=9);
    const heights=G.range(end+1).map(i=>G.range(end+1).map(j=>{
      if (tray && (j===0 || j===end ||
          (i===0 || i===end) && Math.abs((axis[j]+axis[j+1])/2)>grip)) return rim;
      const col=(i-first)/2, row=n-1-(j-first)/2;
      if (Number.isInteger(col) && Number.isInteger(row) &&
          col>=0 && col<n && row>=0 && row<n && mask[row*n+col]==="1") return 0;
      return base;
    }));
    heights.forEach((column,i)=>column.forEach((z,j)=>{
      if (!z) return;
      const l=axis[i],r=axis[i+1],b=axis[j],t=axis[j+1];
      const pts=[[l,b],[r,b],[r,t],[l,t]];
      mesh.quad(...pts.map(q=>[...q,z]));
      if (!label || j>=first && j<=end-first)
        mesh.quad(...pts.map(q=>[...q,0]).reverse());
      [column[j-1],heights[i+1]?.[j],column[j+1],heights[i-1]?.[j]].forEach((lo=0,k)=>{
        const a=pts[k],b=pts[(k+1)%4];
        // Split at the floor height even on the outer wall, so the
        // fingertip openings leave no T junctions in the exported mesh.
        if (!lo) mesh.quad([...a,0],[...b,0],[...b,base],[...a,base]);
        if (z>base && lo<z) mesh.quad([...a,base],[...b,base],[...b,z],[...a,z]);
      });
    }));
    if (label) {
      strip(mesh,axis,axis.slice(0,3),label.top,label.pixel);
      strip(mesh,axis,axis.slice(-3),label.bottom,label.pixel);
    }
    // A plate drops into the tray, so bevel its rim and leave the windows.
    return tray?mesh:G.bevel(mesh,q=>Math.max(Math.abs(q[0]),Math.abs(q[1]))>half-1e-3);
  }

  function kit({masks},params) {
    const {count,thickness}=params;
    return masks.map((mask,i)=>{
      const z=i?floor+(i-.5)*thickness:(floor+(count-1)*thickness-.6)/2;
      return G.part(i?"Plate "+i:"Tray",maskMesh(mask,params,!i),
        i?PuzzleLab.colors[[0,2,1,3][i-1]]:PuzzleLab.dark,[0,0,z]);
    });
  }

  function identify(result,recipe) {
    if (recipe.mark==="none") return;
    const tray=result.parts[0], w=tray.size[0], {pitch,gap}=recipe.params;
    const band=wall+gap/2+.72*pitch;
    const top=["BLACKOUT",recipe.mark==="specs"?"SEED "+recipe.seed:"NO LIGHT"];
    const brand="ALL POTENTIAL PUZZLES";
    const bottom=w-2>=.45*PuzzleLettering.raster(brand)[0].length?[brand]:["ALL POTENTIAL","PUZZLES"];
    const width=Math.max(...top.concat(bottom).map(s=>PuzzleLettering.raster(s)[0].length));
    const pixel=Math.floor(100*Math.min(.65,(w-2)/width,(band-1.2)/15))/100;
    if (pixel<.44) throw Error("Increase the plate size to fit the label.");
    const mesh=maskMesh(result.layout.masks[0],recipe.params,true,{top,bottom,pixel});
    const labeled=G.part(tray.name,mesh,tray.color,tray.center,tray.rotate,tray.invert);
    result.parts[0]=labeled;
    for (const step of result.walkthrough) step.parts[0]={...step.parts[0],v:labeled.v,f:labeled.f};
    recipe.engraving={part:tray.name,lines:[top[0],...bottom,top[1]],depth,pixel};
    result.labelIndex=0;
    result.print+=" The tray underside carries the name and All Potential Puzzles. Check the "+pixel+" mm lettering in the first layers.";
  }
  globalThis.BlackoutMesh={kit,identify};
})();
