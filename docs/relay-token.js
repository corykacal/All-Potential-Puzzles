// A separate setup key. No marks or added material on either moving surface.
(() => {
  "use strict";
  const G=PuzzleGeometry, {raster}=PuzzleLettering;

  // The map reads from above the frame when the token is turned face up.
  // Keep a constant line weight and exaggerate narrow openings on large kits.
  function drawFrame(rows,{model,edges,cuts},cx,cy,radius) {
    const {rails,sectors,pitch,h,offset}=model, step=G.tau/sectors;
    const unit=radius/rails, scale=unit/pitch, opening=Math.max(2.35,h*scale);
    const holes=new Set(cuts.map(i=>edges[i].slice(2).join()));
    const dx=Math.cos(step/2), dy=Math.sin(step/2);
    for (let j=0;j<rows.length;j++) for (let i=0;i<rows[j].length;i++) {
      const x=i-cx, y=cy-j, r=Math.hypot(x,y);
      const angle=(Math.atan2(y,x)+G.tau)%G.tau, sector=Math.floor(angle/step);
      // A cut in a rail lies at mid-sector. A cut on a spoke is offset
      // slightly outward, where the two tips of the upright ring pass.
      const k=Math.round(r/unit);
      const rail=k>0 && k<=rails && Math.abs(r-k*unit)<=1.15 &&
        (!holes.has(["arc",k,sector].join()) ||
        Math.abs(k*unit*Math.sin(angle-(sector+.5)*step))>=opening);
      const spoke=Math.round(angle/step), a=angle-spoke*step;
      const along=r*Math.cos(a), band=Math.floor(along/unit);
      const rod=band>=1 && band<rails && Math.abs(r*Math.sin(a))<=1.15 &&
        (!holes.has(["spoke",band,spoke%sectors].join()) ||
        Math.abs(along-(band+.5)*unit-offset*scale)>=opening);
      // The arrow is outside the frame. It points through the starting
      // pocket towards the hub, in the direction of the ring opening.
      const u=x*dx+y*dy, v=Math.abs(y*dx-x*dy), t=u-radius-4;
      const dot=Math.hypot(u-(radius-unit/2),v)<=2;
      const arrow=t>=0 && t<=10 && (v<=1.15 || t<=5 && v<=.77*t);
      if (rail || rod || dot || arrow) rows[j][i]="#";
    }
  }

  function relayToken(result,recipe) {
    if (recipe.mark==="none") return;
    const {model}=result.layout, specs=recipe.mark==="specs";
    const width=147, pixel=.46, depth=.6, mid=(width-1)/2;
    const rows=G.range(width).map(()=>Array(width).fill("."));
    const lines=[];
    function write(text,y,x=mid) {
      const block=raster(text), left=x-Math.floor(block[0].length/2);
      lines.push(text);
      block.forEach((s,j)=>rows[y+j].splice(left,s.length,...s));
    }
    write("RELAY",0);
    write("ALL POTENTIAL PUZZLES",10);
    const legend=specs?107:118;
    write("DOT = START",legend);
    write("UPRIGHT / GAP TO HUB",legend+11);
    write("REVERSE TO RESET",legend+22);
    if (specs) {
      write(recipe.params.rank?"RANK "+recipe.params.rank:"SEED "+recipe.seed,140,39);
      write("SCALE "+Number(model.scale.toFixed(3)),140,108);
    }
    for (const y of [2,3,4]) for (const x of [15,94]) rows[y].fill("#",x,x+38);
    drawFrame(rows,result.layout,mid,specs?64:70,specs?38:43);
    const bitmap=rows.map(row=>row.join(""));
    const pixels=s=>s.split("#").length-1;
    const mapPixels=pixels(bitmap.join(""))-pixels(lines.flatMap(raster).join(""));

    const face=G.rectangle(73,73,6), rim=G.rectangle(74,74,6.5);
    const blank=G.loft([face,0],[rim,.5],[rim,2.3],[face,2.8]);
    const part=G.part("Relay reset token",blank,PuzzleLab.dark,[-model.outer-48,0,1.4],0,true);
    const token=engraveBottom(part,bitmap,pixel,depth);
    result.labelIndex=result.parts.length;
    result.parts.push(token);
    recipe.engraving={part:token.name,depth,pixel,lines,mapPixels};
    result.print+=" Turn the reset token face up. Match the cuts to the frame seen from above. "+
      "The dot marks the starting pocket for the tips of the upright ring. Face its gap toward the hub, "+
      "along the arrow. To reset a loose ring, thread it back through the gates in reverse order.";
  }
  globalThis.relayToken=relayToken;
})();
