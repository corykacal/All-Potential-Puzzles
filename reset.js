// Life-size setup guides recessed in the tray floor. Row zero is north (+Y).
(() => {
  "use strict";
  function floor(result,recipe) {
    const {family,params}=recipe, layout=result.layout;
    const n=layout.n || layout.side || 5;
    const cells=new Uint8Array(n*n);
    let marker,cx,cy;
    if (family==="sliders") {
      layout.bars.forEach(([axis,lane,length],i)=>{
        for (let t=layout.start[i];t<layout.start[i]+length;t++)
          cells[axis==="x"?lane*n+t:t*n+lane]=i+1;
      });
      // The raised grip sits at the middle of the two-cell target bar.
      cx=layout.start[0]+1;
      cy=layout.bars[0][1]+0.5;
      marker=(x,y)=>Math.hypot(Math.max(0,Math.abs(x)-0.225),y)<=0.2;
    } else if (family==="breakwater") {
      for (const [i,c] of [...layout.start].entries())
        cells[i]=c==="h"?cells[i-1]:c==="v"?cells[i-n]:i+1;
      cx=cy=n/2;
      marker=(x,y)=>Math.hypot(x,y)<=0.30;
    } else if (recipe.form==="corners") {
      layout.packing.forEach((mask,i)=>{
        for (let j=0;j<cells.length;j++) if (Math.floor(mask/2**j)%2) cells[j]=i+1;
      });
      // A hollow diamond marks departure. The three nested chevrons on
      // the final square appear when the vacancy reaches that corner.
      cx=cy=.5;
      marker=(x,y)=>Math.abs(x)+Math.abs(y)<=.34;
    } else if (family==="ferry") {
      // Generated trays may cover 49 cells, beyond JS bitwise precision.
      // Research kits challenge the player to find a viable packing. Mark
      // only P there. Generated kits require the entire selected start.
      const masks=params.kit==="Generated"?[layout.start,...layout.packing]:[layout.start];
      masks.forEach((mask,i)=>{
        for (let j=0;j<cells.length;j++) if (Math.floor(mask/2**j)%2) cells[j]=i+1;
      });
      // The key's square 2 × 2 body is present in every rotation and flip.
      const j=cells.findIndex((_,i)=>i%n<n-1 && [0,1,n,n+1].every(d=>cells[i+d]===1));
      cx=j%n+1;
      cy=Math.floor(j/n)+1;
      marker=(x,y)=>Math.hypot(x+0.30,y)<=0.25;
    } else {
      throw Error("Reset outlines require a tray puzzle.");
    }

    // Subdivide each cell exactly, keeping strokes near 0.6 mm. A two-pixel
    // inset clears the tray corners and keeps every line under its own piece.
    const unit=2*Math.round(params.pitch/1.2), pitch=params.pitch/unit;
    const inset=2, width=n*unit-2*inset;
    const owner=(x,y)=>x<0 || y<0 || x>=n*unit || y>=n*unit ? 0 :
      cells[Math.floor(y/unit)*n+Math.floor(x/unit)];
    // A small square intersects at most two cells per axis. Its four corners
    // suffice to test the inset even at a polyomino's re-entrant corner.
    const inside=(x,y,d,id)=>owner(x-d,y-d)===id && owner(x+d,y-d)===id &&
      owner(x-d,y+d)===id && owner(x+d,y+d)===id;
    const rows=[], step=1/unit;
    function symbol(x,y) {
      if (recipe.form==="corners") {
        const a=x-n+1,b=y-n+1;
        if (Math.max(Math.abs(a),Math.abs(b))<.31)
          return [-.28,-.08,.12].some(h=>Math.abs(Math.max(a,b)-h-.14)<step*.72 && Math.min(a,b)>=h-.12);
        return marker(x,y) && Math.abs(x)+Math.abs(y)>.34-2*step;
      }
      if (Math.abs(x)>0.7 || Math.abs(y)>0.5) return false;
      // Short shaft and tooth outside the circular bow of Ferry's key.
      if (family==="ferry" && x>=-0.1 && x<0.56 &&
          (Math.abs(y)<0.05 || (x>0.40 && y>0 && y<0.21))) return true;
      return marker(x,y) && !(marker(x-step,y-step) && marker(x+step,y-step) &&
        marker(x-step,y+step) && marker(x+step,y+step));
    }
    for (let y=inset;y<width+inset;y++) {
      let row="";
      for (let x=inset;x<width+inset;x++) {
        const id=owner(x,y);
        const line=id && inside(x,y,inset,id) && !inside(x,y,inset+1,id);
        row+=line || symbol((x+0.5)/unit-cx,(y+0.5)/unit-cy)?"#":".";
      }
      rows.push(row);
    }
    return {rows,pitch};
  }
  globalThis.PuzzleReset={floor};
})();
