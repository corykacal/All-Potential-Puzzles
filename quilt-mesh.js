// Notched Quilt · identical reversible tiles and a shallow locating tray.
(() => {
  "use strict";
  const G=PuzzleGeometry, floor=3, lip=4.5, height=6;
  function tile(w) {
    // Preserve all four corners. The V is a quarter of the way along
    // the north edge so all eight poses have different silhouettes.
    const h=w/2;
    return G.extrude([[[-h,-h],[h,-h],[h,h],[-.09*w,h],
      [-.25*w,.30*w],[-.41*w,h],[-h,h]]],height);
  }
  function tray(cols,rows,pitch,gap) {
    const m=new G.Mesh(), north=rows*pitch/2;
    const half=(pitch-6)/2+gap;
    // Subdivide the lip and each pocket together to avoid any T-junctions.
    const lines=(n,extra)=>[-n*pitch/2,...G.range(n).flatMap(i=>{
      const c=(i-(n-1)/2)*pitch;
      return [c-half,c+half];
    }),...extra,n*pitch/2].sort((a,b)=>a-b);
    const xs=lines(cols,[-5,0,5]), ys=lines(rows,[north-2]);
    function inside(x,n) {
      return Math.abs((x+n*pitch/2)%pitch-pitch/2)<half;
    }
    const levels=xs.slice(1).map((x,i)=>ys.slice(1).map((y,j)=>
      inside((x+xs[i])/2,cols) && inside((y+ys[j])/2,rows)?floor:lip));
    // Lower a single V in the outer two millimetres of the north rim.
    // Keep the full rectangular underside for the recessed kit label.
    const at=(x,y,z)=>[x,y,y===north && z===lip?lip-1.5*Math.max(0,1-Math.abs(x)/5):z];
    levels.forEach((col,i)=>col.forEach((z,j)=>{
      const x=xs[i],u=xs[i+1],y=ys[j],v=ys[j+1];
      const ring=[[x,y],[u,y],[u,v],[x,v]];
      const top=ring.map(p=>at(...p,z));
      // Mirror the diagonal between triangles on the two sloping cheeks.
      if (v===north && x<0) m.quad(top[1],top[2],top[3],top[0]);
      else m.quad(...top);
      const sides=[col[j-1],levels[i+1]?.[j],col[j+1],levels[i-1]?.[j]];
      sides.forEach((low=0,k)=>{
        if (low>=z) return;
        const t=(k+1)%4, a=at(...ring[k],low), b=at(...ring[t],low);
        m.quad(a,b,top[t],top[k]);
        if (!low) m.tri([0,0,0],b,a);
      });
    }));
    return m;
  }
  function parts({cols,rows},pitch,gap) {
    const board=G.part("Tray",tray(cols,rows,pitch,gap),PuzzleLab.dark,[0,0,lip/2]);
    const square=tile(pitch-6);
    return [board,...G.range(cols*rows).map(i=>G.part("Tile "+(i+1),square,PuzzleLab.colors[0],
      [(i%cols-(cols-1)/2)*pitch,((rows-1)/2-Math.floor(i/cols))*pitch,floor+height/2]))];
  }
  globalThis.QuiltMesh={parts,floor,lip,height};
})();
