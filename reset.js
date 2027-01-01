// Registration for removable lids. The playing surface stays flat and
// the V remains visible when the tray is full. North is +Y in assembly.
(() => {
  "use strict";
  const G=PuzzleGeometry;
  function orientLidTray(result) {
    const tray=result.parts[0], [width,,top]=tray.size;
    // Called before the underside label. The lowest raised plane is
    // the tray floor, including on the adjustable-height Ferry tray.
    const floor=Math.min(...tray.v.map(p=>p[2]).filter(z=>z>0));
    const half=width/2-2.6;
    function ring(offset) {
      const edge=half+offset, points=G.rectangle(2*edge,2*edge,.25+offset);
      // The lid's matching V is eight millimetres across. Add the same
      // subdivisions to both sides of the rim to avoid a pinched mesh.
      points.splice(points.length/4,0,[4,edge],[0,edge],[-4,edge]);
      return points;
    }
    const outer=ring(2.6),inner=ring(0);
    const mesh=G.loft([outer,0],[outer,top],[inner,top],[inner,floor]);
    for (const v of mesh.v) if (v[2]===top && v[1]>0 && v[0]===0) v[2]-=1.4;
    const marked=G.part(tray.name,mesh,tray.color,tray.center);
    result.parts[0]=marked;
    for (const frame of result.walkthrough) frame.parts[0]=marked;
  }
  globalThis.PuzzleReset={orientLidTray};
})();
