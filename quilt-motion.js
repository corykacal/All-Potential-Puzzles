// Notched Quilt. The two mirror actions in research/puzzles/hand_probe.md
// are actual half turns about different axes in the plane of the tray.
(() => {
  "use strict";
  const G=PuzzleGeometry;
  // G.assemble turns a part over before rotating it in the plane.
  // Each of these eight orientations has a distinct notch position.
  const poses=new Map();
  for (const invert of [false,true]) {
    let x=-1,y=invert?-2:2;
    for (let i=0;i<4;i++) {
      poses.set(x+","+y,{invert,rotate:i*Math.PI/2});
      [x,y]=[-y,x];
    }
  }
  function frame(parts,layout,state,caption,move) {
    const placed=parts.map((p,i)=>{
      if (!i) return p;
      const notch=QuiltSearch.notch(layout,state,i-1).join();
      const pose=poses.get(notch);
      if (!pose) throw Error("Unknown tile orientation.");
      // Match the sheet at both endpoints. Color only helps the eye in
      // the preview. All eight states still have different silhouettes.
      const color=notch==="-1,2"?"#e8f4ff":notch==="1,-2"?p.color:"#29baac";
      return {...p,...pose,color};
    });
    return {parts:placed,state,caption,move,duration:1350};
  }

  // The vertical reach is largest for a diagonal flip. Reserve the
  // entire swept radius before turning, with 2 mm above the rim.
  const radius=p=>Math.hypot(...p.size)/2;
  const clearance=tray=>tray.center[2]+tray.size[2]/2+2;
  function frameParts(result) {
    const [tray,...tiles]=result.walkthrough[0].parts;
    return tiles.map(p=>({...p,center:[p.center[0],p.center[1],
      clearance(tray)+2*radius(p)-p.size[2]/2]}));
  }
  function ease(t) {
    const u=Math.min(1,Math.max(0,t));
    return u*u*(3-2*u);
  }
  function pose(result,step,t) {
    const after=result.walkthrough[step];
    if (!step || t>=1) return after.parts;
    const before=result.walkthrough[step-1].parts;
    if (t<=0) return before;
    const lift=ease(Math.min(t,1-t)/.23), turn=ease((t-.23)/.54);
    const c=Math.cos(Math.PI*turn), s=Math.sin(Math.PI*turn);
    const diagonal=after.move.axis==="C";
    const a=diagonal?Math.SQRT1_2:1, b=diagonal?Math.SQRT1_2:0;
    return before.map((p,i)=>{
      const q=after.parts[i];
      if (p.invert===q.invert) return p;
      const [cx,cy,cz]=p.center;
      const center=[cx,cy,cz+(clearance(before[0])+radius(p)-cz)*lift];
      if (turn===0 || turn===1) return {...(turn?q:p),center};
      // Resolve the seated mesh along the board-fixed hinge (a,b,0)
      // and its perpendicular. Rotate that perpendicular into Z. Leave
      // the local bounding-box origin where G.assemble expects it.
      const [w,d,h]=p.size;
      const v=G.assemble(p).v.map(([x,y,z])=>{
        const along=(x-cx)*a+(y-cy)*b, normal=(y-cy)*a-(x-cx)*b;
        const across=normal*c-(z-cz)*s;
        return [w/2+along*a-across*b,d/2+along*b+across*a,h/2+normal*s+(z-cz)*c];
      });
      return {...p,v,center,rotate:0,invert:false};
    });
  }
  globalThis.QuiltMotion={frame,pose,frameParts};
})();
