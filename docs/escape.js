// Finish Breakwater with the two physical slides from research/barrier_census.md.
// All coordinates here use millimetres, +Y north (top of the printed diagram).
(() => {
  "use strict";

  // Closest point on the continuous segment, including both endpoints.
  function clear(posts,radius,[x,y],[u,v]) {
    const dx=u-x, dy=v-y, square=dx*dx+dy*dy;
    return posts.every(({center:[a,b]})=>{
      const t=Math.max(0,Math.min(1,((a-x)*dx+(b-y)*dy)/square));
      return Math.hypot(x+t*dx-a,y+t*dy-b)>radius;
    });
  }

  function build(result,recipe) {
    const {goal,n}=result.layout, {pitch,post}=recipe.params;
    const {open}=PuzzleLab.engines.breakwater.frame(goal,n);
    const parts=result.walkthrough.at(-1).parts, tray=parts[0];
    const index=parts.findIndex(p=>p.name==="Small puck"), puck=parts[index];
    const posts=parts.filter(p=>p.name.startsWith("Domino "));
    const radius=puck.size[0]/2, exclusion=radius+pitch*post/200;
    const z=puck.center[2], half=pitch/2;
    // The rim is lower than the playing surface. The optional guide at
    // the north edge is lower still. Keep the puck flat through release.
    if (z-puck.size[2]/2<=tray.center[2]+tray.size[2]/2)
      throw Error("The rim blocks a flat exit.");
    const reach=tray.size[0]/2+radius+1;
    const directions=[["east",1,0],["south",0,-1],["west",-1,0],["north",0,1]];
    for (const [side,x,y] of directions) {
      if (!open.includes(side)) continue;
      // Two possible four-cell strips on each side. The middle of either
      // strip is offset half a cell from the central row or column.
      for (const sign of [-1,1]) {
        const a=sign*y*half, b=sign*x*half;
        const bend=[a+x*half,b+y*half], out=[a+x*reach,b+y*reach];
        if (!clear(posts,exclusion,puck.center,bend) || !clear(posts,exclusion,bend,out)) continue;
        const diagonal=(bend[1]>0?"north":"south")+(bend[0]>0?"east":"west");
        const steps=[
          [bend,"Slide the puck diagonally "+diagonal+", half a cell in each direction."],
          [out,"Slide straight "+side+" between the posts. Support the puck as it clears the edge."]
        ];
        for (const [point,caption] of steps) {
          const pose=parts.slice();
          pose[index]={...puck,center:[...point,z]};
          result.walkthrough.push({escape:true,caption,parts:pose});
        }
        result.solution+="\n\n"+steps.map(s=>s[1]).join(" ");
        return;
      }
    }
    throw Error("No clear exit for the puck on the final board.");
  }
  globalThis.PuzzleEscape={build};
})();
