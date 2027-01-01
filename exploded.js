// Exploded poses are for inspection only. Keep the print meshes and the
// solver's assembly frames intact, including each part's handedness.
(() => {
  "use strict";
  const G=PuzzleGeometry;
  function blocks({walkthrough,path,parts,recipe}) {
    const {pitch}=recipe.params;
    const pieces=walkthrough.at(-1).parts.map(p=>({...p,center:p.center.slice()}));
    const group=mask=>pieces.filter((_,i)=>mask&(1<<i));
    const edge=(set,d,side)=>Math.max(...set.map(p=>side*p.center[d]+p.size[d]/2));

    // Split both halves of each join along the verified axis. Compute
    // space for the inner splits first, so opening the outer groups
    // leaves room for every piece in the two expanded subassemblies.
    for (const [s,t,d] of path) {
      const high=group(s), low=group(t);
      const gap=pitch*(d===2?2:.85);
      const shift=Math.max(0,edge(low,d,1)+edge(high,d,-1)+gap)/2;
      for (const p of high) p.center[d]+=shift;
      for (const p of low) p.center[d]-=shift;
    }
    const stand=parts[pieces.length];
    if (stand) {
      const mid=d=>(edge(pieces,d,1)-edge(pieces,d,-1))/2;
      const below=-edge(pieces,2,-1)-stand.size[2]/2-stand.size[1]*.75;
      pieces.push({...stand,center:[mid(0),mid(1),below]});
    }
    return pieces;
  }

  function relay({walkthrough,layout,parts}) {
    const [frame,ring]=walkthrough.at(-1).parts;
    const {outer,d,pitch}=layout.model;
    const [r,a]=layout.motions.at(-1), x=Math.cos(a), y=Math.sin(a);
    // Continue the last straight pull. Clear even the frame's bounding
    // square on diagonal exits, allowing half a wire diameter per part.
    const extra=Math.max(.65*pitch,(outer+d+.5*pitch)/Math.max(Math.abs(x),Math.abs(y))-r);
    const [u,v,z]=ring.center;
    const pose=[frame,{...ring,center:[u+extra*x,v+extra*y,z]}];
    const token=parts[2];
    if (token) {
      const side=outer+d/2+.65*pitch+token.size[0]/2;
      pose.push({...token,center:[x<0?side:-side,0,token.center[2]]});
    }
    return pose;
  }

  globalThis.explodeAssembly=result=>
    (result.recipe.family==="blocks"?blocks(result):relay(result)).map(p=>G.assemble(p));
})();
