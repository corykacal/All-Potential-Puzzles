// Replay the solver's moving-dot path, retaining the identities of the printed pieces.
(() => {
  "use strict";
  const cell=(x,y)=>"("+x+", "+y+")";

  function build(result,recipe,challenge) {
    const {n}=recipe.layout, pitch=recipe.params.pitch, k=(n+1)/2;
    const {colors}=PuzzleLab;
    let parts=result.parts;
    const frames=[{parts,caption:result.startText,dotMove:null}];
    for (const {type,x,y,toX,toY} of challenge.path) {
      // Board coordinates start at (1, 1) at upper left, world Y points up.
      const a=(x-k)*pitch, b=(k-y)*pitch;
      let caption, changed=0;
      if (type==="swap") {
        const dx=(toX-x)*pitch, dy=(y-toY)*pitch;
        // The same domino occupies cells 2 and 3 before, 1 and 2 after.
        parts=parts.map(part=>{
          const [px,py,z]=part.center;
          if (part.name==="Center") {
            changed++;
            return {...part,center:[a+dx,b+dy,z]};
          }
          if (!part.name.startsWith("Domino ") ||
              Math.abs(px-a-.75*dx)>1e-6 || Math.abs(py-b-.75*dy)>1e-6) return part;
          changed++;
          return {...part,center:[a+.25*dx,b+.25*dy,z]};
        });
        const direction=dx>0?"left":dx<0?"right":dy>0?"down":"up";
        caption="Lift the dot at "+cell(x,y)+". Slide the domino one square "+direction+
          " into the gap. Put the dot at "+cell(toX,toY)+".";
      } else {
        const cx=a+pitch/2, cy=b-pitch/2;
        parts=parts.map(part=>{
          if (!part.name.startsWith("Domino ")) return part;
          const [px,py,z]=part.center, dx=px-cx, dy=py-cy;
          if (Math.abs(dx)>pitch/2+1e-6 || Math.abs(dy)>pitch/2+1e-6) return part;
          const horizontal=part.rotate!==0;
          changed++;
          caption="Use "+cell(x,y)+" as the top left of a 2 × 2 square. Turn the pair clockwise from "+
            (horizontal?"vertical to horizontal.":"horizontal to vertical.");
          return {...part,center:[cx+dy,cy-dx,z],rotate:horizontal?0:Math.PI/2,
            color:colors[horizontal?1:2]};
        });
      }
      if (changed!==2) throw Error("The moving dot step does not match the tiles.");
      frames.push({parts,caption,dotMove:type});
    }
    frames.at(-1).caption+=" The pattern matches. Solved.";
    result.solution="Count (column, row) from the top left. For a turn, use the top left cell of the square.\n\n"+
      frames.slice(1).map(({caption},i)=>(i+1)+". "+caption).join("\n");
    result.walkthrough=frames;
    return frames;
  }

  function pose(before,after,t) {
    if (t<=0) return before;
    if (t>=1) return after;
    const dot=before.findIndex(p=>p.name==="Center");
    const moved=i=>before[i].center.some((v,j)=>v!==after[i].center[j]);
    if (!moved(dot)) return PuzzleMotion.breakwater(before,after,t);

    // Lift clear of every post before sliding. Keep the domino on the tray.
    const ceiling=Math.max(...before.map(p=>p.center[2]+p.size[2]/2))+3;
    const lift=ceiling+before[dot].size[2]/2-before[dot].center[2];
    const ease=u=>u<=0?0:u>=1?1:u*u*(3-2*u);
    const up=ease(Math.min(t,1-t)/.26), across=ease((t-.26)/.48);
    return before.map((p,i)=>{
      if (!moved(i)) return p;
      const center=p.center.map((v,j)=>v+(after[i].center[j]-v)*across);
      if (i===dot) center[2]+=lift*up;
      return {...p,center};
    });
  }

  globalThis.PuzzleDotMotion={build,pose};
})();
