// Switchboard uses Breakwater's exact flip graph. The raised rails show
// which tiles run end to end, so an open side can be checked by sight.
(() => {
  "use strict";
  const G=PuzzleGeometry;
  const base=3.6, crest=base+3.2, bevel=0.4;

  // A single continuous solid. The deep groove leaves a rounded rail wide
  // enough to pinch. Its two ends are symmetric under a half turn.
  function domino(p,gap) {
    const w=2*p-gap, h=p-gap, length=w-2.8;
    const foot=G.rectangle(w,h,1.6);
    const shoulder=G.rectangle(w-2*bevel,h-2*bevel,1.6-bevel);
    const rail=G.rectangle(length,0.38*p,0.13*p);
    const cap=G.rectangle(length-2*bevel,0.38*p-2*bevel,0.13*p-bevel);
    const groove=G.rectangle(length-0.22*p,0.16*p,0.05*p);
    return G.loft([foot,0],[foot,base-bevel],[shoulder,base],
      [rail,base],[rail,crest-bevel],[cap,crest],[groove,crest],[groove,base+1]);
  }
  function anchor(p,gap) {
    // The same 48 radial samples on the square, bevel and ring keep all
    // four corners exact and leave a closed bottom beneath the recess.
    const square=r=>G.circle(1,48).map(([x,y])=>{
      const scale=r/Math.max(Math.abs(x),Math.abs(y));
      return [x*scale,y*scale];
    });
    const r=(p-gap)/2, foot=square(r), ring=G.circle(0.33*p,48), hole=G.circle(0.18*p,48);
    return G.loft([foot,0],[foot,base-bevel],[square(r-bevel),base],
      [ring,base],[ring,crest-bevel],[G.circle(0.33*p-bevel,48),crest],
      [hole,crest],[hole,base]);
  }

  // On an open side exactly one of two strips is present. The first two
  // possible starting cells of the nearest pair are adjacent, so only
  // one can be the head of a domino. Report its join in 1-based cells.
  function joins({board,open},n) {
    const k=(n-1)/2;
    const names={north:"top",west:"left",south:"bottom",east:"right"};
    return open.map(side=>{
      const row=side==="north" || side==="south";
      const lane=k+(side==="north" || side==="west"?-1:1);
      const first=row?board[lane*n+k-2]==="H":board[(k-2)*n+lane]==="V";
      const i=first?k:k+1;
      return names[side]+" edge between "+(row?"columns ":"rows ")+i+" and "+(i+1);
    }).join(" and the ");
  }
  function build(result,recipe) {
    const {pitch,gap,rule}=recipe.params, {n}=result.layout;
    const guard=rule==="Protected", engine=PuzzleLab.engines.breakwater;
    const states=engine.lesson(result.layout,result.path,guard);
    const tile=G.part("Rail",domino(pitch,gap),null,[0,0,0]);
    const ring=G.part("Center",anchor(pitch,gap),PuzzleLab.colors[0],[0,0,0]);
    const poses=new WeakMap();
    function replace(part) {
      if (part===result.parts[0]) return part;
      if (!poses.has(part)) {
        const [x,y,z]=part.center, center=[x,y,z-part.size[2]/2+crest/2];
        const next=part.name==="Center"?{...ring,center}:
          {...tile,name:part.name,color:part.color,center,rotate:part.rotate};
        poses.set(part,next);
      }
      return poses.get(part);
    }
    result.walkthrough.forEach((frame,i)=>{
      frame.parts=frame.parts.filter(p=>!p.name.endsWith("puck")).map(replace);
      const state=states[i];
      let action="Keep the ring fixed. Count from the top left.";
      if (i) {
        const [x,y]=result.path[i-1];
        const orientation=state.board[(y-1)*n+x-1]==="H"?"horizontal":"vertical";
        action="Turn the pair at column "+x+", row "+y+" so the rails lie "+orientation+".";
      }
      frame.caption=action+" The joins line up to the "+joins(state,n)+".";
    });
    result.parts=result.walkthrough[0].parts;
    result.setupText=recipe.guide?"Fit each tile to a recessed outline with the ring in the middle.":
      "Put the ring tile in the middle and match the starting rails to the diagram.";
    result.startText=result.setupText+" Leave the ring in place throughout.";
    result.winText="Match the target rails while keeping at least one edge open after every turn.";
    result.rules="Lift two parallel tiles that fill a 2 × 2 square. Turn them together a quarter turn and put them back in that square. "+
      "To check the top edge, trace a line straight up from either top corner of the ring tile. "+
      "In each of the "+(n-1)/2+" rows above it, two horizontal rails must meet end to end on that line. "+
      "If their joins line up all the way to the rim, the top is open. Check the other edges the same way. "+
      (guard?"A turn cannot touch any edge that is open before the turn. ":"")+
      "Keep at least one edge open after every turn. Win by matching every tile in the target.";
    result.print="Print flat with rails and ring facing up. All long tiles are interchangeable. "+
      "For contrast, change filament above the 3.6 mm tile base when printing the tiles separately."+
      (recipe.guide?.panel?" Keep the engraved goal panel at the far edge. Rub paint into its recesses and wipe the surface clean.":"")+
      (recipe.engraving?" Check the tray underside for the puzzle name and All Potential Puzzles. Inspect the first layers for "+recipe.engraving.pixel+" mm strokes.":"")+
      (recipe.mark==="specs"?" P gives pitch and G gives gap in millimeters.":"");
    return result;
  }
  globalThis.PuzzleSwitches={build};
})();
