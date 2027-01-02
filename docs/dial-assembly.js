// Replay assembly independently of the radial moves in the Dials solution.
(() => {
  "use strict";
  const {tau}=PuzzleGeometry;
  function raise(part,dz,rotate=part.rotate) {
    const [x,y,z]=part.center;
    return {...part,center:[x,y,z+dz],rotate};
  }

  // The viewer keys its accents by face list. Give the spinning cap a
  // temporary gold sector without marking the playable or printable cap.
  function markedCap(cap) {
    const copy={...cap,f:cap.f.slice()}, [w,h]=cap.size;
    globalThis.PuzzleViewer?.highlight(copy,([x,y,z])=>{
      const a=x-w/2, b=y-h/2;
      return a>=0 && b>=a && (z===0 || b>w/4);
    });
    return copy;
  }

  function reassemble(result) {
    const home=result.walkthrough[0].parts, n=result.layout.tracks.length;
    const branched=result.layout.branched, spindle=home[n], cap=home[n+1], pin=home.at(-1);
    const {pitch,length}=result.recipe.fastener;
    const angle=cap.rotate+tau*length/pitch;
    const parts=home.slice(), gap=Math.min(28,home[0].size[0]*.14);
    // Start the lowest disc clear of the stud, even for a thick stack.
    let z=spindle.center[2]+spindle.size[2]/2;
    function park(part) {
      const bottom=z+gap;
      z=bottom+part.size[2];
      return raise(part,bottom+part.size[2]/2-part.center[2]);
    }
    for (let i=n-1;i>=0;i--) parts[i]=park(home[i]);
    const striped=markedCap(cap);
    parts[n+1]=park({...striped,rotate:angle});
    // The branching design has a pin with its own cap. It stands on its
    // flange while the discs come down over it.
    const lid=branched && home[n+2], twist=branched && tau*result.recipe.fastener.pin.length/pitch;
    if (branched) {
      parts[n+2]=park({...lid,rotate:lid.rotate+twist});
      parts[n+3]=raise(pin,pin.size[2]/2-pin.center[2]);
    } else parts[n+2]=park(pin);

    const holes=branched?"round holes":"closed ends of the slots";
    const walkthrough=[];
    function step(caption,duration) {
      walkthrough.push({caption,parts:parts.slice(),duration});
    }
    step("Set the spindle on its wide base. "+(branched?
      "Stand the pin beside it, thread up. Find the wide round hole in each slot. From above, the slot leaves it clockwise.":
      "From above, trace each slot outward from its closed end. The first bend should turn clockwise."));
    for (let i=n-1;i>=0;i--) {
      parts[i]=home[i];
      const notches=i?i+1+" edge notches":"one edge notch";
      step("Lower "+home[i].name+" ("+notches+") onto the spindle"+(branched?", with the pin through its round hole. ":". ")+
        (i===n-1?"Start with the most notches.":branched?"":"Line up the "+holes+"."));
    }
    parts[n+1]=raise(striped,length,angle);
    step("Lower the cap onto the thread with the opening facing down. The gold stripe shows how the cap turns.");
    parts[n+1]=striped;
    step("Turn clockwise by hand until the cap rests on the shoulder. Check that each disc still turns freely.",4600);
    if (branched) {
      parts[n+3]=pin;
      parts[n+2]=raise(lid,result.recipe.fastener.pin.length,lid.rotate+twist);
      step("Lift the pin a little from below and set the small cap on its thread.");
      walkthrough.push({parts:home,duration:3600,caption:"Turn the small cap clockwise until it stops. The pin slides, but it cannot fall out. The puzzle is ready."});
    } else walkthrough.push({parts:home,caption:"Line up the "+holes+". Insert the pin from above, wide end up. The puzzle is ready."});
    return {...result,assembly:true,walkthrough};
  }

  function pose({walkthrough},step,t) {
    const after=walkthrough[step].parts;
    if (!step || t>=1) return after;
    const before=walkthrough[step-1].parts;
    if (t<=0) return before;
    // One interpolation parameter for both height and unwrapped rotation
    // keeps the same thread lead even while the cap speeds up or slows down.
    const u=t*t*(3-2*t);
    return before.map((p,i)=>{
      const q=after[i];
      if (p===q) return p;
      return raise(p,(q.center[2]-p.center[2])*u,p.rotate+(q.rotate-p.rotate)*u);
    });
  }
  globalThis.DialAssembly={reassemble,pose};
})();
