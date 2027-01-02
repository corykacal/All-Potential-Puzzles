// Original MIT geometry for the Dials spindle and matching hand cap.
// Reference for printable trapezoidal thread profiles and lead-ins:
// https://github.com/BelfrySCAD/BOSL2/wiki/threading.scad#module-trapezoidal_threaded_rod
(() => {
  "use strict";
  const G=PuzzleGeometry;
  const pitch=2.4, length=8.4, boreDepth=9.2, capHeight=boreDepth+2;
  const axialPlay=0.45;
  const angles=G.range(72).map(i=>i*G.tau/72);
  const ring=radius=>angles.map(a=>{
    const r=radius(a);
    return [r*Math.cos(a),r*Math.sin(a)];
  });

  // Right-hand single start. Increasing z by one pitch and turning CCW
  // one revolution leaves the profile unchanged. The 0.4 mm lands and
  // roots join 0.8 mm deep flanks inclined at 45 degrees.
  function thread(a,z,major=3.8) {
    const phase=z/pitch-a/G.tau;
    const distance=pitch*Math.abs(phase-Math.round(phase));
    return major-Math.min(0.8,Math.max(0,distance-0.2));
  }

  function spindle(foot,hub,seat,branded,color) {
    // Widen downward for engraving. The disc support remains at world z=foot.
    const base=branded?1.8:0;
    const sections=branded?[[G.circle(36),-base],[G.circle(36),0]]:[];
    sections.push([G.circle(hub),0],[G.circle(hub),foot],[G.circle(5),foot],[G.circle(5),seat]);
    // Leave a flat stop on the smooth shank. Taper the last millimetre
    // down to a pilot small enough to enter the bore at any phase.
    for (let j=0;j<=Math.round(length*10);j++) {
      const z=j/10;
      sections.push([ring(a=>Math.min(thread(a,z),2.8+length-z)),seat+z]);
    }
    return G.part("Spindle",G.loft(...sections),color,[0,0,(seat+length-base)/2]);
  }

  function cap(seat,radialClearance) {
    const grip=ring(a=>9.2+0.4*Math.cos(18*a));
    const sections=[
      [G.circle(8.2),0],[G.circle(8.8),0.7],[grip,1.6],
      [grip,capHeight-1.6],[G.circle(8.8),capHeight-0.7],[G.circle(8.2),capHeight]
    ];
    // Print closed face down, open end up. Inverting about X for assembly
    // reverses both angle and height. z is distance UP from the seated rim.
    // A flared mouth eases entry. The blind end leaves 0.8 mm tip space.
    for (let j=0;j<=Math.round(boreDepth*10);j++) {
      const z=j/10;
      const hole=ring(a=>Math.max(4.32-z,thread(-a,z)+radialClearance));
      sections.push([hole,capHeight-z]);
    }
    return G.part("Cap",G.loft(...sections),PuzzleLab.dark,[0,0,seat+capHeight/2],0,true);
  }

  // The pin stands on a flange that hangs below the stack. Its thread rises
  // through the round starting holes, and a cap closes it above the stack.
  // Flange and cap are wider than any hole, so the pin leaves at the gates.
  // Pushed high on its cap the pin leans and both rims drag on the discs. They
  // are wide enough that it still slides with a friction of 0.5.
  // Its thread is short, so past 0.4 mm of clearance a tilted cap could slip.
  const pinThreadGap=.4, stud=6, pinPlay=.6, flange=6.4, flangeHeight=2.4, grip=8;
  function pinPair({foot,stack,radius,hole,clearance,color}) {
    const major=hole-Math.max(.35,clearance), neck=flangeHeight+stack+pinPlay, top=foot+stack, height=stud+2;
    const shaft=[[G.circle(flange-.4),0],[G.circle(flange),.4],[G.circle(flange),flangeHeight],
      [G.circle(radius),flangeHeight],[G.circle(radius),neck]];
    for (let j=1;j<=stud*10;j++) {
      const z=j/10;
      shaft.push([ring(a=>Math.min(thread(a,z,major),radius+z,major-1+stud-z)),neck+z]);
    }
    const knurl=ring(a=>grip-.3+.3*Math.cos(16*a));
    const lid=[[G.circle(grip-1.2),0],[knurl,1],[knurl,height-.8],[G.circle(grip-.9),height]];
    // The tip of the pin meets the blind end, which keeps the cap from
    // squeezing the stack.
    for (let j=0;j<=stud*10;j++) {
      const z=j/10;
      lid.push([ring(a=>Math.max(major+.52-z,thread(-a,z,major)+clearance)),height-z]);
    }
    return [G.part("Pin cap",G.loft(...lid),PuzzleLab.dark,[0,0,top+height/2],0,true),
      G.part("Pin",G.loft(...shaft),color,[0,0,top+stud-(neck+stud)/2])];
  }

  function fitSpindle(result,recipe) {
    if (recipe.family!=="dials") return;
    const i=result.parts.findIndex(p=>p.name==="Spindle");
    if (i<0 || result.parts[i+1]?.name!=="Pin") throw Error("Expected the Dials spindle and pin.");
    const branched=!!result.layout.branched, foot=branched?5.4:3;
    const seat=foot+result.layout.tracks.length*recipe.params.thickness+axialPlay;
    const shaft=spindle(foot,branched?12.5:14,seat,recipe.mark!=="none",result.parts[i].color);
    // The cap loosens with the pin. Past 0.5 mm the thread would lose its hold.
    // Version 1 links keep the cap they were shared with.
    const radialClearance=recipe.version===1?.32:Math.min(.5,Math.max(.32,recipe.params.gap));
    const lid=cap(seat,radialClearance);
    // The initial frame shares result.parts. Keep the pin last for motion.
    const poses=new Set([result.parts,...result.walkthrough.map(s=>s.parts)]);
    const pins=branched && pinPair({foot,stack:result.layout.tracks.length*recipe.params.thickness,
      radius:recipe.params.diameter/2,hole:result.pinHole,clearance:Math.min(pinThreadGap,radialClearance),color:result.parts[i+1].color});
    for (const parts of poses) {
      if (pins) {
        const [x,y]=parts[i+1].center;
        parts.splice(i+1,1,...pins.map(p=>({...p,center:[x,y,p.center[2]]})));
      }
      parts.splice(i,1,shaft,lid);
    }
    recipe.fastener={hand:"right",pitch,length,boreDepth,radialClearance,axialPlay,...(pins && {pin:{length:stud,radialClearance:Math.min(pinThreadGap,radialClearance),play:pinPlay,flange,grip}})};
    if (branched) result.print="Print the spindle and pin on their wide ends, discs flat and both caps opening up. "+
      "Find the wide round hole in each slot. From above, the slot leaves it clockwise. Set down the spindle and stand the pin beside it, thread up. Lower the discs over both, the one with the most edge notches first and the one with one notch on top. The pin goes through the round holes. Screw the large cap onto the spindle and the small cap onto the pin, clockwise by hand until they stop. Check that every disc turns freely and the pin slides.";
    else result.print="Print the spindle and pin on their wide ends, discs flat and cap opening up. "+
      "Trace each slot outward from its closed end. The first bend should turn clockwise. Stack the discs with the most edge notches first and one notch on top. Screw the cap on clockwise by hand until it rests on the shoulder. Check that every disc turns freely. Align the closed ends and insert the loose pin from above.";
  }
  globalThis.fitSpindle=fitSpindle;
})();
