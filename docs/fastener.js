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
  function thread(a,z) {
    const phase=z/pitch-a/G.tau;
    const distance=pitch*Math.abs(phase-Math.round(phase));
    return 3.8-Math.min(0.8,Math.max(0,distance-0.2));
  }

  function spindle(seat,branded,color) {
    // Widen downward for engraving. The disc support remains at world z=3.
    const base=branded?1.8:0;
    const sections=branded?[[G.circle(36),-base],[G.circle(36),0]]:[];
    sections.push([G.circle(14),0],[G.circle(14),3],[G.circle(5),3],[G.circle(5),seat]);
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

  function fitSpindle(result,recipe) {
    if (recipe.family!=="dials") return;
    const i=result.parts.findIndex(p=>p.name==="Spindle");
    if (i<0 || result.parts[i+1]?.name!=="Pin") throw Error("Expected the Dials spindle and pin.");
    const seat=3+result.layout.tracks.length*recipe.params.thickness+axialPlay;
    const shaft=spindle(seat,recipe.mark!=="none",result.parts[i].color);
    // The cap loosens with the pin. Past 0.5 mm the thread would lose its hold.
    // Version 1 links keep the cap they were shared with.
    const radialClearance=recipe.version===1?.32:Math.min(.5,Math.max(.32,recipe.params.gap));
    const lid=cap(seat,radialClearance);
    // The initial frame shares result.parts. Keep the pin last for motion.
    const poses=new Set([result.parts,...result.walkthrough.map(s=>s.parts)]);
    for (const parts of poses) parts.splice(i,1,shaft,lid);
    recipe.fastener={hand:"right",pitch,length,boreDepth,radialClearance,axialPlay};
    result.print="Print the spindle and pin on their wide ends, discs flat and cap opening up. "+
      (result.layout.branched?"Find the wide round hole in each slot. From above, the slot leaves it clockwise.":
        "Trace each slot outward from its closed end. The first bend should turn clockwise.")+" Stack the discs with the most edge notches first and one notch on top. Screw the cap on clockwise by hand until it rests on the shoulder. Check that every disc turns freely. "+(result.layout.branched?"Line up the round holes":"Align the closed ends")+" and insert the loose pin from above.";
  }
  globalThis.fitSpindle=fitSpindle;
})();
