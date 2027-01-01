// Follow the radial slides and orbital sweeps from search.py. The printed
// parts stay flat. Only the walkthrough stands the split ring on edge.
(() => {
  "use strict";
  const {tau}=PuzzleGeometry;
  const mm=x=>+x.toFixed(2)+" mm";

  // As in build.py placed(), tip the ring 90° about X, point its opening
  // inward, then put the hoop center at radius r+L. The clipped underside
  // and the gap make the printed bounding box slightly off center.
  function upright(p) {
    const [w,h,d]=p.size;
    return {...p,size:[w,d,h],v:p.v.map(([x,y,z])=>[x,d-z,y])};
  }
  function place(parts,ring,L,r,angle) {
    const [x,y,z]=parts[1].center, radius=r+L-x;
    const c=Math.cos(angle),s=Math.sin(angle);
    const center=[radius*c-z*s,radius*s+z*c,y];
    return [parts[0],{...ring,center,rotate:angle+Math.PI}];
  }

  function relayMotion(parts,layout,reset=false) {
    const {model,motions,edges,crossings,route}=layout;
    const ring=upright(parts[1]);
    const sector=a=>1+Math.floor(((a%tau+tau)%tau)/model.angle);
    const startText=reset?
      "Hold the frame flat side down. Stand the ring upright outside sector "+sector(motions[0][1])+", with its gap facing the hub. Match the preview before threading.":
      "The split starts between the outer two rails in sector 1, with the tips above and below the frame. Choose Reassemble to thread a loose ring.";
    const winText="The ring is completely free of the frame.";
    let count=0;
    const walkthrough=motions.map(([r,a],i)=>{
      const pose=place(parts,ring,model.L,r,a);
      if (!i) return {caption:startText,parts:pose};
      const [last,angle]=motions[i-1], gate=crossings[i-1];
      let caption;
      if (reset && i===1) {
        caption="Bring the split "+mm(last-r)+" toward the frame. Keep the opening pointed at the hub.";
      } else if (!reset && i===motions.length-1) {
        caption="Pull straight out another "+mm(r-last)+". "+winText;
      } else if (gate!==null && edges[gate][2]==="arc") {
        const direction=r<last?"inward":"outward";
        caption="Slide "+direction+" "+mm(Math.abs(r-last))+" through rail "+edges[gate][3]+" in sector "+sector(a)+".";
      } else {
        const turn=Math.round(Math.abs(a-angle)*360/tau)+"° "+(a>angle?"counterclockwise":"clockwise");
        caption="Swing the whole ring "+turn+" around the center "+
          (gate===null?"inside the innermost rail to":"through the spoke opening into")+" sector "+sector(a)+".";
      }
      if (gate!==null) caption="Crossing "+(++count)+" of "+route.length+". "+caption;
      if (reset && i===motions.length-1) caption+=" The ring is back in the starting pocket.";
      return {caption,parts:pose};
    });
    const solution=[
      "Match the frame to the top view of the start. Count sectors counterclockwise from the right-hand spoke and rails from the inside out. Keep the gap facing the center.",
      ...walkthrough.slice(1).map(step=>step.caption),
      "To assemble, start outside sector "+sector(motions.at(-1)[1])+" and follow the route backward. Reverse each slide and turn."
    ].join("\n");
    return {walkthrough,startText,winText,solution};
  }

  function pose(result,step,t) {
    const {parts,walkthrough,layout:{model,motions}}=result;
    if (!step || t>=1) return walkthrough[step].parts;
    const before=walkthrough[step-1].parts;
    if (t<=0) return before;
    // The solver unwraps angles and changes just one coordinate per leg.
    // Interpolating XY directly would cut across the rail on a turn.
    const [r,a]=motions[step-1], [s,b]=motions[step], u=t*t*(3-2*t);
    return place(parts,before[1],model.L,r+(s-r)*u,a+(b-a)*u);
  }

  // The hoop reaches 2L past its inner radius. Bound the complete orbit
  // before the exit, then extend the view along the final straight pull.
  function frame({layout:{model:{L,d},motions}}) {
    const [r,a]=motions.at(-1);
    const orbit=Math.max(...motions.slice(0,-2).map(([radius])=>radius))+2*L;
    const end=r+2*L, shift=(end-orbit)/2;
    return {center:[shift*Math.cos(a),shift*Math.sin(a),0],span:orbit+end+d,floor:-L-d/2};
  }
  // Traverse the same rigid poses and intervening arcs in reverse, keeping
  // the outward pull's camera bounds and the original recipe untouched.
  function reassemble(result) {
    const {layout,parts}=result;
    const reversed={...layout,motions:layout.motions.slice().reverse(),crossings:layout.crossings.slice().reverse()};
    const {walkthrough}=relayMotion(parts,reversed,true);
    return {...result,layout:reversed,walkthrough,resetFrame:frame(result)};
  }
  globalThis.relayMotion=relayMotion;
  globalThis.RelayMotion={pose,frame,reassemble};
})();
