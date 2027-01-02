// A Cartesian realization of the same synchronized walks as Dials.
// Load after geometry.js, core.js and dials.js. Units are millimetres.
(() => {
  "use strict";
  const G=PuzzleGeometry, {engines,colors,dark}=PuzzleLab, dials=engines.dials.legacy;
  const stride=7.2, start=14, guard=8, rail=7.5, tab=17, guideRadius=2.2;
  const name=i=>"ABC"[i];
  const quarter=G.range(11).map(j=>j*G.tau/40);

  // Spokes become vertical runs. Adjacent runs are at least 7.2 mm
  // apart, even on the smallest card. Only the final run opens out.
  function slot(levels,pitch,w,top) {
    function side(sigma) {
      const wall=[[sigma*w,start]];
      for (let j=1;j<levels.length-1;j++) {
        const x=(j-1)*stride, y=start+levels[j]*pitch;
        const sign=Math.sign(levels[j]-levels[j-1]);
        if (sigma===sign) {
          wall.push([x+w,y-sign*w],[x+stride-w,y-sign*w]);
        } else {
          for (const t of quarter) wall.push([x-w*Math.cos(t),y+sign*w*Math.sin(t)]);
          for (const t of quarter) wall.push([x+stride+w*Math.sin(t),y+sign*w*Math.cos(t)]);
        }
      }
      wall.push([(levels.length-2)*stride+sigma*w,top]);
      return wall;
    }
    const cap=G.range(19).map(j=>{
      const t=(j+1)*G.tau/40;
      return [-w*Math.cos(t),start-w*Math.sin(t)];
    });
    return [...side(-1).reverse(),...cap,...side(1)];
  }

  function card(levels,index,L,top,{pitch,diameter,gap,play,thickness}) {
    const left=-L-guard, right=L+guard, lo=left-8, hi=right+L+8;
    // Split the solid along the two slot axes. Matching seam segments
    // cancel on extrusion. A millimetre of travel beyond both extremes
    // keeps the guides clear at the first and last vertical runs.
    function seam(sign) {
      const line=[[lo,0]], r=guideRadius+play;
      for (const x of [left,right]) {
        for (const a of quarter) line.push([x-1-r*Math.cos(a),sign*r*Math.sin(a)]);
        for (const a of quarter) line.push([x+L+1+r*Math.sin(a),sign*r*Math.cos(a)]);
      }
      return [...line,[hi,0]].reverse();
    }
    const upper=[...seam(1),[lo,rail-2],[lo+2,rail],[-guard-2,rail],
      [-guard,rail+2],[-guard,top-2],[-guard+2,top],
      ...slot(levels,pitch,diameter/2+gap,top),[right-2,top],[right,top-2]];
    for (let h=levels.at(-1)-1;h>=0;h--) {
      const y=start+pitch*h;
      upper.push([right,y+1],[right-1.2,y],[right,y-1]);
    }
    upper.push([right,rail+2],[right+2,rail],[hi-2,rail],[hi,rail-2]);

    // Stagger the grips so every layer can be held from above. One,
    // two or three notches identify each even when printed in one color.
    const grip=[-L-4,L/2,2*L+4][index];
    const lower=[...seam(-1),[lo,2-rail],[lo+2,-rail],
      [grip-6,-rail],[grip-5,-rail-1],[grip-5,1-tab],[grip-4,-tab]];
    for (let i=0;i<=index;i++) {
      const x=grip+(i-index/2)*2.6;
      lower.push([x-0.9,-tab],[x,1.2-tab],[x+0.9,-tab]);
    }
    lower.push([grip+4,-tab],[grip+5,1-tab],[grip+5,-rail-1],
      [grip+6,-rail],[hi-2,-rail],[hi,2-rail]);
    return G.extrude([upper,lower],thickness);
  }

  function directions(tracks,path,pitch) {
    const words=tracks.map(({levels})=>levels.slice(1).flatMap((end,i)=>
      Array(Math.abs(end-levels[i])).fill({lane:i,sign:Math.sign(end-levels[i])})));
    const prev=tracks.map(()=>0), turns=[];
    for (let j=1;j<path.length;j++) {
      const a=path[j-1], b=path[j];
      const edges=words.map((w,i)=>w[Math.min(a[i],b[i])]);
      const sign=edges[0].sign*(b[0]-a[0]), changes=[];
      edges.forEach(({lane},i)=>{
        const dx=lane-prev[i];
        if (dx) changes.push(name(i)+(dx>0?" left":" right"));
        prev[i]=lane;
      });
      if (changes.length || sign!==turns.at(-1)?.sign) turns.push({changes,sign,count:0});
      turns.at(-1).count++;
    }
    const steps=turns.map(({changes,sign,count},i)=>
      (i+1)+". "+[...changes,(sign>0?"up ":"down ")+count].join(", ")).join("\n");
    return {runs:turns.length,steps:"Face the grips toward you. Keep both guides still and the pin on its starting vertical line. Each listed card moves one lane ("+stride+" mm) under the pin. Then slide the pin up toward the exit or down toward the grips in "+pitch+" mm intervals. Continue clear of all cards on the last move.\n\n"+steps};
  }

  const labels={discs:"Card count",pairs:"Turn pairs per card",levels:"Vertical intervals",
    thickness:"Card thickness (mm)",play:"Guide clearance per side (mm)"};
  engines.cards={
    title:"Cards", subtitle:"Synchronized slides",
    fields:dials.fields.map(([id,label,...limits])=>[id,labels[id]||label,...limits]),
    defaults:dials.defaults, solve:dials.solve,
    build(params,level,seed) {
      const {layout:{tracks},path}=dials.build(params,level,seed);
      const {pitch,thickness,diameter}=params, stack=thickness*tracks.length;
      const L=(tracks[0].levels.length-2)*stride, top=start+tracks[0].levels.at(-1)*pitch-1;
      const middle=(top-tab)/2;
      const parts=tracks.map(({levels},i)=>G.part("Card "+name(i),
        card(levels,i,L,top,params),colors[i+1],[0,0,stack-(i+0.5)*thickness]));
      // At any local lane x in [0,L], translating a card by -x puts
      // both stationary guide pins inside that card's registration slots.
      function pin(label,r,x,y,color) {
        const h=stack+6;
        parts.push(G.part(label,G.peg(5.5,r,4,h),color,[x-L/2,y-middle,h/2],0,true));
      }
      pin("Left guide",guideRadius,-L-guard,0,dark);
      pin("Right guide",guideRadius,L+guard,0,dark);
      pin("Travel pin",diameter/2,0,start,colors[0]);
      const {steps,runs}=directions(tracks,path,pitch);
      const fixed=params.profile==="Research 57"?"This reference uses three cards, three turn pairs and five intervals. ":"";
      return {parts,layout:{tracks},path,metric:[path.length-1,"crossings"],secondary:[runs,"vertical runs"],
        rules:fixed+"Slide each card sideways along the two guides. Move the travel pin along the shared path until it exits the far edge of every card. Each complete vertical interval counts once. Sideways motion is free. Keep all cards flat and pins upright and engaged. This is a hand-guided model, with no captive lock.",
        print:"Print the cards flat and the three pins on their heads. Stack cards face up on a flat table, A on top, with the notched grips toward you. One notch is A, two B, three C. Align the lower rails. From above, put the two thicker pins at the left ends of the long slots and the thin pin at the closed start of the track. Keep pins seated on the table. Right-edge marks show the levels below the exit.",
        solution:steps};
    }
  };
})();
