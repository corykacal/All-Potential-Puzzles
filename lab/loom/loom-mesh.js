// Printed parts of Loom in mm: one frame, square rods, beads, and the card.
// Only the card changes from puzzle to puzzle.
//
// x runs along the card's way. The card goes in at the right and comes out at
// the left, so from above it looks like its text map. Sloped card edges slide
// under sloped rails: that holds the card down and keeps it out upside down.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.PuzzleSolid) require("../../docs/solid.js");
  const {disc,rect,union,difference,intersection,offset,layers,stack}=PuzzleSolid;
  const range=n=>Array.from({length:n},(_,i)=>i), rows=6, places=7;

  function sizes({pitch:P=8,clearance:c=.3}={}) {
    const s={P,c,rows,places,wall:1.6,base:1.2,groove:2.6,floor:2,bar:5,slope:1.8,brim:1};
    s.lane=P-s.wall; s.pin=s.lane/2-2*c; s.thick=s.base+s.groove;
    s.rim=rows/2*P+1.2; s.flange=s.rim+s.slope;            // half widths of the card, top and bottom
    s.inner=s.rim+c+.1; s.channel=s.flange+c; s.outer=s.flange+5; s.end=(places+1)/2*P;
    s.under=s.floor+s.thick+c+.5;                          // underside of the beads
    s.hole=s.bar+2*c; s.sole=1.8; s.axis=s.under+s.sole+s.hole/2;
    s.cap=s.axis+s.hole/2+1.6; s.bore=s.bar+c; s.top=s.axis+s.bore/2+1.7;
    s.bead=[s.hole+3.6,P+2.4]; s.head=6; s.tip=s.inner+4.2;
    return s;
  }
  const rowY=(s,r)=>((rows-1)/2-r)*s.P;
  const placeX=(s,k)=>((places-1)/2-k)*s.P;

  // The open lanes of a map, with round ends and round wall corners.
  function lanes(s,map) {
    const {length:L,across,down}=LoomRules.roads(map), h=s.lane/2;
    const X=k=>(k-(L-1)/2)*s.P, Y=r=>rowY(s,r), list=[];
    const right=(r,k)=>across[r*(L+1)+k+1], below=(r,k)=>r<rows-1 && down[r*L+k];
    for (const r of range(rows)) for (const k of range(L)) {
      const used=across[r*(L+1)+k] || right(r,k) || below(r,k) || r && down[(r-1)*L+k];
      if (used) list.push(disc(X(k),Y(r),h,32));
      if (k<L-1 && right(r,k)) list.push(rect(X(k),Y(r)-h,X(k+1),Y(r)+h));
      if (below(r,k)) list.push(rect(X(k)-h,Y(r+1),X(k)+h,Y(r)));
      if (k<L-1 && right(r,k) && below(r,k) && right(r+1,k) && below(r,k+1)) list.push(rect(X(k),Y(r+1),X(k+1),Y(r)));
    }
    for (const r of range(rows)) {
      if (across[r*(L+1)]) list.push(rect(-200,Y(r)-h,X(0),Y(r)+h));
      if (across[r*(L+1)+L]) list.push(rect(X(L-1),Y(r)-h,200,Y(r)+h));
    }
    const far=L*s.P/2+s.wall/2;                            // the air past both ends, so doorways get round corners too
    return {far,open:offset(offset(union(...list,rect(-200,-200,-far,200),rect(far,-200,200,200)),.7),-.7)};
  }
  function card(s,map) {
    const {far,open}=lanes(s,map), cut=2.5;                // the end with the cut corners goes in first
    const plan=w=>[[[-far,-w+cut],[-far+cut,-w],[far-.6,-w],[far,-w+.6],[far,w-.6],[far-.6,w],[-far+cut,w],[-far,w-cut]]];
    const whole=plan(s.flange), core=intersection(whole,rect(-200,-s.rim,200,s.rim)), side=difference(whole,core);
    return stack([
      {region:whole,z0:0,z1:s.brim,c0:.4},
      {region:side,z0:s.brim,z1:(x,y)=>s.brim+s.flange-Math.abs(y)},
      {region:core,z0:s.brim,z1:s.base},
      {region:difference(core,open),z0:s.base,z1:s.thick}]);
  }
  function frame(s) {
    const H=s.end, both=(y0,y1)=>union(rect(-H,y0,H,y1),rect(-H,-y1,H,-y0));
    const slots=[-1,0,1].map(k=>offset(rect(-H+15,k*13-2.5,H-15,k*13+2.5),1.5));
    const thumb=[-H,H].map(x=>disc(x,0,10,64));
    const plate=difference(rect(-H,-s.outer,H,s.outer),...slots,...thumb);
    const wall=both(s.channel,s.outer), lip=both(s.inner,s.channel), rail=both(s.inner,s.outer);
    const lean=s.floor+s.brim+s.flange+s.c*Math.SQRT2, b=s.bore/2;
    // Rods come in from the front, through one rail, and end inside the other.
    const holes=range(places).map(k=>rect(placeX(s,k)-b,-s.outer-1,placeX(s,k)+b,s.tip+.3));
    return stack([
      {region:plate,z0:0,z1:s.floor,c0:.4},
      {region:wall,z0:s.floor,z1:s.axis-b},
      {region:lip,z0:(x,y)=>lean-Math.abs(y),z1:s.axis-b},
      {region:difference(rail,...holes),z0:s.axis-b,z1:s.axis+b},
      {region:rail,z0:s.axis+b,z1:s.top,c1:.8}]);
  }
  // A rod holds by two low ribs that squeeze into the front rail.
  function rod(s) {
    const w=s.bar/2, rib=s.bore/2+.15, y=-s.outer, h=s.head/2+.7;
    const shaft=[[[-w,y-1],[w,y-1],[w,y+1],[rib,y+1.6],[rib,y+4],[w,y+4.6],[w,s.tip-1],[w-1,s.tip],[1-w,s.tip],[-w,s.tip-1],[-w,y+4.6],[-rib,y+4],[-rib,y+1.6],[-w,y+1]]];
    const head=rect(-h,y-.2-s.head,h,y-.2);
    return layers([{region:union(shaft,head),z0:0,z1:s.bar},{region:head,z0:s.bar,z1:s.bar+2}]);
  }
  // Printed with its top on the plate and the pin pointing up. Here it is the right way up, pin down.
  function bead(s) {
    const [a,b]=s.bead.map(x=>x/2), body=rect(-a,-b,a,b), low=s.under, h=s.hole/2, groove=rect(-a-1,-.8,a+1,.8);
    const foot=s.floor+s.base+s.c+.3;
    return stack([
      {region:disc(0,0,s.pin,48),z0:foot,z1:low,c0:.5},
      {region:body,z0:low,z1:s.axis-h},
      {region:difference(body,rect(-h,-b-1,h,b+1)),z0:s.axis-h,z1:s.axis+h},
      {region:difference(body,groove),z0:s.axis+h,z1:s.cap,c1:.6},
      {region:intersection(body,groove),z0:s.axis+h,z1:(x,y)=>s.cap-.8+Math.abs(y)}],{creases:[[[-a,0],[a,0]]]});
  }

  function parts(layout,p) {
    const s=sizes(p), {map,rods,start}=layout, L=LoomRules.roads(map).length, {colors,dark}=PuzzleLab;
    const put=(name,m,color,[dx,dy,dz]=[0,0,0],flip=false)=>{
      const v=m.v.map(([x,y,z])=>[x+dx,y+dy,z+dz]), {lo,size}=PuzzleGeometry.bounds(v);
      return PuzzleGeometry.part(name,{v:flip?m.v.map(([x,y,z])=>[x,-y,-z]):m.v,f:m.f},color,lo.map((x,i)=>x+size[i]/2),0,flip);
    };
    const x=rods.map(k=>placeX(s,k+first(rods))), shaft=rod(s), one=bead(s);
    // At the start the card's first column stands one step before the first rod.
    return [put("Frame",frame(s),dark),
      put("Card",card(s,map),colors[0],[x[0]+s.P+(L-1)/2*s.P,0,s.floor]),
      ...rods.flatMap((_,i)=>[put("Rod "+(i+1),shaft,colors[2],[x[i],0,s.axis-s.bar/2]),
        put("Bead "+(i+1),one,colors[1],[x[i],rowY(s,start[i]),0],true)])];
  }
  // The first hole in use. The rods stand in the middle of the frame.
  const first=rods=>Math.floor((places-1-Math.max(...rods))/2);
  globalThis.LoomMesh={parts,sizes,rows,places,first};
})();
