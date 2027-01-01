// Integrate the visible guide with a tray whose floor and underside are finished.
(() => {
  "use strict";
  const G=PuzzleGeometry;
  const thickness=2.4;

  // The straight rear face has one bottom edge and one top edge. Each end
  // of the seam below needs one new vertex at the guide's top surface.
  function back(part) {
    const faces=part.f.filter(face=>face.every(i=>part.v[i][1]===part.size[1]));
    const ids=[...new Set(faces.flat())].sort((i,j)=>
      part.v[i][2]-part.v[j][2] || part.v[i][0]-part.v[j][0]);
    if (faces.length!==2 || ids.length!==4 || ids.some((i,k)=>
        part.v[i][2] !== (k<2?0:part.size[2]) || part.v[i][0]!==part.v[ids[k%2]][0]))
      throw Error("The guide needs a straight back wall on the tray.");
    return {faces:new Set(faces),ids};
  }

  function addGuideShelf(part,rows,pitch) {
    const [w,h,z]=part.size, tray=back(part);
    const left=part.v[tray.ids[0]][0], width=part.v[tray.ids[1]][0]-left;
    const depth=rows.length*pitch+6;
    if (!(z>thickness && width>4 && depth>6)) throw Error("Check guide dimensions.");

    // Round the two free corners. Rotating the underside engraving half a
    // turn around X brings the text upright with its first row at maximum Y.
    const rounded=G.rectangle(width,depth,2);
    const rim=[[width/2,depth/2],[-width/2,depth/2],...rounded.slice(rounded.length/2)];
    const blank=G.part("Guide",G.loft([rim,0],[rim,thickness]),part.color,[0,0,0]);
    const plate=engraveBottom(blank,rows,pitch,0.6), join=back(plate);
    const extra=plate.size[1], v=part.v.slice(), f=[];
    const remap=plate.v.map(([x,y,t],i)=>{
      if (i===join.ids[2]) return tray.ids[0];
      if (i===join.ids[3]) return tray.ids[1];
      return v.push([left+x,h+(extra-y),thickness-t])-1;
    });
    for (const face of plate.f)
      if (!join.faces.has(face)) f.push(face.map(i=>remap[i]));

    // Keep the old tray bottom edge, shorten the rear wall above the shelf
    // and subdivide the two adjoining corner triangles to avoid T-junctions.
    const split=tray.ids.map((_,i)=>remap[join.ids[i%2]]);
    const seam=new Map(tray.ids.map((id,i)=>[id,split[i]]));
    for (const face of part.f) {
      if (tray.faces.has(face)) {
        f.push(face.map(i=>i===tray.ids[0] || i===tray.ids[1]?seam.get(i):i));
        continue;
      }
      const k=face.findIndex((a,i)=>seam.has(a) && seam.get(a)===seam.get(face[(i+1)%3]));
      if (k<0) f.push(face);
      else {
        const a=face[k], b=face[(k+1)%3], c=face[(k+2)%3], middle=seam.get(a);
        f.push([a,middle,c],[middle,b,c]);
      }
    }
    const center=part.center.slice();
    center[1]+=extra/2;
    return {...part,v,f,size:[w,h+extra,z],center};
  }
  globalThis.addGuideShelf=addGuideShelf;
})();
