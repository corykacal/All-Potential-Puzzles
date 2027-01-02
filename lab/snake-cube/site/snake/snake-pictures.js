// Start and Win pictures of the Snake: both solids as plain cubes, seen from
// above, in front and the right. They show which cells are filled and nothing
// else. The chain would give the answer away.
(() => {
  "use strict";
  const ink="#17344f";
  const X=[.876,.193], Y=[.482,-.352], Z=[0,-.916]; // one cube to the right, back and up, on paper
  const at=p=>[0,1].map(i=>p[0]*X[i]+p[1]*Y[i]+p[2]*Z[i]);
  // Three tints that stay apart in grayscale.
  const sides=[
    {color:"#d1604f",next:[1,0,0],corners:[[1,0,0],[1,1,0],[1,1,1],[1,0,1]]},
    {color:"#ff9d8f",next:[0,-1,0],corners:[[0,0,0],[1,0,0],[1,0,1],[0,0,1]]},
    {color:"#fff0ee",next:[0,0,1],corners:[[0,0,1],[1,0,1],[1,1,1],[0,1,1]]}];
  const add=(p,q)=>p.map((v,i)=>v+q[i]);

  // Visible faces, far to near.
  function faces(cells) {
    const full=new Set(cells.map(String));
    return [...cells].sort((p,q)=>p[2]-q[2] || q[1]-p[1] || p[0]-q[0]).flatMap(p=>
      sides.filter(s=>!full.has(add(p,s.next).join())).map(s=>({color:s.color,points:s.corners.map(c=>at(add(p,c)))})));
  }
  function box(list) {
    const all=list.flatMap(f=>f.points), lo=[0,1].map(i=>Math.min(...all.map(p=>p[i]))), hi=[0,1].map(i=>Math.max(...all.map(p=>p[i])));
    return {lo,size:hi.map((v,i)=>v-lo[i])};
  }
  const short=v=>String(+v.toFixed(3));
  function draw(list,[x,y],scale=1) {
    const polygon=(f,fill,width)=>'<polygon points="'+f.points.map(p=>short(x+p[0]*scale)+","+short(y+p[1]*scale)).join(" ")+
      '" fill="'+fill+'" stroke="'+ink+'" stroke-width="'+short(width)+'" stroke-linejoin="round"/>';
    // A thick line around the solid, then thin ones between its cubes.
    const thick=.06+.14*scale, thin=.02+.025*scale;
    return list.map(f=>polygon(f,ink,thick)).join("")+list.map(f=>polygon(f,f.color,thin)).join("");
  }
  const around=cells=>{const [w,d]=[0,1].map(i=>Math.max(...cells.map(p=>p[i]))+Math.min(...cells.map(p=>p[i]))); return cells.map(([x,y,z])=>[w-x,d-y,z]);};
  // Is every layer from front to back the same? Then the back shows nothing new.
  function even(cells) {
    const full=new Set(cells.map(String)), deep=[...new Set(cells.map(p=>p[1]))];
    return cells.every(([x,,z])=>deep.every(y=>full.has([x,y,z].join())));
  }

  // One solid, with a small view from behind in the corner that keeps the
  // drawing largest. Returns a function of the final side length.
  const small=.46, edge=.25;
  function plan(cells) {
    const front=faces(cells), a=box(front);
    if (even(cells)) return {side:Math.max(...a.size)+2*edge,put:side=>draw(front,a.size.map((v,i)=>(side-v)/2-a.lo[i]))};
    const back=faces(around(cells)), b=box(back), size=b.size.map(v=>v*small);
    const marks=front.flatMap(f=>[...f.points,...f.points.map((p,i)=>p.map((v,k)=>(v+f.points[(i+1)%4][k])/2)),f.points[0].map((v,k)=>(v+f.points[2][k])/2)]);
    for (let side=Math.max(...a.size)+2*edge;;side+=.1) for (const corner of [[1,0],[0,0],[1,1],[0,1]]) {
      const main=corner.map((c,i)=>(c?edge:side-edge-a.size[i])-a.lo[i]);
      const inset=corner.map((c,i)=>c?side-edge-size[i]:edge);
      if (marks.some(p=>p.every((v,i)=>v+main[i]>inset[i]-.3 && v+main[i]<inset[i]+size[i]+.3))) continue;
      return {side,put:full=>{
        const shift=(full-side)/2;
        return draw(front,main.map(v=>v+shift))+draw(back,inset.map((v,i)=>v+shift-b.lo[i]*small),small);
      }};
    }
  }
  const svg=(side,contents,label)=>'<svg class="board" role="img" xmlns="http://www.w3.org/2000/svg" viewBox="0 0 '+short(side)+' '+short(side)+'" aria-label="'+label+'">'+
    '<rect x="0" y="0" width="'+short(side)+'" height="'+short(side)+'" rx="0" fill="#ffffff"/>'+contents+'</svg>';

  // Both pictures use one scale, so the cubes have the same size in each.
  function pictures({solids,diagrams}) {
    const plans=solids.map(plan), side=Math.max(...plans.map(p=>p.side));
    return plans.map((p,i)=>({svg:svg(side,p.put(side),diagrams[i]),
      caption:(i?"Win · ":"Start · ")+diagrams[i]+(even(solids[i])?"":". Small view from behind")}));
  }
  function show(result,container) {
    container.replaceChildren();
    for (const {svg,caption} of pictures(result)) {
      const f=document.createElement("figure"), label=document.createElement("figcaption");
      f.innerHTML=svg; label.textContent=caption;
      f.append(label); container.append(f);
    }
  }
  // A plain picture for the menu.
  function thumb(cells) {
    const list=faces(cells), {lo,size}=box(list), side=Math.max(...size)+.5;
    return '<svg aria-hidden="true" viewBox="0 0 '+short(side)+' '+short(side)+'">'+draw(list,size.map((v,i)=>(side-v)/2-lo[i]))+'</svg>';
  }
  globalThis.SnakePictures={pictures,show,thumb,even,faces};
})();
