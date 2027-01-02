// Flat drawings for Pockets: the six outlines, the faces of the cube, and the
// Start and Win pictures for the guide and the challenge sheet. The outlines are
// the ones the pegs are built from, so a picture can't drift from the part.
(() => {
  "use strict";
  const ink="#17344f", tray="#364e60", floor="#eff3f1", white="#ffffff", body="#ffe3a0";
  const n3=x=>+x.toFixed(3);
  const polygon=(points,fill,stroke,width)=>'<polygon points="'+points.map(p=>p.map(n3).join(",")).join(" ")+'" fill="'+fill+'"'+
    (stroke?' stroke="'+stroke+'" stroke-width="'+width+'" stroke-linejoin="round"':"")+'/>';
  const rect=(x,y,w,h,fill,r=0,stroke="",width=0)=>'<rect x="'+n3(x)+'" y="'+n3(y)+'" width="'+n3(w)+'" height="'+n3(h)+'" rx="'+r+'" fill="'+fill+'"'+
    (stroke?' stroke="'+stroke+'" stroke-width="'+width+'"':"")+'/>';

  // The printed outlines, one per shape, centered and measured in cells.
  const outlines=r=>PocketsMesh.outlines(r.recipe.params.pitch);
  const engine=()=>PuzzleLab.engines.pockets;
  const colors=r=>engine().names.map((_,id)=>engine().peg(r.parts,id).color);
  const move=(loop,x,y,s=1)=>loop.map(([u,v])=>[x+s*u,y+s*v]);

  const knob=Array.from({length:32},(_,i)=>[.22*Math.cos(Math.PI*i/16),.22*Math.sin(Math.PI*i/16)]);

  // One side of the cube as a small square picture. An empty pocket is a dark
  // hole. A full one is solid and light, so it reads without color too.
  function face(r,shape,full) {
    const paints=globalThis.PuzzleViewer?.paints||{}, paint=c=>paints[c]||c;
    const loop=move(outlines(r)[shape],0,0,48);
    return '<svg viewBox="-24 -24 48 48" aria-hidden="true">'+rect(-23,-23,46,46,full?"#fff4d0":"#ffd460",3,"#182446",2)+
      (full?polygon(loop,paint(colors(r)[shape]),"#182446",2):polygon(loop,"#182446","#fff1c0",1.5))+'</svg>';
  }

  // One shape of the row that fills up. An outline at first, solid once it is in.
  function mark(r,shape,full) {
    const paints=globalThis.PuzzleViewer?.paints||{}, tint=colors(r)[shape];
    return '<svg viewBox="-24 -24 48 48" aria-hidden="true">'+polygon(move(outlines(r)[shape],0,0,56),full?paints[tint]||tint:"none","#182446",full?3:2)+'</svg>';
  }

  // ---- Start and Win --------------------------------------------------------
  const board=(n,body,label)=>'<svg class="board" role="img" xmlns="http://www.w3.org/2000/svg" viewBox="-.39 -.39 '+
    (n+.78)+' '+(n+.78)+'" aria-label="'+label+'">'+body+'</svg>';
  function start(r) {
    const {side:n,cells}=r.layout, loops=outlines(r), tints=colors(r);
    let svg=rect(-.14,-.14,n+.28,n+.28,tray,.16), where=[];
    [...cells].forEach((c,i)=>{
      const x=i%n, y=Math.floor(i/n), place="column "+(x+1)+", row "+(y+1);
      svg+=rect(x+.016,y+.016,.968,.968,floor,.04);
      if (c==="#") {
        // A post seen from above: a dark pad with a round knob. No peg looks like it.
        svg+=rect(x+.14,y+.14,.72,.72,ink,.12)+polygon(move(knob,x+.5,y+.5),"#b9c9d8");
        where.push("Post at "+place);
      } else if (c!==".") {
        // A heavy frame shows where the cube stands first.
        if (c==="0") svg+=rect(x+.07,y+.07,.86,.86,white,.05,ink,.07);
        svg+=polygon(move(loops[c],x+.5,y+.5),tints[c],ink,.035);
        where.push(engine().names[c][0].toUpperCase()+engine().names[c].slice(1)+" at "+place);
      }
    });
    return board(n,svg,"Start from above. "+where.join(". ")+". The cube starts on the star.");
  }
  // Both halves of the finished cube, so that all six shapes can be seen.
  function goal(r) {
    const loops=outlines(r), tints=colors(r);
    const right=[.88,.22], left=[-.74,.33], down=[0,.94];
    function cube([x,y],s,top,front,side) {
      const quad=([a,b],[u,v],[w,h],id,fill)=>{
        const at=([p,q])=>[x+s*(a+(p+.5)*u+(q+.5)*w),y+s*(b+(p+.5)*v+(q+.5)*h)];
        return polygon([[-.5,-.5],[.5,-.5],[.5,.5],[-.5,.5]].map(at),fill,ink,.06)+polygon(loops[id].map(at),tints[id],ink,.045);
      };
      return quad([0,0],right,left,top,"#fff1cc")+quad(left,right,down,front,body)+
        quad([left[0]+right[0],left[1]+right[1]],[-left[0],-left[1]],down,side,"#e8c06a");
    }
    return board(4,cube([.86,-.18],1.3,1,3,4)+cube([2.46,1.93],1.3,0,5,2),
      "Win. The cube from two sides. All six pockets are full: "+engine().names.join(", ")+".");
  }
  // The same two figures as the other families, for the guide and the PDF.
  function show(r,container) {
    container.replaceChildren();
    for (const [svg,caption] of [[start(r),"Start · Cube on the star"],[goal(r),"Win · All six shapes are in"]]) {
      const f=document.createElement("figure"), label=document.createElement("figcaption");
      f.innerHTML=svg;
      label.textContent=caption;
      f.append(label);
      container.append(f);
    }
  }
  globalThis.PocketsArt={outlines,face,mark,start,goal,show};
})();
