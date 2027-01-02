// Removable goal checkers. Print face-down with the locating lip facing up.
// Local Y is reversed: turning the checker over about X puts north at the back.
(() => {
  "use strict";
  const G=PuzzleGeometry;
  const drop=3.2, play=.45, wall=3.2;

  function gate({goal},n,p,gap) {
    // Enlarge the nominal union of the five occupied cells. The printed
    // key is inset by gap/2, giving 0.8 mm clearance at every straight edge.
    const d=.8-gap/2, half=n*p/2+1.5, boxes=[];
    for (let i=0;i<n*n;i++) if (Math.floor(goal/2**i)%2) {
      const x=(i%n-n/2)*p,y=(Math.floor(i/n)-n/2)*p;
      boxes.push([x-d,y-d,x+p+d,y+p+d]);
    }
    function cuts(axis) {
      const values=[-half,half,...boxes.flatMap(b=>[b[axis],b[axis+2]])];
      return [...new Set(values)].sort((a,b)=>a-b);
    }
    const xs=cuts(0), ys=cuts(1), sectors=[];
    for (let i=1;i<xs.length;i++) for (let j=1;j<ys.length;j++) {
      const l=xs[i-1],r=xs[i],a=ys[j-1],b=ys[j],x=(l+r)/2,y=(a+b)/2;
      if (!boxes.some(([u,v,w,h])=>x>u && x<w && y>v && y<h))
        sectors.push([[l,a],[r,a],[r,b],[l,b]]);
    }
    return {sectors,xs,ys,clearance:.8};
  }

  // Match every deck subdivision to the inner sides of a square collar.
  // The outer rim's V lines up with the notch in the tray.
  function shell({sectors,xs,ys},rim,thickness) {
    const outer=rim+wall;
    for (let i=0;i<4;i++) {
      const transform=([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]][i];
      const axis=i%2?ys:xs;
      const edge=i<2?axis:axis.slice().reverse().map(x=>-x);
      const side=[[-rim,-rim],[rim,-rim]];
      sectors.push([...side,...edge.map(x=>[x,axis[0]]).reverse()].map(transform));
      const notch=i===0?[[-4,-outer],[0,-outer+1.8],[4,-outer]]:[];
      sectors.push([[-outer,-outer],...notch,[outer,-outer],...side.reverse()].map(transform));
    }
    const mesh=G.extrude(sectors,thickness), {v,f}=mesh;
    const span=i=>Math.max(Math.abs(v[i][0]),Math.abs(v[i][1]));
    // Raise only the lip's outer vertices and its own copies of the inner
    // vertices. Bridge the split seam without adding any buried faces.
    const raised=new Map(), join=[];
    function high(i) {
      if (span(i)>rim+1e-5) return i;
      if (!raised.has(i)) raised.set(i,v.push([v[i][0],v[i][1],thickness+drop])-1);
      return raised.get(i);
    }
    for (const face of f) {
      if (face.some(i=>v[i][2]===0) || !face.some(i=>span(i)>rim+1e-5)) continue;
      const top=face.map(high);
      face.forEach((a,k)=>{
        const j=(k+1)%3,b=face[j];
        if (a!==top[k] && b!==top[j]) join.push([a,b,top[j]],[a,top[j],top[k]]);
      });
      face.splice(0,3,...top);
    }
    v.forEach((q,i)=>{ if (q[2]>0 && span(i)>rim+1e-5) q[2]=thickness+drop; });
    f.push(...join);
    return mesh;
  }

  function thickenKey(result,extra) {
    const key=result.parts[1], size=key.size.slice();
    size[2]+=extra;
    const v=key.v.map(([x,y,z])=>[x,y,z>key.size[2]/2?z+extra:z]);
    const poses=new Map();
    function replace(parts) {
      const k=parts[1], [x,y,z]=k.center;
      if (!poses.has(k)) poses.set(k,{...k,size,v,center:[x,y,z+extra/2]});
      const next=parts.slice();
      next[1]=poses.get(k);
      return next;
    }
    result.parts=replace(result.parts);
    for (const step of result.walkthrough) step.parts=replace(step.parts);
  }

  function build(result,recipe) {
    const {family,params,layout}=recipe, {pitch:p,gap}=params;
    if (family!=="ferry") throw Error("Choose a Ferry tray with a key lid.");
    const name="Key lid";
    const n=layout.n||layout.side||5, w=result.parts[0].size[0], index=result.parts.length;
    const deck=gate(layout,n,p,gap);
    const thickness=n*p>180?3.2:2.4, rim=w/2+play;
    const seatZ=params.floor+params.depth;
    const center=[0,0,seatZ+(thickness-drop)/2];
    const mesh=shell(deck,rim,thickness);
    const park=[-w/2-rim-wall-8,0,(thickness+drop)/2];
    const checker=G.part(name,mesh,"#71849b",park,0,true);
    thickenKey(result,thickness+1.6);
    result.parts=[...result.parts,checker];
    result.checker={index,center,seatZ,thickness};
    recipe.checker={...result.checker,name,clearance:deck.clearance,play,drop};
    result.print+=" Print the "+name+" flat with its lip up. Set it aside while playing. To check the goal, "+
      "seat P first. "+
      "Turn the checker lip down with the V-notch toward the back. Lower it straight over the rim. "+
      "The taller key should project through the opening."+
      " The checker should rest flat on the pieces without force.";
    result.winText+=" The raised key fits the lid.";
    return result.checker;
  }
  globalThis.PuzzleGates={build};
})();
