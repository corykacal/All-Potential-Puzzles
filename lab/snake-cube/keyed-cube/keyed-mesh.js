// Keyed Cube solids: a board of raised pegs inside a lattice of low rails,
// and a cube with one shaped pocket per face and a hollow cove on every edge.
//
// Why the cube cannot slide or wander. Each cell border carries a half-round
// rail of radius R centred on the line the cube tips about. Every cube edge is
// cut back by a quarter-round cove of radius R+c about the edge line itself.
// While the cube turns about a border line the cove turns about the same line,
// so rail and cove stay in contact through the whole quarter turn, like a
// hinge. For the rails alongside, take a cube point at distance d inside a side
// face, a from the near edge and b up. The cove leaves d^2+min(a,b)^2 >= R^2,
// and its height a sin t+b cos t is at least min(a,b), so it stays outside the
// rail too. Rails on all four sides re-centre the cube each time it lands.
(() => {
  "use strict";
  const G=PuzzleGeometry, K=KeyedShapes, range=G.range, ARC=8; // ARC even
  const DARK=globalThis.PuzzleLab?.dark||"#28323c", LIGHT=globalThis.PuzzleLab?.colors?.[0]||"#d9a441";

  function measure(params={}) {
    const side=params.side||K.NOMINAL, k=side/K.NOMINAL;
    const clearance=params.clearance??.4, peg=params.peg??Math.round(30*k)/10;
    const p={side,clearance,peg,
      rail:2*k, slack:params.slack??.25, // rail radius, cove minus rail
      draft:.45, round:.5, // the peg top is smaller by draft; most of it in the top edge
      mouth:.3,            // pocket mouth chamfer, also hides first-layer squash
      depth:peg+.6, base:params.base??2.4, rim:.8, top:10*k};
    if (!(side>=24 && side<=40)) throw Error("Choose a cube side from 24 to 40 mm.");
    if (!(peg>=2 && peg<=.1*side)) throw Error("Choose a peg height from 2 mm to a tenth of the cube side.");
    if (!(clearance>=.3 && clearance<=.6)) throw Error("Choose a peg clearance from 0.3 to 0.6 mm.");
    if (!(p.slack>=.15 && p.slack<=clearance-.0999)) throw Error("The rails must fit closer than the pegs.");
    return p;
  }

  // Flat region with holes -> triangles on the given points only. Integer
  // micrometre coordinates, holes joined to the outside by shortest free seams.
  const turnOf=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
  const same=(a,b)=>a[0]===b[0] && a[1]===b[1];
  function region(outer,holes) {
    const grid=l=>l.map(([x,y],i)=>[Math.round(x*1e6),Math.round(y*1e6),[x,y]]);
    let loop=grid(outer);
    const rest=holes.map(h=>grid(h).reverse());
    const cuts=(a,b,l)=>l.some((p,i)=>{
      const q=l[(i+1)%l.length];
      if (same(p,a)||same(p,b)||same(q,a)||same(q,b)) return false;
      return turnOf(a,b,p)*turnOf(a,b,q)<=0 && turnOf(p,q,a)*turnOf(p,q,b)<=0;
    });
    const faces=(l,i,b)=>{ // b lies inside the corner at l[i]
      const p=l[(i+l.length-1)%l.length], a=l[i], n=l[(i+1)%l.length];
      return turnOf(p,a,n)>=0 ? turnOf(p,a,b)>0 && turnOf(a,n,b)>0 : turnOf(p,a,b)>0 || turnOf(a,n,b)>0;
    };
    while (rest.length) {
      const seams=[];
      rest.forEach((h,r)=>h.forEach((b,j)=>loop.forEach((a,i)=>seams.push([(a[0]-b[0])**2+(a[1]-b[1])**2,r,j,i]))));
      seams.sort((a,b)=>a[0]-b[0]);
      const s=seams.find(([,r,j,i])=>faces(loop,i,rest[r][j]) && faces(rest[r],j,loop[i]) &&
        ![loop,...rest].some(l=>cuts(loop[i],rest[r][j],l)));
      if (!s) throw Error("The pocket outline could not be joined to its face.");
      const [,r,j,i]=s, h=rest.splice(r,1)[0];
      loop=[...loop.slice(0,i+1),...h.slice(j),...h.slice(0,j+1),...loop.slice(i)];
    }
    const out=[];
    while (loop.length>3) {
      let best=-1, score=0;
      for (let i=0;i<loop.length;i++) { // the plumpest ear
        const a=loop[(i+loop.length-1)%loop.length], b=loop[i], c=loop[(i+1)%loop.length];
        const area=turnOf(a,b,c);
        if (area<=1e6) continue;
        const long=Math.max(...[[a,b],[b,c],[c,a]].map(([p,q])=>(p[0]-q[0])**2+(p[1]-q[1])**2));
        if (area/long<=score) continue;
        if (loop.some(p=>!same(p,a) && !same(p,b) && !same(p,c) &&
            turnOf(a,b,p)>=0 && turnOf(b,c,p)>=0 && turnOf(c,a,p)>=0)) continue;
        best=i; score=area/long;
      }
      if (best<0) throw Error("The face could not be triangulated.");
      const n=loop.length;
      out.push([loop[(best+n-1)%n],loop[best],loop[(best+1)%n]].map(p=>p[2]));
      loop.splice(best,1);
    }
    out.push(loop.map(p=>p[2]));
    return out;
  }
  // Put flat art on a surface. place(x,y,z) must keep handedness unless flip.
  function pen(m,place,flip) {
    const tri=(a,b,c)=>flip?m.tri(place(...a),place(...c),place(...b)):m.tri(place(...a),place(...b),place(...c));
    return {
      fill(outer,holes,z) { for (const t of region(outer,holes)) tri(...t.map(p=>[...p,z])); },
      wall(from,z0,to,z1) { // z rises from..to with the solid inside a CCW loop
        from.forEach((p,i)=>{
          const j=(i+1)%from.length, a=[...p,z0], b=[...from[j],z0], c=[...to[j],z1], d=[...to[i],z1];
          tri(a,b,c); tri(a,c,d);
        });
      }
    };
  }

  const pegRings=(id,p,q=0)=>{
    const at=grow=>K.outline(id,{side:p.side,grow,quarter:q});
    const more=K.LIBRARY[K.id(id)].draft||0;
    return [[at(0),0],[at(-.15-more),p.peg-p.round],[at(-p.draft-more),p.peg]];
  };
  const pocketRings=(id,p,q=0)=>{
    const at=grow=>K.outline(id,{side:p.side,grow,quarter:q});
    return [[at(p.clearance+p.mouth),0],[at(p.clearance),p.mouth],[at(p.clearance),p.depth]];
  };

  // ---- cube. Play pose, z up. Face art is drawn so that after the named tip
  // brings a face down, its hole at quarter 0 equals the peg at quarter 0.
  const FACES={
    bottom:(u,v,w,h)=>[u,v,-h+w], top:(u,v,w,h)=>[u,-v,h-w],
    east:(u,v,w,h)=>[h-w,v,u], west:(u,v,w,h)=>[-h+w,v,-u],
    north:(u,v,w,h)=>[u,h-w,v], south:(u,v,w,h)=>[u,-h+w,-v]
  };
  const spec=v=>typeof v==="object"?{id:K.id(v.id),yaw:v.yaw||0}:{id:K.id(v),yaw:0};
  function cubeMesh(cube,p) {
    const m=new G.Mesh(), h=p.side/2, r=p.rail+p.slack;
    for (const [name,f] of Object.entries(FACES)) {
      const {id,yaw}=spec(cube[name]), rings=pocketRings(id,p,yaw);
      // w points into the solid, so the frame (u,v,w) is left handed outside.
      const o=f(0,0,0,h), e=[f(1,0,0,h),f(0,1,0,h),f(0,0,-1,h)].map(x=>G.sub(x,o));
      const pn=pen(m,(u,v,w)=>f(u,v,w,h),G.dot(G.cross(e[0],e[1]),e[2])<0);
      pn.fill(G.rectangle(2*(h-r),2*(h-r)),rings[0][0],0);
      rings[0][0].forEach((_,l)=>{
        // Pocket walls: the solid is outside the loop and depth counts inward.
        for (let i=0;i<2;i++) pn.wall(rings[i][0][l],rings[i][1],rings[i+1][0][l],rings[i+1][1]);
        pn.fill(rings[2][0][l],[],p.depth);
      });
    }
    const a=range(ARC+1).map(i=>{const t=Math.PI/2*i/ARC; return [r*Math.cos(t),r*Math.sin(t)];});
    const end=([x,y])=>h-Math.max(x,y);
    for (let axis=0;axis<3;axis++) for (const su of [1,-1]) for (const sv of [1,-1]) {
      const point=([x,y],s)=>{
        const q=[0,0,0]; q[axis]=s*end([x,y]); q[(axis+1)%3]=su*(h-x); q[(axis+2)%3]=sv*(h-y); return q;
      };
      for (let i=0;i<ARC;i++) {
        const q=[point(a[i],-1),point(a[i+1],-1),point(a[i+1],1),point(a[i],1)];
        m.quad(...(su*sv>0?q.reverse():q));
      }
    }
    return m;
  }

  // ---- board. z=0 is the floor the cube stands on. Origin at the centre.
  function boardMesh(board,p) {
    const {cols,rows,cells}=board, s=p.side, m=new G.Mesh(), pn=pen(m,(x,y,z)=>[x,y,z],false);
    const steps=range(ARC+1).map(i=>{const t=Math.PI/2*i/ARC; return [p.rail*Math.sin(t),p.rail*Math.cos(t)];});
    steps[ARC][1]=0;
    const square=(w)=>G.rectangle(w,w);
    for (let row=0;row<rows;row++) for (let x=0;x<cols;x++) {
      const c=[(x+.5-cols/2)*s,(rows/2-row-.5)*s], at=l=>l.map(([u,v])=>[u+c[0],v+c[1]]);
      // Rails: nested squares going down from the border line to the floor.
      for (let i=0;i<ARC;i++) pn.wall(at(square(s-2*steps[i][0])),steps[i][1],at(square(s-2*steps[i+1][0])),steps[i+1][1]);
      const floor=at(square(s-2*p.rail)), ch=cells[row][x];
      if (ch===".") pn.fill(floor,[],0);
      else if (ch==="#") { // a blunt block: the cube strikes it and cannot land
        const foot=at(square(s-2*p.rail-2)), head=at(square(s-2*p.rail-2-p.top*.7));
        pn.fill(floor,[foot],0); pn.wall(foot,0,head,p.top); pn.fill(head,[],p.top);
      } else {
        const {id,yaw}=spec(board.pegs?.[ch]??ch), rings=pegRings(id,p,yaw).map(([l,z])=>[l.map(at),z]);
        pn.fill(floor,rings[0][0],0);
        rings[0][0].forEach((_,l)=>{
          for (let i=0;i<2;i++) pn.wall(rings[i][0][l],rings[i][1],rings[i+1][0][l],rings[i+1][1]);
          pn.fill(rings[2][0][l],[],p.peg);
        });
      }
    }
    // Outside half of the border rail, rounded at the corners, then the edge.
    const X=cols*s/2, Y=rows*s/2, N=4, dirs=[[1,0],[0,1],[-1,0],[0,-1]], corner=[[X,-Y],[X,Y],[-X,Y],[-X,-Y]];
    const ring=(d)=>corner.flatMap((c,i)=>{
      const n=i%2?cols:rows, e=corner[(i+1)%4], a=dirs[i], b=dirs[(i+1)%4];
      const run=range(n+1).map(j=>[c[0]+(e[0]-c[0])*j/n+d*a[0],c[1]+(e[1]-c[1])*j/n+d*a[1]]);
      const bend=range(N-1).map(j=>{const t=Math.PI/2*((j+1)/N);
        return [e[0]+d*(a[0]*Math.cos(t)+b[0]*Math.sin(t)),e[1]+d*(a[1]*Math.cos(t)+b[1]*Math.sin(t))];});
      return [...run,...bend];
    });
    const levels=[...steps,[p.rail+p.rim,0],[p.rail+p.rim,.4-p.base],[p.rail+p.rim-.4,-p.base]];
    for (let i=levels.length-1;i>0;i--) {
      const A=ring(levels[i][0]), B=ring(levels[i-1][0]), za=levels[i][1], zb=levels[i-1][1];
      A.forEach((q,j)=>{
        const k=(j+1)%A.length, a=[...q,za], b=[...A[k],za], c=[...B[k],zb], d=[...B[j],zb];
        m.tri(a,b,c[0]===d[0]&&c[1]===d[1]?d:c);
        if (!(c[0]===d[0]&&c[1]===d[1])) m.tri(a,c,d);
      });
    }
    const foot=ring(levels.at(-1)[0]);
    for (const t of region(foot,[])) m.tri(...t.map(q=>[...q,-p.base]).reverse());
    return m;
  }

  // Which way up to print the cube: a pocket roof over the bed is a bridge in
  // every direction, a pocket in a side wall bridges only its own flat top.
  function bridges(cube,p) {
    return Object.fromEntries(Object.keys(FACES).map(f=>{
      const loops=K.outline(spec(cube[f]).id,{side:p.side,grow:p.clearance});
      // Largest inscribed circle: the longest unsupported span over the bed.
      let best=0;
      for (const l of loops) for (let x=-13;x<=13;x+=.5) for (let y=-13;y<=13;y+=.5) {
        let inside=false, d=1e9;
        l.forEach((a,i)=>{
          const b=l[(i+1)%l.length];
          if ((a[1]>y)!==(b[1]>y) && x<a[0]+(y-a[1])*(b[0]-a[0])/(b[1]-a[1])) inside=!inside;
          const t=Math.max(0,Math.min(1,((x-a[0])*(b[0]-a[0])+(y-a[1])*(b[1]-a[1]))/((b[0]-a[0])**2+(b[1]-a[1])**2)));
          d=Math.min(d,Math.hypot(a[0]+t*(b[0]-a[0])-x,a[1]+t*(b[1]-a[1])-y));
        });
        if (inside) best=Math.max(best,2*d);
      }
      return [f,best];
    }));
  }

  function kit(board,params={}) {
    const p=measure(params), {cols,rows,cells,cube,start}=board;
    if (cells.length!==rows || cells.some(r=>r.length!==cols)) throw Error("Board size does not match its rows.");
    const size=Math.max(cols,rows)*p.side+2*(p.rail+p.rim);
    if (size>(params.bed||220)) throw Error("This board is wider than the print bed. Choose a smaller cube.");
    const parts=[G.part("Board",boardMesh(board,p),DARK,[0,0,0])];
    parts[0].center=[0,0,parts[0].size[2]/2];
    const floor=p.base, at=start||{x:0,y:0};
    parts.push(G.part("Cube",cubeMesh(cube,p),LIGHT,
      [(at.x+.5-cols/2)*p.side,(at.y+.5-rows/2)*p.side,floor+p.side/2]));
    parts.forEach(q=>G.check(q));
    const span=bridges(cube,p), down=Object.keys(span).reduce((a,b)=>span[b]<span[a]-1e-9?b:a);
    return {parts,params:p,floor,size,bridges:span,printDown:down};
  }
  // The cube turned so the chosen face is on the bed (see kit().printDown).
  function printCube(part,down) {
    const R={bottom:([x,y,z])=>[x,y,z],top:([x,y,z])=>[x,-y,-z],east:([x,y,z])=>[z,y,-x],
      west:([x,y,z])=>[-z,y,x],north:([x,y,z])=>[x,z,-y],south:([x,y,z])=>[x,-z,y]}[down];
    return G.part(part.name,{v:part.v.map(v=>R(v)),f:part.f},part.color,part.center);
  }
  globalThis.KeyedMesh={kit,measure,cubeMesh,boardMesh,pegRings,pocketRings,bridges,printCube,region};
})();
