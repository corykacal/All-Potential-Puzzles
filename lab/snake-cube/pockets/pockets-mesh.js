// Pockets solids: a board of rails and low nubs, a cube with one empty pocket
// per face, six loose pegs that click into their pockets, and posts.
// Needs docs/geometry.js, docs/core.js and pockets-shapes.js. Millimetres.
//
//   PocketsMesh.kit(layout,{pitch,clearance,posts}) -> parts in the start pose
//   PocketsMesh.place(parts,layout,state)  -> parts posed for a game state
//   PocketsMesh.tip(parts,before,dir,t)    -> parts at fraction t of a roll;
//       parts are the ones place() gave for the state before the roll
//   PocketsMesh.coupon({pitch,clearance})  -> small test plate for the click
//   PocketsMesh.outlines(pitch)            -> the six peg outlines in cells
//
// Why the cube cannot slide or wander: each cell border carries a half-round
// rail of radius R about the line the cube tips over, and each cube edge is
// cut back by a quarter-round cove of radius R+slack about the same line, so
// the two stay in contact through the whole quarter turn like a hinge. The
// proof and the sweep are in ../keyed-cube (keyed-mesh.js, fit_check.py).
(() => {
  "use strict";
  const G=PuzzleGeometry, S=PocketsShapes, range=G.range, ARC=8; // ARC even
  const lab=globalThis.PuzzleLab, palette=lab?.colors||["#eeaa3d","#528fb5","#2a9b8c","#dd7152","#8678b7","#82b268","#3b6c91","#cf758c"];
  const COLORS={board:lab?.dark||"#394e61",cube:palette[0],post:palette[6],pegs:[7,1,2,3,5,4].map(i=>palette[i])};
  const names=()=>globalThis.PocketsGame?.shapes||S.NAMES; // the game's words, so captions and parts agree

  function measure(params={}) {
    const pitch=params.pitch??S.NOMINAL, k=pitch/S.NOMINAL, clearance=params.clearance??.4;
    if (!(pitch>=34 && pitch<=46)) throw Error("Choose a cell width from 34 to 46 mm.");
    if (!(clearance>=.25 && clearance<=.6)) throw Error("Choose a peg clearance from 0.25 to 0.6 mm.");
    return {pitch,k,clearance,
      rail:2.35*k, slack:.25,            // rail radius, cove minus rail
      peg:4, edge:.4,                    // peg thickness, chamfer on both its rims
      bump:.74, flank:1.18,              // spring bump past the rim, height of either flank (32 degrees)
      nick:1, lip:.9,                    // nail nick: depth, and the rim left above it
      seat:.2,                           // a held peg sits this far inside the face
      groove:.5,                         // depth of the click groove in the pocket wall
      depth:4.7, mouth:.75,              // pocket depth with .5 to spare for a sagging roof, mouth funnel
      scoop:4*k, sill:3.3,               // nail scoop: a round slot of this radius and depth in the pocket wall
      nub:1, reach:6.1*k, play:.18,        // diamond nub: height, half its diagonal, play in the recess on each side
      base:2.4, rim:.8, post:25*k, bed:params.bed??256};
  }

  // Flat region with holes -> triangles on the given points only. Integer
  // nanometre coordinates, holes joined to the outside by shortest free seams.
  const turnOf=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
  const same=(a,b)=>a[0]===b[0] && a[1]===b[1];
  function region(outer,holes) {
    const grid=l=>l.map(([x,y])=>[Math.round(x*1e6),Math.round(y*1e6),[x,y]]);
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
        // A point just outside the cut counts too, or a straight row of points
        // is sliced off as a flat leftover.
        const near=-200*Math.hypot(a[0]-c[0],a[1]-c[1]);
        if (loop.some(p=>!same(p,a) && !same(p,b) && !same(p,c) &&
            turnOf(a,b,p)>=0 && turnOf(b,c,p)>=0 && turnOf(c,a,p)>=near)) continue;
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
      fill(outer,holes,z,down=false) { for (const t of region(outer,holes)) tri(...(down?t.reverse():t).map(p=>[...p,z])); },
      wall(from,z0,to,z1) { // z rises from..to with the solid inside a CCW loop
        from.forEach((p,i)=>{
          const j=(i+1)%from.length, a=[...p,z0], b=[...from[j],z0], c=[...to[j],z1], d=[...to[i],z1];
          tri(a,b,c); tri(a,c,d);
        });
      },
      stack(rings) { for (let i=1;i<rings.length;i++) this.wall(...rings[i-1],...rings[i]); }
    };
  }
  const flat=(x,y,z)=>[x,y,z];
  const diamond=(r,grow=0)=>{const d=r+grow*Math.SQRT2, c=.5; return [[d-c,-c],[d-c,c],[c,d-c],[-c,d-c],[c-d,c],[c-d,-c],[-c,c-d],[c,c-d]];};

  // ---- the nub on every cell and the recess that fits over it
  // The nub is a diamond, because its corners lie where every peg is widest
  // below the slits. It stops a loose peg from turning as well as sliding. Above
  // 0.3 mm it narrows, so a held peg, which hangs a little higher, clears it.
  const nubRings=p=>[[diamond(p.reach),0],[diamond(p.reach),.3],[diamond(p.reach,-.12),.5],[diamond(p.reach,-.5),p.nub]];
  const recessRings=p=>[[diamond(p.reach,p.play+.3),0],[diamond(p.reach,p.play),.3],[diamond(p.reach,p.play),p.nub+.3]];

  // ---- pegs. Every level has the same points, so the walls join up. The rim
  // moves with height: in at both chamfers and nicks, out at the spring bumps.
  function pegLevels(id,p) {
    const {loop}=S.peg(id), T=p.peg, z0=T/2;
    const ramp=(z,a,b)=>Math.max(0,Math.min(1,(b-Math.abs(z-z0))/(b-a))); // 1 within a of the middle, 0 past b
    const levels=[0,p.edge,z0-.1-p.flank,p.lip,z0-.1]; levels.push(...levels.slice().reverse().map(z=>T-z));
    const ring=z=>loop.map(({p:[x,y],n,way,rim,bump,nick})=>{
      if (!rim) return [x*p.k,y*p.k];
      const d=bump*p.bump*ramp(z,.1,.1+p.flank)-Math.max(0,p.edge-Math.min(z,T-z)), e=nick*p.nick*ramp(z,.1,z0-p.lip);
      return [x*p.k+n[0]*d-way[0]*e,y*p.k+n[1]*d-way[1]*e];
    });
    return levels.map(z=>[ring(z),z]);
  }
  function pegMesh(id,p) {
    const m=new G.Mesh(), pn=pen(m,flat,false), T=p.peg, rings=pegLevels(id,p), hole=recessRings(p);
    pn.fill(rings[0][0],[hole[0][0]],0,true);
    pen(m,flat,true).stack(hole);
    pn.fill(hole[2][0],[],hole[2][1],true);
    pn.stack(rings);
    // Both sides are alike: a peg cannot be laid down the wrong way up.
    const top=hole.map(([l,z])=>[l,T-z]);
    pn.fill(rings.at(-1)[0],[top[0][0]],T);
    pen(m,flat,true).stack(top.slice().reverse());
    pn.fill(top[2][0],[],top[2][1]);
    return m;
  }

  // ---- cube. Reference pose, z up. Shape id on each face, star down.
  const FACES=[ // face art drawn with (u,v) in the face and w into the solid
    (u,v,w,h)=>[u,v,-h+w], (u,v,w,h)=>[u,-v,h-w], (u,v,w,h)=>[u,h-w,v],
    (u,v,w,h)=>[u,-h+w,-v], (u,v,w,h)=>[h-w,v,u], (u,v,w,h)=>[-h+w,v,-u]];
  const pocketRings=(id,p)=>{
    const {loop,way,dip}=S.pocket(id), base=loop.map(([x,y])=>[x*p.k,y*p.k]), c=p.clearance, z0=p.peg/2+p.seat, g=p.groove;
    const at=(grow,z)=>{
      const r=z>p.sill?0:p.scoop+(z?0:p.mouth-.35);
      return [S.offset(base,grow).map(([x,y])=>{ // the wall, or the round slot where that reaches further out
        const u=x*way[0]+y*way[1], v=y*way[0]-x*way[1];
        if (u<0 || Math.abs(v)>=r) return [x,y];
        const w=Math.max(u,dip*p.k+Math.sqrt(r*r-v*v)); return [w*way[0]-v*way[1],w*way[1]+v*way[0]];
      }),z];
    };
    // The funnel may not be wider than the round inner corners of the outline.
    return [at(Math.min(c+p.mouth,1.5*p.k-.05),0),at(c,p.mouth),at(c,z0-g-.1),at(c+g,z0-.1),at(c+g,z0+.1),at(c,z0+g+.1),at(c,p.sill),at(c,p.sill+.5),at(c,p.depth)];
  };
  function pocketFace(m,f,h,half,rings) {
    // w points into the solid, so the frame (u,v,w) is left handed outside.
    const o=f(0,0,0,h), e=[f(1,0,0,h),f(0,1,0,h),f(0,0,-1,h)].map(x=>G.sub(x,o));
    const pn=pen(m,(u,v,w)=>f(u,v,w,h),G.dot(G.cross(e[0],e[1]),e[2])<0);
    pn.fill(G.rectangle(2*half,2*half),rings.length?[rings[0][0]]:[],0);
    pn.stack(rings);
    if (rings.length) pn.fill(rings.at(-1)[0],[],rings.at(-1)[1]);
  }
  function cubeMesh(p) {
    const m=new G.Mesh(), h=p.pitch/2, r=p.rail+p.slack;
    FACES.forEach((f,id)=>pocketFace(m,f,h,h-r,pocketRings(id,p)));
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
  function boardMesh(cols,rows,p) {
    const s=p.pitch, m=new G.Mesh(), pn=pen(m,flat,false);
    const steps=range(ARC+1).map(i=>{const t=Math.PI/2*i/ARC; return [p.rail*Math.sin(t),p.rail*Math.cos(t)];});
    steps[ARC][1]=0;
    const square=w=>G.rectangle(w,w), nub=nubRings(p);
    for (let row=0;row<rows;row++) for (let x=0;x<cols;x++) {
      const c=[(x+.5-cols/2)*s,(rows/2-row-.5)*s], at=l=>l.map(([u,v])=>[u+c[0],v+c[1]]);
      // Rails: nested squares going down from the border line to the floor.
      for (let i=0;i<ARC;i++) pn.wall(at(square(s-2*steps[i][0])),steps[i][1],at(square(s-2*steps[i+1][0])),steps[i+1][1]);
      pn.fill(at(square(s-2*p.rail)),[at(nub[0][0])],0);
      pn.stack(nub.map(([l,z])=>[at(l),z]));
      pn.fill(at(nub.at(-1)[0]),[],p.nub);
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
    pn.fill(ring(levels.at(-1)[0]),[],-p.base,true);
    return m;
  }

  // ---- posts: a traffic cone on a square foot that fills the cell.
  function postMesh(p) {
    const m=new G.Mesh(), pn=pen(m,flat,false), N=64, half=p.pitch/2-p.rail-.45, H=p.post, foot=4;
    const disc=r=>G.circle(r,N);
    const pad=(w,r)=>range(N).map(i=>{ // rounded square, one point per ray
      const t=G.tau*i/N, c=Math.cos(t), s=Math.sin(t), q=w-r;
      let d=w/Math.max(Math.abs(c),Math.abs(s));
      if (Math.abs(c*d)>q && Math.abs(s*d)>q) {
        const b=Math.abs(c)*q+Math.abs(s)*q; d=b+Math.sqrt(b*b-2*q*q+r*r);
      }
      return [c*d,s*d];
    });
    const cone=range(9).map(i=>{const z=i/8; return [8.6*p.k*(1-.42*z),foot+1.2+(H-foot-1.2-4*p.k)*z];});
    const top=cone.at(-1), cap=range(5).map(i=>{const t=Math.PI/2*(i+1)/6; return [top[0]*Math.cos(t),top[1]+4*p.k*Math.sin(t)];});
    const rings=[[pad(half-.4,5),0],[pad(half,5),.4],[pad(half,5),foot-1.2],[pad(half-.35,5),foot-.35],[pad(half-1.2,5),foot],
      [disc(cone[0][0]+1.2),foot],[disc(cone[0][0]+.35),foot+.35],...cone.map(([r,z])=>[disc(r),z]),...cap.map(([r,z])=>[disc(r),z])];
    const hole=recessRings(p);
    pn.fill(rings[0][0],[hole[0][0]],0,true);
    pen(m,flat,true).stack(hole);
    pn.fill(hole[2][0],[],hole[2][1],true);
    pn.stack(rings);
    pn.fill(rings.at(-1)[0],[],rings.at(-1)[1]);
    return m;
  }

  // ---- kit and poses
  const I=[[1,0,0],[0,1,0],[0,0,1]];
  const mul=(A,B)=>A.map(r=>range(3).map(j=>r[0]*B[0][j]+r[1]*B[1][j]+r[2]*B[2][j]));
  const act=(R,v)=>R.map(r=>G.dot(r,v));
  const spin=(axis,deg)=>{
    const t=deg*Math.PI/180, c=Math.round(Math.cos(t)*1e15)/1e15, s=Math.round(Math.sin(t)*1e15)/1e15, i=(axis+1)%3, j=(axis+2)%3;
    const R=I.map(r=>r.slice()); R[i][i]=c; R[j][j]=c; R[i][j]=-s; R[j][i]=s; return R;
  };
  // Turn that carries "down" to the reference side of each shape id.
  const SIDE=[I,spin(0,180),spin(0,90),spin(0,-90),spin(1,-90),spin(1,90)];
  const WAY={down:[0,0,-1],up:[0,0,1],north:[0,1,0],south:[0,-1,0],east:[1,0,0],west:[-1,0,0]};
  // Parts keep their bounding box centre and size. v turns about that centre.
  const shelf=new WeakMap(); // posed vertex list -> the vertices as printed
  function pose(part,R,center) {
    const v0=shelf.get(part.v)||part.v, h=part.size.map(x=>x/2);
    const v=R===I?v0:v0.map(q=>act(R,G.sub(q,h)).map((x,i)=>x+h[i]));
    if (v!==v0) shelf.set(v,v0);
    return {...part,v,center,rotate:0,invert:false};
  }
  const cell=(p,side,x,y)=>[(x+.5-side/2)*p,(y+.5-side/2)*p];
  const spots=({side,cells},ch)=>[...cells].flatMap((c,i)=>c===ch?[[i%side,side-1-Math.floor(i/side)]]:[]);

  const store=new Map(); // solids by size, because only positions change with the seed
  function solids(p,side) {
    const key=JSON.stringify([p,side]);
    if (!store.has(key)) {
      if (store.size>=8) store.delete(store.keys().next().value);
      const made={board:boardMesh(side,side,p),cube:cubeMesh(p),pegs:range(6).map(id=>pegMesh(id,p)),post:postMesh(p)};
      [made.board,made.cube,...made.pegs,made.post].forEach(G.check);
      store.set(key,made);
    }
    return store.get(key);
  }
  function kit(layout,params={}) {
    const p=measure(params), {side,cells}=layout;
    if (![4,5].includes(side) || cells.length!==side*side) throw Error("A board has 4 x 4 or 5 x 5 cells.");
    const width=side*p.pitch+2*(p.rail+p.rim);
    if (width>p.bed) throw Error("This board is wider than the print bed. Choose a smaller cell width.");
    const s=solids(p,side), f=p.base, name=names();
    const parts=[G.part("Board",s.board,COLORS.board,[0,0,(p.base+p.rail)/2])];
    const star=spots(layout,"0")[0]; if (!star) throw Error("The board needs a star peg.");
    parts.push(G.part("Cube",s.cube,COLORS.cube,[...cell(p.pitch,side,...star),f+p.pitch/2]));
    s.pegs.forEach((mesh,id)=>{
      const at=spots(layout,String(id))[0]; if (!at) throw Error("The board needs each of the six pegs once.");
      parts.push(G.part(name[id][0].toUpperCase()+name[id].slice(1)+" peg",mesh,COLORS.pegs[id],[...cell(p.pitch,side,...at),f+p.peg/2+(id?0:p.seat)]));
    });
    const tall=G.bounds(s.post.v).size[2];
    const stand=spots(layout,"#"), spare=range(Math.max(0,(params.posts??0)-stand.length));
    stand.forEach((at,i)=>parts.push(G.part("Post "+(i+1),s.post,COLORS.post,[...cell(p.pitch,side,...at),f+tall/2])));
    // Posts this board does not use wait beside it, on the table.
    spare.forEach(i=>parts.push(G.part("Post "+(stand.length+i+1),s.post,COLORS.post,
      [width/2+.6*p.pitch,(i-(spare.length-1)/2)*p.pitch,tall/2])));
    return parts;
  }
  const frame=parts=>{
    const cube=parts.find(q=>q.name==="Cube"), board=parts.find(q=>q.name==="Board"), posts=parts.filter(q=>/^Post/.test(q.name));
    const pegs=parts.filter(q=>/ peg$/.test(q.name));
    if (!cube || !board || pegs.length!==6) throw Error("These are not the parts of a Pockets kit.");
    const pitch=cube.size[0], p=measure({pitch});
    return {cube,board,posts,pegs,pitch,p};
  };
  function place(parts,layout,state) {
    const {cube,pegs,pitch,p}=frame(parts), {side}=layout, faces=state.faces||PocketsGame.faces(state);
    const where={}; for (const [way,{shape}] of Object.entries(faces)) where[shape]=way;
    // Columns: where the reference east, north and up sides point now.
    const cols=[4,2,1].map(id=>WAY[where[id]]), R=I.map((_,i)=>cols.map(c=>c[i]));
    const c=[...cell(pitch,side,state.x,state.y),p.base+pitch/2];
    return parts.map(q=>{
      if (q===cube) return pose(q,R,c);
      const id=pegs.indexOf(q);
      if (id<0) return q;
      if (!faces[where[id]].filled) return pose(q,I,[...cell(pitch,side,...spots(layout,String(id))[0]),p.base+p.peg/2]);
      const T=mul(R,SIDE[id]), reach=act(T,[0,0,p.seat+p.peg/2-pitch/2]);
      return pose(q,T,c.map((x,i)=>x+reach[i]));
    });
  }
  const STEP={E:[1,0],W:[-1,0],N:[0,1],S:[0,-1]};
  function tip(parts,before,dir,t) {
    const {cube,pegs,pitch,p}=frame(parts), [dx,dy]=STEP[dir];
    const a=90*t, R=dx?spin(1,dx*a):spin(0,-dy*a);
    const hinge=[cube.center[0]+dx*pitch/2,cube.center[1]+dy*pitch/2,p.base];
    const inside=q=>q.center.every((x,i)=>Math.abs(x-cube.center[i])<pitch/2);
    return parts.map(q=>{
      if (q!==cube && !(pegs.includes(q) && inside(q))) return q;
      const h=q.size.map(x=>x/2), v=q.v.map(x=>act(R,G.sub(x,h)).map((y,i)=>y+h[i]));
      shelf.set(v,shelf.get(q.v)||q.v);
      return {...q,v,center:act(R,G.sub(q.center,hinge)).map((x,i)=>x+hinge[i])};
    });
  }

  // ---- test plate: two board cells, two pegs and a slab with a pocket for
  // each, one facing up and one facing the bed, as four of the cube's will.
  function slabMesh(up,down,p) {
    const m=new G.Mesh(), h=p.pitch/2, r=p.rail+p.slack, H=2*p.depth+2.4, half=h-r;
    pocketFace(m,(u,v,w)=>[u,v,w],0,half,pocketRings(down,p));
    pocketFace(m,(u,v,w)=>[u,-v,H-w],0,half,pocketRings(up,p));
    // Rim: the cube's coves at the floor and at the top, then plain sides.
    const a=range(ARC+1).map(i=>{const t=Math.PI/2*i/ARC; return [h-r*Math.cos(t),r*Math.sin(t)];});
    const rings=[...a,...a.slice().reverse().map(([x,z])=>[x,H-z])], pn=pen(m,flat,false);
    pn.stack(rings.map(([x,z])=>[G.rectangle(2*x,2*x),z]));
    return m;
  }
  function coupon(params={}) {
    const p=measure(params), [up,down]=params.shapes||[2,0], s=p.pitch, name=names(), word=id=>name[id][0].toUpperCase()+name[id].slice(1)+" peg";
    const parts=[G.part("Two cells",boardMesh(2,1,p),COLORS.board,[0,0,(p.base+p.rail)/2]),
      G.part("Pocket slab",slabMesh(up,down,p),COLORS.cube,[0,-1.3*s,(2*p.depth+2.4)/2]),
      G.part(word(up),pegMesh(up,p),COLORS.pegs[up],[-s/2,0,p.base+p.peg/2]),
      G.part(word(down),pegMesh(down,p),COLORS.pegs[down],[s/2,0,p.base+p.peg/2])];
    parts.forEach(G.check);
    return parts;
  }
  const outlines=(pitch=S.NOMINAL)=>range(6).map(id=>S.outline(id,{pitch}).map(([x,y])=>[x/pitch,-y/pitch]));

  globalThis.PocketsMesh={kit,place,tip,coupon,outlines,measure,COLORS,pegMesh,pegLevels,cubeMesh,boardMesh,postMesh,pocketRings,nubRings,recessRings,region};
})();
