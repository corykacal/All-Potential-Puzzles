// Shape Snake hardware. 36 cubes threaded on 2.5 to 3 mm round elastic, plus
// a shallow tray whose outline is the goal. All dimensions in mm.
//
// Three cube types, each built in the pose it prints in, centred on [0,0,0]:
//   Straight  round bore along Z. The bore prints vertically.
//   Corner    quarter-circle bore lying flat, from the +X face to the +Y face.
//             It turns about the shared edge, the widest bend that fits.
//             Its roof is pointed at 45 degrees with a 1 mm flat at the crown.
//   End       same roofed bore from the +X face into a knot pocket open at +Z.
//             The end cube spins freely on the cord, so the open side can
//             always be turned to face a neighbouring cube.
//
// Why cord and not printed snap swivels: some turns need two cubes pulled a
// whole cube apart, and a pin inside an 18 mm corner cube can slide about 5.
// A 6 mm pin printed upright also sees about 42 MPa when 5 N pushes sideways
// ten cubes away, more than PLA layers usually hold. Cord opens and returns.
(() => {
  "use strict";
  const G=PuzzleGeometry, {range,tau}=G;
  const lead=.8, drop=4.5, cut=2, lip=.6;
  const tray={floor:1.6,rim:6,wall:2.4,clear:.3,bevel:.5};
  const stretch=1.25;
  const color="#eeaa3d";

  // Cube side is 0.2 mm under the grid pitch. 15.8, 17.8 and 19.8 are whole
  // numbers of 0.2 mm layers, so height matches width however a cube is turned.
  const defaults=size=>({cube:[16,18,20][size],gap:.2,cord:3,tray:1});
  const fields=[["cube","Cube spacing",16,20,2],["cord","Cord diameter",2.5,3,.5],
    ["tray","Goal tray",[0,1]]];
  const printFields=[["gap","Gap between cubes",0,.4,.2]];
  function measure(params={}) {
    const {cube,gap,cord,tray:dish}={...defaults(1),...params};
    const side=Math.round((cube-gap)*1e6)/1e6, half=side/2, r=(cord+1.2)/2;
    if (!(cube>=16 && cube<=20 && gap>=0 && gap<=.6 && cord>=2 && cord<=3))
      throw Error("Use a 16-20 mm cube and 2-3 mm cord.");
    return {pitch:cube,gap,cord,side,half,chamfer:cube/15,r,knot:(cord+.8)/2,
      pocket:Math.min(5,half-3.3),tray:!!dish};
  }

  // Join two loops around a shared centre, merging their vertices by angle.
  // (u,v) is a right-handed plane basis seen from outside the material.
  function annulus(m,outer,inner,at,u,v) {
    const sorted=loop=>{
      const a=loop.map(p=>{
        const d=G.sub(p,at);
        return {p,a:Math.atan2(G.dot(d,v),G.dot(d,u))};
      }).sort((x,y)=>x.a-y.a);
      return a.concat(a.map(x=>({p:x.p,a:x.a+tau})));
    };
    const O=sorted(outer), I=sorted(inner), n=outer.length, k=inner.length;
    let i=0;
    // Start on the inner vertex nearest in angle to the first outer one.
    let j=range(k).reduce((b,q)=>Math.abs(I[q].a-O[0].a)<Math.abs(I[b].a-O[0].a)?q:b,0);
    const i1=n,j1=j+k;
    while (i<i1 || j<j1) {
      // Each outer corner takes the inner vertices on its own half of the
      // gap. Reaching further would fold a triangle across the hole.
      if (j===j1 || i<i1 && O[i].a+O[i+1].a<=I[j].a+I[j+1].a) { m.tri(O[i].p,O[i+1].p,I[j].p); i++; }
      else { m.tri(O[i].p,I[j+1].p,I[j].p); j++; }
    }
  }
  // Skin between two matching loops, counterclockwise seen from the outside.
  function skin(m,a,b) {
    a.forEach((p,i)=>{
      const j=(i+1)%a.length;
      m.quad(p,a[j],b[j],b[i]);
    });
  }
  const axis=(d,s)=>range(3).map(i=>i===d?s:0);

  // Chamfered cube. mouths maps a face such as "0+" to its hole loop.
  function shell(h,c,mouths) {
    const m=new G.Mesh(), k=h-c;
    const at=(d,s,a,b)=>{const p=[0,0,0]; p[d]=s*h; p[(d+1)%3]=a*k; p[(d+2)%3]=b*k; return p;};
    for (const d of [0,1,2]) for (const s of [-1,1]) {
      const loop=[[-1,-1],[1,-1],[1,1],[-1,1]].map(([a,b])=>at(d,s,a,b));
      const hole=mouths[d+(s>0?"+":"-")];
      const u=axis((d+1)%3,1), v=axis((d+2)%3,1);
      if (hole) annulus(m,loop,hole,axis(d,s*h),s>0?u:v,s>0?v:u);
      else m.quad(...(s>0?loop:loop.reverse()));
      // The edge shared with the next axis, once for each of its signs.
      const e=(d+1)%3;
      for (const t of [-1,1]) {
        const q=[at(d,s,t,-1),at(d,s,t,1),at(e,t,1,s),at(e,t,-1,s)];
        m.quad(...(s*t<0?q:q.reverse()));
      }
    }
    for (const x of [-1,1]) for (const y of [-1,1]) for (const z of [-1,1]) {
      const t=[at(0,x,y,z),at(1,y,z,x),at(2,z,x,y)];
      m.tri(...(x*y*z>0?t:t.reverse()));
    }
    return m;
  }

  // Bore section, counterclockwise in (across,up). Tangent 45 degree roof.
  function roofed(r,n=20) {
    const arc=range(n+1).map(i=>{
      const a=tau*(3/8+i/n*.75);
      return [r*Math.cos(a),r*Math.sin(a)];
    });
    const top=1.15*r, x=Math.SQRT2*r-top;
    return [...arc,[x,top],[-x,top]];
  }

  function straight({half:h,chamfer:c,r}) {
    const ring=(R,z)=>G.circle(R,32).map(p=>[...p,z]);
    const loops=[ring(r+lead,-h),ring(r,lead-h),ring(r,h-lead),ring(r+lead,h)];
    const m=shell(h,c,{"2-":loops[0],"2+":loops[3]});
    loops.slice(1).forEach((loop,i)=>skin(m,loop,loops[i]));
    return m;
  }

  function corner({half:h,chamfer:c,r}) {
    const a=lead/h, turns=[0,a,...range(11).map(i=>a+(Math.PI/2-2*a)*(i+1)/12),Math.PI/2-a,Math.PI/2];
    const loops=turns.map((t,i)=>{
      // t=0 lies in the +X face, t=90 degrees in the +Y face.
      const R=i===0 || i===turns.length-1?r+lead:r;
      return roofed(R).map(([x,z])=>{
        const q=h-x;
        return [h-q*Math.sin(t),h-q*Math.cos(t),z];
      });
    });
    const m=shell(h,c,{"0+":loops[0],"1+":loops.at(-1)});
    loops.slice(1).forEach((loop,i)=>skin(m,loops[i],loop));
    return m;
  }

  function end({half:h,chamfer:c,knot,r,pocket}) {
    const section=(R,x)=>roofed(R).map(([y,z])=>[x,y,z]);
    const loops=[section(r+lead,h),section(knot,h-(r+lead-knot)),section(knot,pocket)];
    const octagon=(w,z)=>{
      const k=w-cut;
      return [[w,-k],[w,k],[k,w],[-k,w],[-w,k],[-w,-k],[-k,-w],[k,-w]].map(p=>[...p,z]);
    };
    const mouth=octagon(pocket+lip,h), rim=octagon(pocket,h-lip), base=octagon(pocket,-drop);
    const m=shell(h,c,{"0+":loops[0],"2+":mouth});
    loops.slice(1).forEach((loop,i)=>skin(m,loops[i],loop));
    skin(m,mouth,rim);
    // Pocket walls face inward. The +X wall is the knot's seat.
    const wall=(i,hole)=>{
      const j=(i+1)%8, q=[base[j],base[i],rim[i],rim[j]];
      if (hole) annulus(m,q,hole,[pocket,0,0],[0,0,1],[0,1,0]); else m.quad(...q);
    };
    range(8).forEach(i=>wall(i,i===0 && loops.at(-1)));
    m.quad(base[0],base[1],base[2],base[3]);
    m.quad(base[0],base[3],base[4],base[7]);
    m.quad(base[7],base[4],base[5],base[6]);
    return m;
  }

  // One closed outline around the goal's cells, counterclockwise. A goal with
  // a hole or cells that only touch at a corner has no such outline.
  function outline(target) {
    const cells=new Set(target.map(([x,,z])=>x+","+z)), next=new Map();
    for (const id of cells) {
      const [x,y]=id.split(",").map(Number);
      for (const [dx,dy,a,b] of [[0,-1,[x,y],[x+1,y]],[1,0,[x+1,y],[x+1,y+1]],
        [0,1,[x+1,y+1],[x,y+1]],[-1,0,[x,y+1],[x,y]]]) {
        if (cells.has((x+dx)+","+(y+dy))) continue;
        if (next.has(a.join())) return null;
        next.set(a.join(),b);
      }
    }
    const start=[...next.keys()].sort()[0].split(",").map(Number), loop=[];
    let p=start;
    do { loop.push(p); p=next.get(p.join()); } while (p.join()!==start.join());
    if (loop.length!==next.size) return null;
    return loop.filter((q,i)=>{
      const a=loop[(i+loop.length-1)%loop.length], b=loop[(i+1)%loop.length];
      return (q[0]-a[0])*(b[1]-q[1])!==(q[1]-a[1])*(b[0]-q[0]);
    });
  }
  function clip(m,loop,up) {
    const turn=([x,y],[a,b],[c,d])=>(a-x)*(d-y)-(b-y)*(c-x), P=loop.slice();
    while (P.length>=3) {
      const i=P.findIndex((b,i)=>{
        const a=P[(i+P.length-1)%P.length], c=P[(i+1)%P.length];
        // A seam visits its two ends twice, so compare places and not points.
        const own=p=>[a,b,c].some(q=>q[0]===p[0] && q[1]===p[1]);
        return turn(a,b,c)>1e-7 && !P.some(p=>!own(p) &&
          turn(a,b,p)>=-1e-9 && turn(b,c,p)>=-1e-9 && turn(c,a,p)>=-1e-9);
      });
      if (i<0) throw Error("The goal tray could not be triangulated.");
      const t=[P[(i+P.length-1)%P.length],P[i],P[(i+1)%P.length]];
      m.tri(...(up?t:t.reverse()));
      P.splice(i,1);
    }
  }
  // The heart gets a tray with a smooth outline: two round lobes, 45 degree
  // sides and a round tip, all in cells from the bottom of the middle column.
  // It clears every corner of the stepped hollow by at least .14 cells.
  const HEART="XX.XX/XXXXX/XXXXX/.XXX./..X..";
  const curve={lobe:[1.35,3.5],r:2.03,tip:.75};
  function heart(pitch,inset) {
    const {lobe:[a,b],r,tip}=curve, drop=(r*Math.SQRT2-(b-a)), low=tip*Math.SQRT2-drop, top=Math.acos(a/r), d=inset/pitch;
    const arc=(x,y,q,from,to,n)=>range(n+1).map(i=>{const t=from+(to-from)*i/n; return [(x+q*Math.cos(t))*pitch,(y+q*Math.sin(t))*pitch];});
    const crest=Math.PI-Math.acos(a/(r-d));
    return [...arc(0,low,tip-d,-3*Math.PI/4,-Math.PI/4,12),...arc(a,b,r-d,-Math.PI/4,crest,40),
      ...arc(-a,b,r-d,Math.PI-crest,5*Math.PI/4,40).slice(1)];
  }
  const picture=target=>{
    const b=G.bounds(target), set=new Set(target.map(([x,,z])=>x+","+z));
    return range(b.size[2]+1).map(r=>range(b.size[0]+1).map(c=>set.has((b.lo[0]+c)+","+(b.lo[2]+b.size[2]-r))?"X":".").join("")).join("/");
  };
  // Flat face between two loops, joined by their shortest seam.
  function ring(m,outer,inner) {
    let best=[Infinity];
    outer.forEach((p,i)=>inner.forEach((q,j)=>{const d=Math.hypot(p[0]-q[0],p[1]-q[1]); if (d<best[0]) best=[d,i,j];}));
    const [,i,j]=best, back=inner.slice().reverse(), k=inner.length-1-j;
    clip(m,[...outer.slice(i),...outer.slice(0,i+1),...back.slice(k),...back.slice(0,k+1)],true);
  }
  function goalTray(target,{pitch}) {
    const loop=outline(target);
    if (!loop) return null;
    const {floor,rim,wall,clear,bevel:b}=tray;
    const line=(d,z)=>loop.flatMap((V,i)=>{
      const A=loop[(i+loop.length-1)%loop.length], B=loop[(i+1)%loop.length];
      const unit=(p,q)=>{const l=Math.hypot(q[0]-p[0],q[1]-p[1]); return [(q[0]-p[0])/l,(q[1]-p[1])/l];};
      const u=unit(A,V), w=unit(V,B), left=u[0]*w[1]-u[1]*w[0]>0;
      const rho=left?1+d-clear:1+clear+wall-d;
      const P=[V[0]*pitch+d*(u[1]+w[1]),V[1]*pitch-d*(u[0]+w[0])];
      return range(6).map(k=>{
        const a=k*Math.PI/10, s=Math.sin(a), q=Math.cos(a);
        return [0,1].map(j=>P[j]+rho*(w[j]-u[j]-w[j]*q+u[j]*s)).concat(z);
      });
    });
    const out=clear+wall, m=new G.Mesh();
    const loops=[line(out-b,0),line(out,b),line(out,rim-b),line(out-b,rim),
      line(clear+.8,rim),line(clear,rim-.8),line(clear,floor)];
    if (picture(target)===HEART) {
      const lo=G.bounds(target).lo, at=(d,z)=>heart(pitch,d).map(([x,y])=>[x+(lo[0]+2.5)*pitch,y+lo[2]*pitch,z]);
      loops.splice(0,4,at(b,0),at(0,b+.05),at(0,rim-b),at(b,rim));
      clip(m,loops[0],false);
      [1,2,3].forEach(i=>skin(m,loops[i-1],loops[i]));
      ring(m,loops[3],loops[4]);
      [5,6].forEach(i=>skin(m,loops[i-1],loops[i]));
    } else {
      clip(m,loops[0],false);
      loops.slice(1).forEach((next,i)=>skin(m,loops[i],next));
    }
    clip(m,loops.at(-1),true);
    // Where the corner of the cells lies, measured from the corner of the tray.
    const box=G.bounds(m.v).lo, cells=G.bounds(target).lo;
    m.inset=[cells[0]*pitch-box[0],cells[2]*pitch-box[1]];
    return m;
  }

  function readTurns({turns,brick,target}) {
    if (!/^E[SC]+E$/.test(turns) || brick?.length!==turns.length || target?.length!==turns.length)
      throw Error("Check the snake's turns and its two folds.");
    return [...turns].map(t=>({S:"Straight",C:"Corner",E:"End"})[t]);
  }
  const centre=cells=>{
    const b=G.bounds(cells);
    return b.lo.map((x,i)=>(x+b.hi[i])/2);
  };
  // Parts 0..35 are the cubes in chain order, in print orientation, centred
  // where they sit in the brick. Use pose() for turned cubes.
  function kit(entry,params) {
    const M=measure(params), types=readTurns(entry);
    const mesh={Straight:straight(M),Corner:corner(M),End:end(M)};
    const mid=centre(entry.brick), low=Math.min(...entry.brick.map(p=>p[2]));
    const paint=params?.color||color;
    const parts=types.map((type,i)=>{
      const p=entry.brick[i];
      // The number is the place on the cord.
      return {...G.part(type+" "+String(i+1).padStart(2,"0"),mesh[type],paint,
        [(p[0]-mid[0])*M.pitch,(p[1]-mid[1])*M.pitch,(p[2]-low)*M.pitch+M.half]),shape:type};
    });
    const dish=M.tray && goalTray(entry.target,M);
    if (dish) {
      const depth=G.bounds(entry.brick).size[1]+1, size=G.bounds(dish.v).size;
      parts.push({...G.part("Goal tray",dish,paint,[0,(depth*M.pitch+size[1])/2+12,tray.rim/2]),inset:dish.inset});
    }
    return parts;
  }

  // Rows of a rotation taking the print pose to the given cord directions.
  // prev and next point from the cube to its neighbours along the chain.
  function orient(type,prev,next,open) {
    let X,Y,Z;
    if (type==="Corner") { X=prev; Y=next; Z=G.cross(X,Y); }
    else if (type==="Straight") {
      Z=next; X=Z[0]?[0,1,0]:[1,0,0]; Y=G.cross(Z,X);
    } else {
      X=prev||next; Z=open||(X[2]?[0,1,0]:[0,0,1]); Y=G.cross(Z,X);
    }
    return range(3).map(i=>[X[i],Y[i],Z[i]]);
  }
  const turn=(R,p)=>R.map(row=>G.dot(row,p));

  // which: "brick", "target" (standing, seen from -Y) or "tray" (the target
  // laid on its back in the tray). Each part keeps v inside its own box, so
  // PuzzleGeometry.assemble works unchanged. Each cube also carries its turn.
  function pose(parts,entry,params,which="brick") {
    const M=measure(params), types=readTurns(entry), lay=which==="tray";
    const cells=(which==="brick"?entry.brick:entry.target).map(([x,y,z])=>lay?[x,z,-y]:[x,y,z]);
    const full=new Set(cells.map(p=>p.join())), mid=centre(cells), low=Math.min(...cells.map(p=>p[2]));
    const base=lay && parts[36]?tray.floor:0;
    return parts.map((part,i)=>{
      if (i===cells.length) return lay?{...part,center:[0,1].map(k=>part.size[k]/2-part.inset[k]-(G.bounds(entry.target).size[2*k]+1)*M.pitch/2).concat(tray.rim/2)}:part;
      const p=cells[i], prev=i&&G.sub(cells[i-1],p), next=i<35&&G.sub(cells[i+1],p);
      let open;
      if (types[i]==="End") {
        const along=prev||next, sides=[[0,0,-1],[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1]].filter(d=>!G.dot(d,along));
        open=sides.find(d=>full.has(p.map((x,k)=>x+d[k]).join()))||sides[0];
      }
      const R=orient(types[i],prev,next,open), h=M.half;
      return {...part,turn:R,v:part.v.map(q=>turn(R,q.map(x=>x-h)).map(x=>x+h)),
        center:[(p[0]-mid[0])*M.pitch,(p[1]-mid[1])*M.pitch,(p[2]-low)*M.pitch+h+base]};
    });
  }

  // Lengths along the middle of the bore, with the cubes drawn together.
  function cord(entry,params) {
    const M=measure(params), step=[...entry.turns].map(t=>t==="S"?M.side:t==="C"?Math.PI*M.half/2:M.half-M.pocket);
    const path=step.reduce((a,b)=>a+b,0), relaxed=path/stretch;
    let run=0;
    // Ink marks on the slack cord, from the first knot, for every sixth cube.
    const marks=step.flatMap((d,i)=>{run+=d; return i%6===5 && i<35?[{after:i+1,at:Math.round(run/stretch)}]:[];});
    const steps=[
      "Ink the slack cord at the marks, measured from a tight double overhand knot. Tape or melt the tip to a point.",
      "Feed the tip into the open pocket of one end cube and out of its side hole. Pull the knot home.",
      "Add the cubes in chain order. Any way round works, since every joint turns.",
      "At each mark, pull until the ink reaches the last hole and clip a clothes peg on the cord there. It holds the pull while you add the next six. Each bend grips the cord, so tension cannot be added all at once at the end.",
      "Feed the last end cube, pull the cord out of its pocket, clip the peg on it, tie a double overhand knot at the final length, trim and let it snap in.",
      "Turn both open pockets toward a neighbouring cube.",
      "Check the pull. Every joint should close by itself with no gap, and open by one whole cube when you pull it. If gaps stay, shorten the cord by 10 mm. If a joint will not open that far, lengthen it by 10 mm."];
    return {path,relaxed,stretch,cut:Math.ceil((relaxed+250)/50)*50,marks,steps};
  }
  globalThis.SnakeMesh={kit,pose,orient,cord,measure,defaults,fields,printFields,outline};
})();
