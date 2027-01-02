// Millimetres. CCW seen from outside. No booleans or overlapping shells.
(() => {
  "use strict";
  const tau = 2 * Math.PI;
  const range = n => Array.from({length:n}, (_,i) => i);
  const sub = (a,b) => a.map((v,i) => v-b[i]);
  const dot = (a,b) => a.reduce((s,v,i) => s+v*b[i],0);
  const cross = ([a,b,c],[d,e,f]) => [b*f-c*e,c*d-a*f,a*e-b*d];
  function normal(a,b,c) {
    const v = cross(sub(b,a),sub(c,a)), d = Math.hypot(...v);
    if (!(d > 1e-9)) throw Error("Collapsed triangle");
    return v.map(x=>x/d);
  }
  function bounds(points) {
    const lo = [Infinity,Infinity,Infinity], hi = lo.map(x=>-x);
    for (const p of points) for (let i=0;i<3;i++) {
      lo[i]=Math.min(lo[i],p[i]);
      hi[i]=Math.max(hi[i],p[i]);
    }
    return {lo,hi,size:sub(hi,lo)};
  }
  class Mesh {
    constructor() { this.v=[]; this.f=[]; this.ids=new Map(); }
    index(p) {
      const key = p.map(x=>Math.round(x*1e6)).join();
      if (!this.ids.has(key)) {
        this.ids.set(key,this.v.length);
        this.v.push(p.map(x=>Math.round(x*1e6)/1e6));
      }
      return this.ids.get(key);
    }
    tri(a,b,c) { this.f.push([this.index(a),this.index(b),this.index(c)]); }
    quad(a,b,c,d) { this.tri(a,b,c); this.tri(a,c,d); }
  }

  // Validate again after conversion to the actual, translated STL coordinates.
  function check({v,f}) {
    const links = v.map(()=>new Map());
    let volume=0;
    if (!f.length || v.some(p=>!p.every(Number.isFinite)) ||
        new Set(v.map(p=>p.join())).size!==v.length) throw Error("Invalid vertices");
    for (const [i,j,k] of f) {
      const a=v[i],b=v[j],c=v[k];
      normal(a,b,c);
      volume+=dot(a,cross(b,c))/6;
      for (const [u,w,t] of [[i,j,k],[j,k,i],[k,i,j]]) {
        if (links[u].has(w)) throw Error("Repeated directed edge");
        links[u].set(w,t);
      }
    }
    if (!(volume>0)) throw Error("Inverted part");
    const seen=new Set([0]);
    for (const i of seen) {
      const link=links[i], first=link.keys().next().value;
      let j=first, count=0;
      do {
        seen.add(j);
        j=link.get(j);
        if (j===undefined || ++count>link.size) throw Error("Open surface");
      } while (j!==first);
      if (count!==link.size) throw Error("Pinched vertex");
    }
    if (seen.size!==v.length) throw Error("Disconnected part");
    return volume;
  }

  const circle=(r,n=72)=>range(n).map(i=>[r*Math.cos(tau*i/n),r*Math.sin(tau*i/n)]);
  function rectangle(w,h,r=0) {
    const corners=[[w/2,h/2],[-w/2,h/2],[-w/2,-h/2],[w/2,-h/2]];
    if (!r) return corners;
    return corners.flatMap(([x,y],i)=> range(7).map(j=>{
      const a=tau*(i+j/6)/4;
      return [x-Math.sign(x)*r+r*Math.cos(a),y-Math.sign(y)*r+r*Math.sin(a)];
    }));
  }
  // Radial profile. Corresponding points on successive rings are joined.
  function loft(...sections) {
    const m = new Mesh();
    let last;
    for (const [ring,z] of sections) {
      const next=ring.map(p=>[...p,z]);
      next.forEach((p,i)=>{
        const j=(i+1)%next.length;
        if (!last) m.tri([0,0,z],next[j],p);
        else m.quad(last[i],last[j],next[j],p);
      });
      last=next;
    }
    last.forEach((p,i)=>m.tri([0,0,p[2]],p,last[(i+1)%last.length]));
    return m;
  }
  function peg(foot,stem,base,height) {
    return loft([circle(foot),0],[circle(foot),base],[circle(stem),base],[circle(stem),height]);
  }
  function tray(width,depth,floor,rim,wall) {
    // A square inset 0.1 mm at either wall clears a 0.25 mm inside radius.
    const outer=rectangle(width+2*wall,depth+2*wall,wall+0.25);
    const inner=rectangle(width,depth,0.25);
    return loft([outer,0],[outer,floor+rim],[inner,floor+rim],[inner,floor]);
  }
  function domino(pitch,gap,base,post,rise) {
    const w=pitch-gap/2, h=(pitch-gap)/2;
    // Project the angular samples onto a rectangle, including its four corners.
    const t=Math.atan2(h,w);
    const angles=[t,Math.PI/2,Math.PI-t,Math.PI,Math.PI+t,3*Math.PI/2,tau-t,tau,tau+t];
    const ring=angles.slice(0,8).flatMap((a,i)=>range(12).map(j=>a+(angles[i+1]-a)*j/12));
    const edge=ring.map(a=> {
      const x=Math.cos(a),y=Math.sin(a),s=Math.min(w/Math.abs(x),h/Math.abs(y));
      return [x*s,y*s];
    });
    const pin=ring.map(a=>[post*Math.cos(a),post*Math.sin(a)]);
    return loft([edge,0],[edge,base],[pin,base],[pin,base+rise]);
  }

  // Erode the outer surface of a voxel union. A seam belongs to the solid
  // only when ALL cells meeting there are present. Shared faces never export.
  function blocks(cells,pitch,gap,flatHeight) {
    const m=new Mesh(), mask=new Set(cells.map(c=>c.join()));
    const size=[0,1,2].map(i=>Math.max(...cells.map(c=>c[i]))+1);
    const axes=size.map(n=>range(2*n).map(i=>
      Math.ceil(i/2)*pitch + (i%2?-1:1)*gap/2));
    if (flatHeight) axes[2]=[0,flatHeight];
    const solid=new Set();
    const neighbors=i=>i%2?[(i-1)/2,(i+1)/2]:[i/2];
    for (let z=0;z<axes[2].length-1;z++)
      for (let y=0;y<axes[1].length-1;y++)
        for (let x=0;x<axes[0].length-1;x++)
          if (neighbors(x).every(i=>neighbors(y).every(j=>
              neighbors(z).every(k=>mask.has([i,j,k].join()))))) solid.add([x,y,z].join());
    for (const id of solid) {
      const p=id.split(",").map(Number);
      for (let d=0;d<3;d++) for (const side of [-1,1]) {
        const q=p.slice(); q[d]+=side;
        if (solid.has(q.join())) continue;
        function vertex(a,b) {
          const t=p.slice();
          if (side>0) t[d]++;
          t[(d+1)%3]+=a; t[(d+2)%3]+=b;
          return t.map((j,i)=>axes[i][j]);
        }
        const face=[vertex(0,0),vertex(1,0),vertex(1,1),vertex(0,1)];
        m.quad(...(side>0?face:face.reverse()));
      }
    }
    return m;
  }

  // Triangulate the cap of each simple sector, keeping shared seam edges.
  // Integer micrometre coordinates keep orientation tests exact at this scale.
  const orient=([x,y],[a,b],[c,d])=>(a-x)*(d-y)-(b-y)*(c-x);
  function ears(loop,emit) {
    loop=loop.slice();
    while (loop.length>=3) {
      const ear=least=>loop.findIndex((b,i)=>{
        const a=loop[(i+loop.length-1)%loop.length], c=loop[(i+1)%loop.length];
        if (orient(a,b,c)<=least) return false;
        // Most points lie outside the box of a small ear.
        const left=Math.min(a[0],b[0],c[0]), right=Math.max(a[0],b[0],c[0]);
        const low=Math.min(a[1],b[1],c[1]), high=Math.max(a[1],b[1],c[1]);
        for (const p of loop) if (p[0]>=left && p[0]<=right && p[1]>=low && p[1]<=high &&
          p!==a && p!==b && p!==c &&
          orient(a,b,p)>=0 && orient(b,c,p)>=0 && orient(c,a,p)>=0) return false;
        return true;
      });
      // A sliver could collapse in the exported file, so cut it only if forced.
      let i=ear(1e9);
      if (i<0) i=ear(0);
      if (i<0) throw Error("The slot could not be triangulated. Increase its spacing.");
      emit(loop[(i+loop.length-1)%loop.length],loop[i],loop[(i+1)%loop.length]);
      loop.splice(i,1);
    }
  }
  function extrude(sectors,h) {
    const m=new Mesh(), edges=new Map();
    for (const polygon of sectors) {
      const loop=polygon.map(p=>p.map(x=>Math.round(x*1e6)));
      const area=loop.reduce((s,p,i)=>s+orient([0,0],p,loop[(i+1)%loop.length]),0);
      if (area<0) loop.reverse();
      const bottom=p=>[p[0]/1e6,p[1]/1e6,0], top=p=>[p[0]/1e6,p[1]/1e6,h];
      loop.forEach((a,i)=>{
        const b=loop[(i+1)%loop.length];
        const u=m.index(bottom(a)), v=m.index(bottom(b));
        if (!edges.delete(v+"-"+u)) edges.set(u+"-"+v,[bottom(a),bottom(b),top(b),top(a)]);
      });
      ears(loop,(a,b,c)=>{ m.tri(top(a),top(b),top(c)); m.tri(bottom(c),bottom(b),bottom(a)); });
    }
    for (const edge of edges.values()) m.quad(...edge);
    return m;
  }
  // Bevel the edge that is printed against the bed. The first layer spreads
  // as it is squashed down, and a sliding piece would carry that lip into its
  // clearance. Each outline point moves inward at 45 degrees. `near` picks the
  // points to move, for a part where only some edges meet another part. Give
  // the `sectors` of an extruded part to triangulate its narrowed base afresh.
  function bevel(mesh,near=()=>true,sectors,d=.4) {
    const {v,f}=mesh, next=new Map(), last=new Map(), inset=new Map();
    const flat=face=>face.every(i=>v[i][2]===0);
    for (const face of f) if (flat(face)) face.forEach((a,k)=>{
      const b=face[(k+1)%3];
      if (last.get(a)?.delete(b)) return;
      if (!last.has(b)) last.set(b,new Set());
      last.get(b).add(a);
    });
    // What is left are the outline edges. Seen from above the solid is on the
    // right of each, because faces on the bed look down.
    for (const [b,from] of last) for (const a of from) next.set(a,b);
    const before=new Map([...next].map(([a,b])=>[b,a]));
    const unit=(a,b)=>{ const x=v[b][0]-v[a][0],y=v[b][1]-v[a][1],n=Math.hypot(x,y); return [x/n,y/n]; };
    for (const [i,j] of next) {
      if (!near(v[i])) continue;
      const [a,b]=unit(before.get(i),i), [c,e]=unit(i,j), k=d/(1+a*c+b*e);
      inset.set(i,[v[i][0]+k*(b+e),v[i][1]-k*(a+c),0]);
    }
    const base=sectors?.map(s=>s.map(([x,y])=>mesh.index([x,y,0])));
    const low=new Map([...inset].map(([i,p])=>[i,mesh.index(p)]));
    if (sectors) {
      mesh.f=f.filter(face=>!flat(face));
      for (const ids of base) {
        const loop=ids.map(i=>low.get(i)??i).map(i=>Object.assign(v[i].map(x=>Math.round(x*1e6)),{i}));
        if (loop.reduce((s,p,i)=>s+orient([0,0],p,loop[(i+1)%loop.length]),0)<0) loop.reverse();
        ears(loop,(a,b,c)=>mesh.f.push([c.i,b.i,a.i]));
      }
    } else for (const face of f) if (flat(face)) {
      face.forEach((i,k)=>{ face[k]=low.get(i)??i; });
      if (orient(...face.map(i=>v[i]))>-1e-9) throw Error("The bevel does not fit this outline.");
    }
    // The old outline rises to the top of the bevel and keeps the side walls.
    const join=[];
    for (const [i,j] of next) {
      if (low.has(i) && low.has(j)) join.push([low.get(j),low.get(i),i],[low.get(j),i,j]);
      else if (low.has(i)) join.push([j,low.get(i),i]);
      else if (low.has(j)) join.push([low.get(j),i,j]);
    }
    for (const i of inset.keys()) v[i]=[v[i][0],v[i][1],d];
    mesh.f.push(...join);
    mesh.ids=new Map(v.map((p,i)=>[p.map(x=>Math.round(x*1e6)).join(),i]));
    return mesh;
  }
  // Bevel both faces of a flat piece that can be turned over, so that its
  // mirror image is still the same solid.
  function bevelBoth(mesh,height,sectors) {
    const turn=m=>{
      m.v=m.v.map(([x,y,z])=>[x,y,Math.round((height-z)*1e6)/1e6]);
      for (const face of m.f) face.reverse();
      m.ids=new Map(m.v.map((p,i)=>[p.map(x=>Math.round(x*1e6)).join(),i]));
      return m;
    };
    return turn(bevel(turn(bevel(mesh,undefined,sectors)),undefined,sectors));
  }
  // Assembly positions refer to the centre of each part's bounding box.
  function part(name,mesh,color,center,rotate=0,invert=false) {
    const {lo,size}=bounds(mesh.v);
    const v=mesh.v.map(p=>sub(p,lo));
    return {name,v,f:mesh.f,size,color,center,rotate,invert};
  }
  function assemble(p,spread=0) {
    const c=Math.cos(p.rotate),s=Math.sin(p.rotate);
    return {...p,v:p.v.map(point=>{
      let [x,y,z]=point.map((a,i)=>a-p.size[i]/2);
      if (p.invert) { y=-y; z=-z; }
      return [x*c-y*s,x*s+y*c,z].map((a,i)=>a+p.center[i]*(1+spread));
    })};
  }
  // Try every useful row width. Preserve support orientation and stable IDs.
  function plate(parts,space=4) {
    const order=range(parts.length).sort((a,b)=>parts[b].size[1]-parts[a].size[1]);
    let best,score=Infinity;
    const min=Math.max(...parts.map(p=>p.size[0]));
    for (let width=min;width<=Math.max(2*min,score);width+=2) {
      const origins=[];
      let x=0,y=0,w=0,h=0;
      for (const i of order) {
        const [a,b]=parts[i].size;
        if (x && x+a>width) { x=0; y=h+space; }
        origins[i]=[x,y,0]; w=Math.max(w,x+a); h=Math.max(h,y+b); x+=a+space;
      }
      const cost=Math.max(w,h)+0.05*Math.min(w,h);
      if (cost<score) { best=origins; score=cost; }
    }
    return parts.map((p,i)=>{
      const origin=best[i], v=p.v.map(q=>q.map((x,j)=>Math.fround(x+origin[j])));
      const placed={...p,origin,v};
      placed.volume=check(placed);
      return placed;
    });
  }
  // Lay parts on as few square beds as a greedy search finds. Round parts nest
  // into the corners left by others. Compare convex outlines seen from above.
  function outline(points) {
    const p=[...new Map(points.map(([x,y])=>[x+","+y,[x,y]])).values()].sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
    const half=list=>{
      const out=[];
      for (const q of list) {
        while (out.length>1) {
          const [a,b]=out.slice(-2);
          if ((b[0]-a[0])*(q[1]-a[1])-(b[1]-a[1])*(q[0]-a[0])>1e-9) break;
          out.pop();
        }
        out.push(q);
      }
      return out.slice(0,-1);
    };
    return [...half(p),...half(p.reverse())];
  }
  function plates(parts,bed=220,space=4) {
    const shapes=parts.map(p=>{
      const points=outline(p.v);
      const sides=points.map(([x,y],i)=>{
        const [u,v]=points[(i+1)%points.length], d=Math.hypot(u-x,v-y);
        return [(v-y)/d,(x-u)/d];
      });
      return {points,sides,reach:sides.map(([a,b])=>Math.max(...points.map(([x,y])=>a*x+b*y)))};
    });
    // An edge of one outline must separate it from the other by the space.
    const split=(a,[ax,ay],b,[bx,by])=>a.sides.some(([u,v],i)=>
      Math.min(...b.points.map(([x,y])=>u*(x+bx-ax)+v*(y+by-ay)))-a.reach[i]>=space);
    const beds=[];
    for (const i of range(parts.length).sort((a,b)=>parts[b].size[1]-parts[a].size[1])) {
      const [w,h]=parts[i].size, right=bed-w, top=bed-h;
      if (right<0 || top<0) { beds.push([[i,[0,0,0]]]); continue; }
      const spots=[[0,0],[right,top],[right,0],[0,top]];
      for (let y=0;y<=top;y+=4) for (let x=0;x<=right;x+=4) spots.push([x,y]);
      const fits=(set,at)=>set.every(([j,o])=>split(shapes[i],at,shapes[j],o) || split(shapes[j],o,shapes[i],at));
      let spot;
      const set=beds.find(b=>spot=spots.find(at=>fits(b,at)));
      if (set) set.push([i,[...spot,0]]);
      else beds.push([[i,[0,0,0]]]);
    }
    return beds.map(set=>set.sort((a,b)=>a[0]-b[0]).map(([i,origin])=>{
      const placed={...parts[i],origin,v:parts[i].v.map(q=>q.map((x,j)=>Math.fround(x+origin[j])))};
      placed.volume=check(placed);
      return placed;
    }));
  }
  function stl(parts) {
    const count=parts.reduce((n,p)=>n+p.f.length,0);
    const buffer=new ArrayBuffer(84+50*count), view=new DataView(buffer);
    new Uint8Array(buffer).set(new TextEncoder().encode("All Potential Puzzles | millimetres"));
    view.setUint32(80,count,true);
    let offset=84;
    for (const p of parts) for (const face of p.f) {
      const pts=face.map(i=>p.v[i].map(Math.fround));
      for (const vec of [normal(...pts),...pts]) for (const n of vec) {
        view.setFloat32(offset,n,true); offset+=4;
      }
      offset+=2;
    }
    return buffer;
  }
  globalThis.PuzzleGeometry={Mesh,tau,range,normal,cross,dot,sub,bounds,check,rectangle,circle,loft,
    peg,tray,domino,blocks,extrude,bevel,bevelBoth,part,assemble,plate,plates,stl};
})();
