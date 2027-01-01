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
      while (loop.length>=3) {
        const i=loop.findIndex((b,i)=>{
          const a=loop[(i+loop.length-1)%loop.length], c=loop[(i+1)%loop.length];
          return orient(a,b,c)>0 && !loop.some(p=>p!==a && p!==b && p!==c &&
            orient(a,b,p)>=0 && orient(b,c,p)>=0 && orient(c,a,p)>=0);
        });
        if (i<0) throw Error("The slot could not be triangulated. Increase its spacing.");
        const a=loop[(i+loop.length-1)%loop.length], b=loop[i], c=loop[(i+1)%loop.length];
        m.tri(top(a),top(b),top(c)); m.tri(bottom(c),bottom(b),bottom(a));
        loop.splice(i,1);
      }
    }
    for (const edge of edges.values()) m.quad(...edge);
    return m;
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
    peg,tray,domino,blocks,extrude,part,assemble,plate,stl};
})();
