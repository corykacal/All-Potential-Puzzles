// Stacked slabs to one watertight solid, in millimetres. Plane regions are
// arrays of loops filled even-odd. Load after geometry.js.
//
//   layers([{region,z0,z1}])   upright walls and level faces
//   stack([{region,z0,z1,...}])   the same, but z0 and z1 may be functions of
//     (x,y). Use it for chamfers, domes, ribs, 45 degree lips and dovetails.
//
// Options of one stack slab, all optional:
//   c0, c1   45 degree chamfer in mm along the bottom and the top outline
//   rim      loops that get the chamfer. Default is every loop of the region
//   step     point spacing in mm for a curved z0 or z1
// stack(slabs,{creases}) also takes polylines along which a height function
// bends. Outlines of every slab are creases already, so a slope that bends only
// at some region's outline needs none. distance(loops) gives (x,y) -> distance
// to those outlines, which is how 45 degree slopes are written.
//
// Every edge goes into one planar arrangement on an integer 0.1 micrometre
// grid, so orientation tests are exact. All caps and walls reuse the same
// triangulation. Shared vertices always match and no cracks can appear.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.PuzzleGeometry) require("./geometry.js");
  const unit=1e4, limit=4e6, tau=2*Math.PI;
  const snap=x=>{
    const n=Math.round(x*unit);
    if (!(Math.abs(n)<=limit)) throw Error("Coordinate "+x+" is not a number within 400 mm");
    return n+0; // No negative zero
  };
  const at=(x,y,z)=>"("+[x,y,z].filter(n=>n!==undefined).map(n=>+(n/unit).toFixed(3)).join(", ")+")";
  const next=e=>e%3===2?e-2:e+1, prev=e=>e%3===0?e+2:e-1;

  // inputs: regions. Returns integer points, triangles as half edges, twins
  // and the winding number of every input in every triangle.
  // creases are polylines that split triangles but fill nothing. points are
  // extra vertices for curved faces.
  function arrange(inputs,creases=[],points=[]) {
    const X=[],Y=[],ids=new Map(), K=inputs.length;
    function vertex(x,y) {
      const key=(x+2*limit)*4*limit+y+2*limit;
      let i=ids.get(key);
      if (i===undefined) { ids.set(key,i=X.length); X.push(x); Y.push(y); }
      return i;
    }
    const orient=(a,b,c)=>(X[b]-X[a])*(Y[c]-Y[a])-(Y[b]-Y[a])*(X[c]-X[a]);

    // Undirected edges keyed by endpoint pair, each with signed crossings.
    let edges=new Map();
    const M=2**26;
    function add(map,a,b,list,sign,active,keep=false) {
      if (a===b) return;
      if (a>b) { [a,b]=[b,a]; sign=-sign; }
      const key=a*M+b;
      let e=map.get(key);
      if (!e) map.set(key,e={a,b,w:new Map(),active,keep});
      e.active||=active; e.keep||=keep;
      for (const [k,n] of list) e.w.set(k,(e.w.get(k)||0)+sign*n);
    }
    inputs.forEach((region,k)=>{
      if (!Array.isArray(region) || region.some(l=>!Array.isArray(l) || !Array.isArray(l[0])))
        throw Error("A region must be an array of loops of [x,y] points");
      for (const loop of region) {
        const p=loop.map(([x,y])=>vertex(snap(x),snap(y)));
        p.forEach((a,i)=>add(edges,a,p[(i+1)%p.length],[[k,1]],1,true));
      }
    });
    for (const line of creases) {
      const p=line.map(([x,y])=>vertex(snap(x),snap(y)));
      for (let i=1;i<p.length;i++) add(edges,p[i-1],p[i],[],1,true,true);
    }
    if (!edges.size) return {X,Y,tri:[],twin:[],wind:new Int32Array(0),K};

    // Split at crossings and at vertices within one grid unit of an edge.
    // Rounding can move an edge over another, so repeat on changed edges.
    for (let round=0;;round++) {
      if (round===60) throw Error("The outlines did not settle on the grid");
      const list=[...edges.values()].filter(e=>e.keep || [...e.w.values()].some(n=>n));
      const pairs=candidates(list,X,Y), cuts=list.map(()=>null);
      const cut=(i,v)=>{ (cuts[i]||=new Set()).add(v); };
      const near=(e,p)=>{
        if (p===e.a || p===e.b) return false;
        const dx=X[e.b]-X[e.a],dy=Y[e.b]-Y[e.a],L=dx*dx+dy*dy;
        const t=(X[p]-X[e.a])*dx+(Y[p]-Y[e.a])*dy;
        if (t<=0 || t>=L) return false;
        const d=orient(e.a,e.b,p);
        return d*d<=L;
      };
      pairs((i,j)=>{
        const e=list[i],f=list[j];
        if (!e.active && !f.active) return;
        let touched=false;
        for (const p of [f.a,f.b]) if (near(e,p)) { cut(i,p); touched=true; }
        for (const p of [e.a,e.b]) if (near(f,p)) { cut(j,p); touched=true; }
        if (touched || e.a===f.a || e.a===f.b || e.b===f.a || e.b===f.b) return;
        const p=orient(e.a,e.b,f.a),q=orient(e.a,e.b,f.b);
        if (!(p>0&&q<0 || p<0&&q>0)) return;
        const r=orient(f.a,f.b,e.a),s=orient(f.a,f.b,e.b);
        if (!(r>0&&s<0 || r<0&&s>0)) return;
        const t=p/(p-q);
        const v=vertex(Math.round(X[f.a]+t*(X[f.b]-X[f.a]))+0,Math.round(Y[f.a]+t*(Y[f.b]-Y[f.a]))+0);
        if (v!==e.a && v!==e.b) cut(i,v);
        if (v!==f.a && v!==f.b) cut(j,v);
      });
      if (!cuts.some(c=>c)) { edges=new Map(list.map(e=>[e.a*M+e.b,e])); break; }
      const fresh=new Map();
      list.forEach((e,i)=>{
        if (!cuts[i]) return add(fresh,e.a,e.b,e.w,1,false,e.keep);
        const dx=X[e.b]-X[e.a],dy=Y[e.b]-Y[e.a],along=v=>X[v]*dx+Y[v]*dy;
        const chain=[e.a,...[...cuts[i]].sort((a,b)=>along(a)-along(b)),e.b];
        for (let k=1;k<chain.length;k++) add(fresh,chain[k-1],chain[k],e.w,1,true,e.keep);
      });
      edges=fresh;
    }
    if (points.length) scatter(points,edges,X,Y,vertex);
    const {tri,twin}=triangulate(X,Y,edges,M,orient);

    // Crossing an edge changes the winding by exactly its signed count.
    const count=tri.length/3, wind=new Int32Array(count*K), seen=new Uint8Array(count);
    const queue=[Math.floor(twin.indexOf(-1)/3)];
    seen[queue[0]]=1;
    // The bounding box edge itself carries no region, so start from zero.
    while (queue.length) {
      const t=queue.pop();
      for (let e=3*t;e<3*t+3;e++) {
        const o=twin[e];
        if (o<0) continue;
        const s=Math.floor(o/3);
        if (seen[s]) continue;
        seen[s]=1; queue.push(s);
        for (let k=0;k<K;k++) wind[s*K+k]=wind[t*K+k];
        const a=tri[e],b=tri[next(e)],edge=edges.get(Math.min(a,b)*M+Math.max(a,b));
        if (edge) for (const [k,n] of edge.w) wind[s*K+k]-=a<b?n:-n;
      }
    }
    return {X,Y,tri,twin,wind,K};
  }

  // Add free points that keep a distance from every edge.
  function scatter(points,edges,X,Y,vertex) {
    const list=[...edges.values()], size=4*unit, cells=new Map();
    const cell=(i,j)=>i*65536+j, at=x=>Math.floor((x+limit)/size);
    list.forEach((e,k)=>{
      for (let i=at(Math.min(X[e.a],X[e.b])-size);i<=at(Math.max(X[e.a],X[e.b])+size);i++)
        for (let j=at(Math.min(Y[e.a],Y[e.b])-size);j<=at(Math.max(Y[e.a],Y[e.b])+size);j++) {
          const key=cell(i,j); if (!cells.has(key)) cells.set(key,[]); cells.get(key).push(k);
        }
    });
    for (const [px,py,gap=.4] of points) {
      const x=snap(px),y=snap(py),g=Math.min(gap*unit,size)**2;
      const close=(cells.get(cell(at(x),at(y)))||[]).some(k=>{
        const {a,b}=list[k],dx=X[b]-X[a],dy=Y[b]-Y[a],L=dx*dx+dy*dy;
        const t=Math.max(0,Math.min(1,((x-X[a])*dx+(y-Y[a])*dy)/L));
        return (X[a]+t*dx-x)**2+(Y[a]+t*dy-y)**2<g;
      });
      if (!close) vertex(x,y);
    }
  }

  // Uniform grid broad phase. Visits each pair that shares a cell once.
  function candidates(list,X,Y) {
    let x0=Infinity,y0=Infinity,x1=-Infinity,y1=-Infinity,total=0;
    for (const {a,b} of list) {
      x0=Math.min(x0,X[a],X[b]); x1=Math.max(x1,X[a],X[b]);
      y0=Math.min(y0,Y[a],Y[b]); y1=Math.max(y1,Y[a],Y[b]);
      total+=Math.hypot(X[b]-X[a],Y[b]-Y[a]);
    }
    const span=Math.max(x1-x0,y1-y0)+8;
    const size=Math.max(span/600,Math.min(span/4,total/list.length));
    const nx=Math.floor((x1-x0+8)/size)+1, ny=Math.floor((y1-y0+8)/size)+1;
    const cells=Array.from({length:nx*ny},()=>[]);
    const col=x=>Math.max(0,Math.min(nx-1,Math.floor((x-x0+4)/size)));
    const row=y=>Math.max(0,Math.min(ny-1,Math.floor((y-y0+4)/size)));
    list.forEach(({a,b},i)=>{
      if (Y[a]>Y[b]) [a,b]=[b,a];
      const r0=row(Y[a]-3),r1=row(Y[b]+3),dy=Y[b]-Y[a],dx=X[b]-X[a];
      for (let r=r0;r<=r1;r++) {
        let p=X[a],q=X[b];
        if (r0!==r1 && dy) {
          const lo=y0-4+r*size-3, hi=lo+size+6;
          p=X[a]+dx*Math.max(0,Math.min(1,(lo-Y[a])/dy));
          q=X[a]+dx*Math.max(0,Math.min(1,(hi-Y[a])/dy));
        }
        for (let c=col(Math.min(p,q)-3),d=col(Math.max(p,q)+3);c<=d;c++) cells[r*nx+c].push(i);
      }
    });
    return visit=>{
      const done=new Set(), n=list.length;
      for (const cell of cells) for (let i=1;i<cell.length;i++) for (let j=0;j<i;j++) {
        const e=list[cell[i]],f=list[cell[j]];
        if (Math.max(X[e.a],X[e.b])+2<Math.min(X[f.a],X[f.b]) ||
            Math.max(X[f.a],X[f.b])+2<Math.min(X[e.a],X[e.b]) ||
            Math.max(Y[e.a],Y[e.b])+2<Math.min(Y[f.a],Y[f.b]) ||
            Math.max(Y[f.a],Y[f.b])+2<Math.min(Y[e.a],Y[e.b])) continue;
        const key=cell[j]*n+cell[i]; // Cells list edges in increasing order
        if (done.has(key)) continue;
        done.add(key); visit(cell[j],cell[i]);
      }
    };
  }

  // Constrained Delaunay triangulation inside a box that clears every point.
  function triangulate(X,Y,edges,M,orient) {
    const n=X.length;
    let x0=Infinity,y0=Infinity,x1=-Infinity,y1=-Infinity;
    for (let i=0;i<n;i++) {
      x0=Math.min(x0,X[i]); x1=Math.max(x1,X[i]); y0=Math.min(y0,Y[i]); y1=Math.max(y1,Y[i]);
    }
    const pad=Math.ceil(Math.max(x1-x0,y1-y0)/8)+10;
    X.push(x0-pad,x1+pad,x1+pad,x0-pad); Y.push(y0-pad,y0-pad,y1+pad,y1+pad);
    const tri=[n,n+1,n+2,n,n+2,n+3], twin=[-1,-1,3,2,-1,-1], from=new Int32Array(n+4);
    [0,1,2,3,4,5].forEach(e=>{ from[tri[e]]=e; });
    const link=(a,b)=>{ twin[a]=b; if (b>=0) twin[b]=a; };
    const put=(e,a,b,c)=>{
      tri[e]=a; tri[e+1]=b; tri[e+2]=c; from[a]=e; from[b]=e+1; from[c]=e+2;
    };
    const incircle=(a,b,c,d)=>{
      const ax=X[a]-X[d],ay=Y[a]-Y[d],bx=X[b]-X[d],by=Y[b]-Y[d],cx=X[c]-X[d],cy=Y[c]-Y[d];
      const A=ax*ax+ay*ay,B=bx*bx+by*by,C=cx*cx+cy*cy;
      const bc=bx*cy,cb=by*cx,ca=cx*ay,ac=cy*ax,ab=ax*by,ba=ay*bx;
      const det=A*(bc-cb)+B*(ca-ac)+C*(ab-ba);
      // Flip only when the sign is certain. This also guarantees an end.
      return det>2e-15*(A*(Math.abs(bc)+Math.abs(cb))+B*(Math.abs(ca)+Math.abs(ac))+C*(Math.abs(ab)+Math.abs(ba)));
    };
    function flip(e) {
      const f=twin[e],en=next(e),ep=prev(e),fn=next(f),fp=prev(f);
      const a=tri[e],b=tri[en],c=tri[ep],d=tri[fp];
      const tb=twin[en],tc=twin[ep],td=twin[fn],te=twin[fp];
      tri[e]=d; tri[en]=c; tri[ep]=a; tri[f]=c; tri[fn]=d; tri[fp]=b;
      from[d]=e; from[c]=en; from[a]=ep; from[b]=fp;
      link(en,tc); link(ep,td); link(fn,te); link(fp,tb);
      return [en,ep,fn,fp];
    }
    const fixed=e=>{
      const a=tri[e],b=tri[next(e)];
      return edges.has(Math.min(a,b)*M+Math.max(a,b));
    };
    function legalize(stack,keep) {
      while (stack.length) {
        const e=stack.pop(),f=twin[e];
        if (f<0 || keep && fixed(e)) continue;
        if (incircle(tri[e],tri[next(e)],tri[prev(e)],tri[prev(f)])) stack.push(...flip(e));
      }
    }
    // Serpentine order keeps each search short.
    const rows=Math.max(1,Math.ceil(Math.sqrt(n)/2)), band=(y1-y0+1)/rows;
    const bin=i=>Math.floor((Y[i]-y0)/band);
    const order=Array.from({length:n},(_,i)=>i).sort((a,b)=>bin(a)-bin(b) ||
      (bin(a)%2?X[b]-X[a]:X[a]-X[b]) || a-b);
    let here=0;
    for (const p of order) {
      let side=-1;
      for (let steps=0,came=-1;;steps++) {
        if (steps>4*tri.length) throw Error("Point location failed");
        let go=-1; side=-1;
        for (let k=0;k<3;k++) {
          const e=here+(k+steps)%3;
          const s=orient(tri[e],tri[next(e)],p);
          if (s<0 && e!==came) { go=e; break; }
          if (s===0) side=e;
        }
        if (go<0) break;
        came=twin[go]; here=came-came%3;
      }
      const e=side<0?here:side, t=here, end=tri.length;
      if (side<0) {
        const a=tri[t],b=tri[t+1],c=tri[t+2],tb=twin[t+1],tc=twin[t+2];
        put(t,a,b,p); put(end,b,c,p); put(end+3,c,a,p);
        link(end,tb); link(end+3,tc);
        link(t+1,end+2); link(end+1,end+5); link(end+4,t+2);
        legalize([t,end,end+3],false);
      } else {
        const f=twin[e],a=tri[e],b=tri[next(e)],c=tri[prev(e)],d=tri[prev(f)];
        const bc=twin[next(e)],ca=twin[prev(e)],ad=twin[next(f)],db=twin[prev(f)];
        const s=e-e%3,u=f-f%3;
        put(s,c,a,p); put(u,a,d,p); put(end,d,b,p); put(end+3,b,c,p);
        link(s,ca); link(u,ad); link(end,db); link(end+3,bc);
        link(s+1,u+2); link(u+1,end+2); link(end+1,end+5); link(end+4,s+2);
        legalize([s,u,end,end+3],false);
      }
      here=from[p]-from[p]%3;
    }
    // Recover each missing outline edge by flipping the edges it crosses.
    for (const {a,b} of edges.values()) {
      const crossing=[];
      let e=from[a], start=e, found=false;
      do {
        const r=tri[next(e)],l=tri[prev(e)];
        if (r===b || l===b) { found=true; break; }
        if (orient(a,b,r)<0 && orient(a,b,l)>0) { crossing.push(next(e)); break; }
        e=twin[prev(e)];
      } while (e>=0 && e!==start);
      if (found) continue;
      if (!crossing.length) throw Error("Outline edge was lost near "+at(X[a],Y[a]));
      for (;;) {
        const f=twin[crossing[crossing.length-1]],v=tri[prev(f)];
        if (v===b) break;
        const s=orient(a,b,v);
        if (!s) throw Error("Unsplit vertex near "+at(X[v],Y[v]));
        crossing.push(s>0?next(f):prev(f));
      }
      // Store endpoint pairs. Half-edge numbers change during flips.
      const pairs=crossing.map(e=>[tri[e],tri[next(e)]]);
      const find=(u,v)=>{
        // A corner of the outer box has an open fan, so turn both ways.
        let e=from[u];
        const s=e;
        do {
          if (tri[next(e)]===v) return e;
          e=twin[prev(e)];
        } while (e!==s && e>=0);
        for (e=twin[s];e>=0;e=twin[e]) {
          e=next(e);
          if (e===s) break;
          if (tri[next(e)]===v) return e;
        }
        throw Error("Edge was lost during triangulation");
      };
      for (let guard=0;pairs.length;guard++) {
        if (guard>1e6) throw Error("Edge recovery failed near "+at(X[a],Y[a]));
        const [u,v]=pairs.shift(),e=find(u,v),f=twin[e],c=tri[prev(e)],d=tri[prev(f)];
        if (orient(d,c,u)*orient(d,c,v)>=0) { pairs.push([u,v]); continue; }
        flip(e);
        if (c===a || c===b || d===a || d===b) continue;
        if (orient(a,b,c)*orient(a,b,d)<0) pairs.push([c,d]);
      }
    }
    legalize(Array.from({length:tri.length},(_,i)=>i),true);
    return {tri,twin};
  }

  // Directed outlines around the chosen triangles, material on the left.
  function trace({X,Y,tri,twin},keep) {
    const out=new Map();
    for (let e=0;e<tri.length;e++) {
      const o=twin[e];
      if (!keep[Math.floor(e/3)] || o>=0 && keep[Math.floor(o/3)]) continue;
      if (!out.has(tri[e])) out.set(tri[e],[]);
      out.get(tri[e]).push(tri[next(e)]);
    }
    const loops=[];
    for (const [first,ends] of out) while (ends.length) {
      const loop=[first];
      let a=first,b=ends.pop();
      while (b!==first) {
        loop.push(b);
        const list=out.get(b);
        let best=0;
        if (list.length>1) {
          // At a shared corner take the leftmost turn, so loops stay simple.
          const back=Math.atan2(Y[a]-Y[b],X[a]-X[b]);
          const angle=c=>((back-Math.atan2(Y[c]-Y[b],X[c]-X[b]))%tau+tau)%tau||tau;
          for (let i=1;i<list.length;i++) if (angle(list[i])<angle(list[best])) best=i;
        }
        a=b; b=list.splice(best,1)[0];
      }
      const n=loop.length;
      const tidy=loop.filter((b,i)=>{
        const a=loop[(i+n-1)%n],c=loop[(i+1)%n];
        return (X[b]-X[a])*(Y[c]-Y[b])!==(Y[b]-Y[a])*(X[c]-X[b]);
      });
      if (tidy.length>2) loops.push(tidy.map(i=>[X[i]/unit,Y[i]/unit]));
    }
    return loops;
  }
  function select(inputs,test) {
    const g=arrange(inputs), keep=new Uint8Array(g.tri.length/3);
    for (let t=0;t<keep.length;t++) keep[t]=test(k=>g.wind[t*g.K+k])?1:0;
    return trace(g,keep);
  }
  const some=(w,from,to)=>{ for (let k=from;k<to;k++) if (w(k)&1) return true; return false; };
  const union=(...r)=>select(r,w=>some(w,0,r.length));
  const difference=(...r)=>select(r,w=>w(0)&1 && !some(w,1,r.length));
  const intersection=(...r)=>select(r,w=>{ for (let k=0;k<r.length;k++) if (!(w(k)&1)) return false; return true; });

  const disc=(cx,cy,r,n=72)=>[Array.from({length:n},(_,i)=>
    [cx+r*Math.cos(tau*i/n),cy+r*Math.sin(tau*i/n)])];
  const rect=(x0,y0,x1,y1)=>[[[x0,y0],[x1,y0],[x1,y1],[x0,y1]]];
  // Rotate about the origin in radians, then shift.
  const transform=(region,{rotate=0,dx=0,dy=0}={})=>{
    const c=Math.cos(rotate),s=Math.sin(rotate);
    return region.map(l=>l.map(([x,y])=>[x*c-y*s+dx,x*s+y*c+dy]));
  };
  const signed=l=>l.reduce((s,[x,y],i)=>{ const q=l[(i+1)%l.length]; return s+x*q[1]-y*q[0]; },0)/2;
  // Exact for unions etc, whose loops are outer CCW and holes CW. Tidy first
  // so raw even-odd input also works.
  const area=region=>union(region).reduce((s,l)=>s+signed(l),0);

  // Round ended strokes. n is the number of sides of a full circle.
  function capsules(lines,r,n) {
    const loops=[];
    for (const line of lines) for (let i=0;i<Math.max(1,line.length-1);i++) {
      const p=line[i],q=line[i+1]||p,base=Math.atan2(q[1]-p[1],q[0]-p[0])-Math.PI/2;
      const half=Math.ceil(n/2), ring=[];
      for (let side=0;side<2;side++) for (let k=0;k<=half;k++) {
        const c=side?p:q,a=base+side*Math.PI+Math.PI*k/half;
        ring.push([c[0]+r*Math.cos(a),c[1]+r*Math.sin(a)]);
      }
      loops.push(ring);
    }
    return loops;
  }
  const stroke=(lines,width,n=32)=>{
    if (typeof lines[0]?.[0]==="number") lines=[lines];
    return select([capsules(lines,width/2,n)],w=>w(0)!==0);
  };
  // Positive grows, negative shrinks. Corners become round on the far side.
  function offset(region,d,n=32) {
    if (!d) return union(region);
    const edge=capsules(region.map(l=>[...l,l[0]]),Math.abs(d),n);
    return select([region,edge],d>0?w=>w(0)&1 || w(1):w=>w(0)&1 && !w(1));
  }

  function layers(slabs) {
    const z=[], spans=slabs.map(({z0,z1,region},i)=>{
      const a=snap(z0),b=snap(z1);
      if (!(a<b)) throw Error("Slab "+i+" needs z0 below z1");
      z.push(a,b);
      return [a,b,region];
    });
    const levels=[...new Set(z)].sort((a,b)=>a-b), L=levels.length;
    const g=arrange(spans.map(s=>s[2])), {X,Y,tri,twin,wind,K}=g, count=tri.length/3;
    // One row of prisms per gap between levels, with an empty row outside.
    const solid=Array.from({length:L+1},()=>new Uint8Array(count));
    spans.forEach(([a,b],k)=>{
      for (let i=levels.indexOf(a);levels[i]<b;i++)
        for (let t=0;t<count;t++) if (wind[t*K+k]&1) solid[i+1][t]=1;
    });
    const ids=new Map(),v=[],raw=[],f=[];
    const point=(p,i)=>{
      const key=p*L+i;
      let id=ids.get(key);
      if (id===undefined) {
        ids.set(key,id=v.length);
        raw.push([X[p],Y[p],levels[i]]);
        v.push([X[p]/unit,Y[p]/unit,levels[i]/unit]);
      }
      return id;
    };
    for (let i=0;i<L;i++) for (let t=0;t<count;t++) {
      const under=solid[i][t],over=solid[i+1][t];
      if (under===over) continue;
      const q=[tri[3*t],tri[3*t+1],tri[3*t+2]].map(p=>point(p,i));
      f.push(under?q:q.reverse());
    }
    for (let i=0;i<L-1;i++) for (let e=0;e<tri.length;e++) {
      const o=twin[e], row=solid[i+1];
      if (!row[Math.floor(e/3)] || o>=0 && row[Math.floor(o/3)]) continue;
      const a=tri[e],b=tri[next(e)];
      const p=point(a,i),q=point(b,i),r=point(b,i+1),s=point(a,i+1);
      f.push([p,q,r],[p,r,s]);
    }
    if (!f.length) throw Error("The slabs are empty");
    audit(raw,f);
    return {v,f};
  }

  // Distance from a point to the nearest of the given outlines.
  function distance(loops) {
    const s=[];
    for (const l of loops) l.forEach(([x,y],i)=>{ const q=l[(i+1)%l.length]; s.push([x,y,q[0]-x,q[1]-y]); });
    return (x,y)=>{
      let best=Infinity;
      for (const [a,b,dx,dy] of s) {
        const L=dx*dx+dy*dy,t=L?Math.max(0,Math.min(1,((x-a)*dx+(y-b)*dy)/L)):0;
        best=Math.min(best,(a+t*dx-x)**2+(b+t*dy-y)**2);
      }
      return Math.sqrt(best);
    };
  }
  // Cut long edges so a curved face can follow them.
  const subdivide=(region,step)=>region.map(l=>l.flatMap((p,i)=>{
    const q=l[(i+1)%l.length],n=Math.max(1,Math.ceil(Math.hypot(q[0]-p[0],q[1]-p[1])/step-1e-6));
    return Array.from({length:n},(_,k)=>[p[0]+(q[0]-p[0])*k/n,p[1]+(q[1]-p[1])*k/n]);
  }));

  // Slabs between two height functions. Inside one triangle every height is
  // linear. Heights are evaluated once per slab and plane vertex, so all faces
  // that meet there agree to the last bit.
  function stack(slabs,{creases=[]}={}) {
    const lines=creases.map(l=>l), points=[], heights=[];
    const regions=slabs.map(({region,z0,z1,c0=0,c1=0,rim,step},i)=>{
      let r=region;
      if (step) {
        r=subdivide(union(region),step);
        const all=r.flat(),x0=Math.min(...all.map(p=>p[0])),x1=Math.max(...all.map(p=>p[0]));
        const y0=Math.min(...all.map(p=>p[1])),y1=Math.max(...all.map(p=>p[1])),h=step*Math.sqrt(3)/2;
        for (let j=0,y=y0;y<=y1;y+=h,j++) for (let x=x0+(j%2)*step/2;x<=x1;x+=step)
          if (within(r,x,y)) points.push([x,y,step*.4]);
      }
      let lo=typeof z0==="function"?z0:()=>z0, hi=typeof z1==="function"?z1:()=>z1;
      if (c0 || c1) {
        const loops=rim||r, d=distance(loops), base=lo, top=hi;
        for (const c of new Set([c0,c1])) if (c) for (const l of offset(r,-c)) lines.push([...l,l[0]]);
        // Curved corners of the inner outline sit a hair closer than c.
        const fall=(x,y,c)=>{ const e=d(x,y); return e>c-.02?0:c-e; };
        if (c0) lo=(x,y)=>base(x,y)+fall(x,y,c0);
        if (c1) hi=(x,y)=>top(x,y)-fall(x,y,c1);
      }
      heights.push([lo,hi]);
      return r;
    });
    const g=arrange(regions,lines,points), {X,Y,tri,twin,wind,K}=g, count=tri.length/3;
    const memo=heights.map(h=>h.map(()=>new Map()));
    const height=(k,end,p)=>{
      const m=memo[k][end]; let z=m.get(p);
      if (z===undefined) m.set(p,z=snap(heights[k][end](X[p]/unit,Y[p]/unit)));
      return z;
    };
    const spot=p=>at(X[p],Y[p]);
    // Solid intervals over each triangle, as three heights per end.
    const solid=Array.from({length:count},(_,t)=>{
      const P=[tri[3*t],tri[3*t+1],tri[3*t+2]],list=[];
      for (let k=0;k<K;k++) if (wind[t*K+k]&1) {
        const lo=P.map(p=>height(k,0,p)),hi=P.map(p=>height(k,1,p));
        if (lo.some((z,i)=>z>hi[i])) {
          if (lo.every((z,i)=>z>=hi[i])) continue; // Nothing of this slab here
          throw Error("Slab "+k+" crosses itself near "+spot(P[0])+". Add a crease there");
        }
        if (lo.some((z,i)=>z<hi[i])) list.push([lo,hi]);
      }
      list.sort((a,b)=>a[0][0]+a[0][1]+a[0][2]-b[0][0]-b[0][1]-b[0][2]);
      const out=[];
      for (const s of list) {
        const last=out[out.length-1];
        if (!last || s[0].every((z,i)=>z>=last[1][i]) && s[0].some((z,i)=>z>last[1][i])) { out.push(s.map(z=>[...z])); continue; }
        if (s[0].some((z,i)=>z>last[1][i])) throw Error("Two slabs cross near "+spot(P[0])+". Add a crease there");
        if (s[0].some((z,i)=>z<last[0][i])) {
          if (s[0].some((z,i)=>z>last[0][i])) throw Error("Two undersides cross near "+spot(P[0])+". Add a crease there");
          last[0]=[...s[0]];
        }
        const more=s[1].some((z,i)=>z>last[1][i]),less=s[1].some((z,i)=>z<last[1][i]);
        if (more && less) throw Error("Two tops cross near "+spot(P[0])+". Add a crease there");
        if (more) last[1]=[...s[1]];
      }
      return out;
    });
    const levels=new Map();
    for (let t=0;t<count;t++) for (const s of solid[t]) for (const end of s) for (let i=0;i<3;i++) {
      const p=tri[3*t+i];
      if (!levels.has(p)) levels.set(p,new Set());
      levels.get(p).add(end[i]);
    }
    for (const [p,s] of levels) levels.set(p,[...s].sort((a,b)=>a-b));
    const ids=new Map(),v=[],raw=[],f=[];
    const point=(p,z)=>{
      const key=p+":"+z; let id=ids.get(key);
      if (id===undefined) {
        ids.set(key,id=v.length); raw.push([X[p],Y[p],z]); v.push([X[p]/unit,Y[p]/unit,z/unit]);
      }
      return id;
    };
    const face=(a,b,c)=>{ if (a!==b && b!==c && c!==a) f.push([a,b,c]); };
    for (let t=0;t<count;t++) for (const [lo,hi] of solid[t]) {
      const P=[tri[3*t],tri[3*t+1],tri[3*t+2]];
      face(...P.map((p,i)=>point(p,hi[i])));
      face(...P.map((p,i)=>point(p,lo[i])).reverse());
    }
    for (let e=0;e<tri.length;e++) {
      const t=Math.floor(e/3),o=twin[e],mine=solid[t];
      if (!mine.length) continue;
      const i=e%3,j=(i+1)%3,a=tri[e],b=tri[next(e)];
      const ends=(list,i,j)=>list.map(([lo,hi])=>[[lo[i],lo[j]],[hi[i],hi[j]]]);
      const left=ends(mine,i,j), right=o<0?[]:ends(solid[Math.floor(o/3)],(o%3+1)%3,o%3);
      const cuts=[...new Map([...left,...right].flat().map(s=>[s.join(),s])).values()].sort((p,q)=>p[0]+p[1]-q[0]-q[1]);
      for (let k=1;k<cuts.length;k++) {
        const s=cuts[k-1],q=cuts[k];
        if (s[0]>q[0] || s[1]>q[1]) throw Error("Heights cross on the edge "+spot(a)+" to "+spot(b)+". Add a crease there");
        const has=list=>list.some(([lo,hi])=>lo[0]<=s[0] && lo[1]<=s[1] && hi[0]>=q[0] && hi[1]>=q[1]);
        if (!has(left) || has(right)) continue;
        const side=(p,from,to)=>levels.get(p).filter(z=>z>=from && z<=to).map(z=>point(p,z));
        const A=side(a,s[0],q[0]),B=side(b,s[1],q[1]);
        // Zip the two upright sides together, lower end first.
        for (let x=0,y=0;x<A.length-1 || y<B.length-1;) {
          const up=x<A.length-1 && (y===B.length-1 || (raw[A[x+1]][2]-s[0])*(q[1]-s[1]||1)<=(raw[B[y+1]][2]-s[1])*(q[0]-s[0]||1));
          if (up) { face(A[x],B[y],A[x+1]); x++; } else { face(A[x],B[y],B[y+1]); y++; }
        }
      }
    }
    if (!f.length) throw Error("The slabs are empty");
    audit(raw,f);
    return {v,f};
  }
  function within(region,x,y) {
    let odd=false;
    for (const l of region) for (let i=0,j=l.length-1;i<l.length;j=i++) {
      const [a,b]=l[i],[c,d]=l[j];
      if ((b>y)!==(d>y) && x<(c-a)*(y-b)/(d-b)+a) odd=!odd;
    }
    return odd;
  }

  // Name the place where two bodies meet only along an edge or at a point.
  function audit(raw,f) {
    const spot=i=>at(...raw[i]), n=raw.length, edges=new Map(), links=raw.map(()=>new Map());
    for (const [a,b,c] of f) for (const [p,q,r] of [[a,b,c],[b,c,a],[c,a,b]]) {
      const key=p*n+q;
      if (edges.has(key)) throw Error("Solid pinched along the edge "+spot(p)+" to "+spot(q)+
        ". Overlap the two bodies there or separate them.");
      edges.set(key,r); links[p].set(q,r);
    }
    links.forEach((link,i)=>{
      const first=link.keys().next().value;
      let j=first,count=0;
      do { j=link.get(j); count++; } while (j!==first && j!==undefined && count<=link.size);
      if (j===undefined) throw Error("Internal error: open surface at "+spot(i));
      if (count!==link.size) throw Error("Solid pinched at the point "+spot(i)+
        ". Overlap the two bodies there or separate them.");
    });
    const shell=new Int32Array(n).fill(-1), found=[];
    for (let s=0;s<n;s++) if (shell[s]<0) {
      const stack=[s]; shell[s]=found.length; found.push({spot:s,volume:0});
      while (stack.length) for (const j of links[stack.pop()].keys())
        if (shell[j]<0) { shell[j]=shell[s]; stack.push(j); }
    }
    if (found.length===1) return;
    for (const [a,b,c] of f) {
      const [p,q,r]=[a,b,c].map(i=>raw[i].map(x=>x/unit));
      found[shell[a]].volume+=(p[0]*(q[1]*r[2]-q[2]*r[1])+p[1]*(q[2]*r[0]-q[0]*r[2])+
        p[2]*(q[0]*r[1]-q[1]*r[0]))/6;
    }
    throw Error("Slabs form "+found.length+" separate shells: "+found.slice(0,6).map(s=>
      (s.volume<0?"sealed cavity":"body")+" of "+Math.abs(s.volume).toFixed(2)+" mm3 near "+spot(s.spot)).join("; "));
  }

  globalThis.PuzzleSolid={union,difference,intersection,disc,rect,transform,offset,stroke,area,layers,
    stack,distance,subdivide,within};
  if (typeof module==="object" && module.exports) module.exports=globalThis.PuzzleSolid;
})();
