// Will each part print? Looks at the part the way a slicer does, layer by layer.
//
//   faults(part)   part is {name,v,f} in print pose, lowest point at z = 0
//   returns {size,volume,bed,faults:[{kind,at,size,note}],bridge,wall}
//
// kind     island    starts in mid air, nothing below and nothing beside it
//          overhang  sticks out more than `ledge` with no far side to bridge to
//          bridge    flat ceiling that spans more than `span`
//          slope     leans more than 45 degrees (3 degrees spare)
//          thin      a wall or pin under `wall`
//          bed       too little touches the plate, or the part is top-heavy
//          size      does not fit the plate
// Everything is measured on a grid of `grid` mm, so sizes are good to about that.
"use strict";
const limits={layer:.2,grid:.2,span:20,ledge:1.2,wall:1.2,lean:48,plate:220};

// A narrow neck can slip between grid points, so an island must also show on a finer grid.
function faults(part,options={}) {
  const r=slices(part,options); if (!r.faults.some(f=>f.kind==="island")) return r;
  const fine=slices(part,{...options,grid:(options.grid||limits.grid)*.6});
  return fine.faults.some(f=>f.kind==="island")?r:{...r,faults:r.faults.filter(f=>f.kind!=="island")};
}
function slices(part,options={}) {
  const o={...limits,...options},{v,f}=part,found=[];
  const lo=[0,1,2].map(i=>v.reduce((m,p)=>Math.min(m,p[i]),Infinity)),hi=[0,1,2].map(i=>v.reduce((m,p)=>Math.max(m,p[i]),-Infinity));
  const size=hi.map((x,i)=>x-lo[i]),g=o.grid,W=Math.ceil(size[0]/g)+6,H=Math.ceil(size[1]/g)+6,x0=lo[0]-3*g+g*.013,y0=lo[1]-3*g+g*.017;
  const place=i=>[+(x0+(i%W+.5)*g).toFixed(1),+(y0+(Math.floor(i/W)+.5)*g).toFixed(1)];
  const report=(kind,at,amount,note)=>found.push({kind,at,size:+amount.toFixed(2),note});
  if (Math.min(size[0],size[1])>o.plate || Math.max(size[0],size[1])>o.plate) report("size",[0,0,0],Math.max(size[0],size[1]),"longest side on the plate");

  // Leaning faces, grouped by how far they lean.
  let volume=0; const steep=new Map();
  for (const t of f) {
    const [a,b,c]=t.map(i=>v[i]),u=b.map((x,i)=>x-a[i]),w=c.map((x,i)=>x-a[i]);
    const n=[u[1]*w[2]-u[2]*w[1],u[2]*w[0]-u[0]*w[2],u[0]*w[1]-u[1]*w[0]],area=Math.hypot(...n)/2;
    volume+=(a[0]*(b[1]*c[2]-b[2]*c[1])+a[1]*(b[2]*c[0]-b[0]*c[2])+a[2]*(b[0]*c[1]-b[1]*c[0]))/6;
    const down=-n[2]/(2*area),low=Math.min(a[2],b[2],c[2])-lo[2],tall=Math.max(a[2],b[2],c[2])-lo[2]-low;
    if (down<.9995 && down>Math.sin(o.lean*Math.PI/180) && low+tall>.3) {
      const key=Math.round(Math.asin(down)*180/Math.PI/3),s=steep.get(key)||{area:0,lo:Infinity,hi:0,at:a,angle:0};
      s.area+=area; s.lo=Math.min(s.lo,low); s.hi=Math.max(s.hi,low+tall); s.angle=Math.max(s.angle,Math.asin(down)*180/Math.PI); steep.set(key,s);
    }
  }
  for (const s of steep.values()) if (s.area>3 && s.hi-s.lo>.5)
    report("slope",s.at.map((x,i)=>+(x-(i===2?lo[2]:0)).toFixed(1)),s.angle,"degrees from upright over "+s.area.toFixed(0)+" mm2");

  // Heights worth a look: one per upright stretch, every layer where faces slope.
  const marks=[...new Set(v.map(p=>Math.round((p[2]-lo[2])*1e4)/1e4))].sort((a,b)=>a-b);
  const tri=f.map(t=>t.map(i=>v[i])).map(t=>({t,a:Math.min(...t.map(p=>p[2]))-lo[2],b:Math.max(...t.map(p=>p[2]))-lo[2],
    up:Math.abs((t[1][0]-t[0][0])*(t[2][1]-t[0][1])-(t[1][1]-t[0][1])*(t[2][0]-t[0][0]))<1e-7}));
  const heights=[];
  for (let i=1,last=0;i<marks.length;i++) {
    const a=marks[i-1],b=marks[i];
    if (b-a<1e-3) continue;
    if (tri.some(q=>!q.up && q.a<b-1e-4 && q.b>a+1e-4)) {
      // Curved stretch. Keep layer spacing even across many close marks.
      if (b-last<o.layer && i<marks.length-1) continue;
      const from=Math.max(a,last),n=Math.max(1,Math.round((b-from)/o.layer));
      for (let k=0;k<n;k++) heights.push([from+(b-from)*(k+.5)/n,(b-from)/n]);
      last=b;
    } else { heights.push([(a+b)/2,b-a]); last=b; }
  }
  const grid=()=>new Uint8Array(W*H);
  function slice(z) {
    const rows=Array.from({length:H},()=>[]),Z=z+lo[2];
    for (const {t,a,b} of tri) if (a<z && b>z) {
      const p=[];
      for (let i=0;i<3;i++) {
        const q=t[i],r=t[(i+1)%3];
        if ((q[2]<Z)!==(r[2]<Z)) { const s=(Z-q[2])/(r[2]-q[2]); p.push([q[0]+s*(r[0]-q[0]),q[1]+s*(r[1]-q[1]),q[2]<Z]); }
      }
      // p[up] leaves the lower half. Orientation tells which side is solid.
      let [A,B]=p; if (!A[2]) [A,B]=[B,A];
      const [ya,yb]=[A[1],B[1]],sign=ya<yb?1:-1,y1=Math.min(ya,yb),y2=Math.max(ya,yb);
      for (let j=Math.max(0,Math.ceil((y1-y0)/g-.5));j<H;j++) {
        const y=y0+(j+.5)*g; if (y>=y2) break; if (y<y1) continue;
        rows[j].push([A[0]+(y-ya)/(yb-ya)*(B[0]-A[0]),sign]);
      }
    }
    const m=grid();
    rows.forEach((r,j)=>{
      r.sort((a,b)=>a[0]-b[0]); let w=0;
      for (let k=0;k+1<r.length;k++) {
        w+=r[k][1]; if (!w) continue;
        for (let i=Math.max(0,Math.ceil((r[k][0]-x0)/g-.5)),e=(r[k+1][0]-x0)/g-.5;i<e && i<W;i++) m[j*W+i]=1;
      }
    });
    return m;
  }
  // A round top is narrow only in its last layer. A weak wall stays narrow.
  let below=null,bedCells=0,bridge=0,wall=Infinity; const seen={},lasting=new Float32Array(W*H);
  heights.forEach(([z,dz],layer)=>{
    const m=slice(z); let any=false;
    if (!layer) {
      for (let i=0;i<m.length;i++) bedCells+=m[i];
    } else {
      const free=grid(),base=grid(); let sum=0;
      for (let i=0;i<m.length;i++) if (m[i]) { if (below[i]) base[i]=1; else { free[i]=1; sum++; } }
      if (sum*g*g>.3) {
        const d=distance(base,W,H),{label,groups}=pieces(free,W,H),whole=pieces(m,W,H);
        const held=new Set(); for (let i=0;i<m.length;i++) if (base[i]) held.add(whole.label[i]);
        for (const cells of groups) {
          if (cells.length*g*g<.5) continue;
          if (!held.has(whole.label[cells[0]])) { note("island",cells[0],cells.length*g*g,z,"mm2 begins in mid air"); continue; }
          let far=0,worst=0,at=cells[0],ledge=0,edge=cells[0];
          const some=Math.max(1,Math.floor(cells.length/400));
          for (let k=0;k<cells.length;k+=some) {
            const i=cells[k],off=Math.sqrt(d[i])*g;
            if (off<=o.ledge) continue;
            // Shortest straight strand through this spot with both ends held.
            let best=Infinity;
            for (let a=0;a<12;a++) {
              const c=Math.cos(a*Math.PI/12),s=Math.sin(a*Math.PI/12),one=run(i,c,s),two=run(i,-c,-s);
              if (one && two) best=Math.min(best,(one+two)*g);
            }
            if (best===Infinity) { if (off>ledge) { ledge=off; edge=i; } } else if (best>worst) { worst=best; at=i; }
          }
          bridge=Math.max(bridge,worst);
          if (ledge) note("overhang",edge,ledge,z,"mm past its support, nothing on the far side");
          if (worst>o.span) note("bridge",at,worst,z,"mm ceiling");
        }
        function run(i,c,s) {
          let x=i%W,y=Math.floor(i/W);
          for (let n=1;n<2000;n++) {
            const X=Math.round(x+c*n),Y=Math.round(y+s*n),j=Y*W+X;
            if (X<0||Y<0||X>=W||Y>=H || !m[j]) return 0;
            if (base[j]) return n;
          }
          return 0;
        }
      }
    }
    // Thin spots: what a round brush of diameter `wall` cannot reach.
    const out=grid(); for (let i=0;i<m.length;i++) out[i]=m[i]?0:1;
    const d=distance(out,W,H),R=o.wall/2/g,core=grid(); let cored=false;
    for (let i=0;i<m.length;i++) if (m[i] && Math.sqrt(d[i])-.5>=R-.55) { core[i]=1; cored=true; }
    const reach=cored?distance(core,W,H):null,left=grid();
    for (let i=0;i<m.length;i++) { if (m[i] && (!reach || Math.sqrt(reach[i])>R+.9)) { left[i]=1; any=true; lasting[i]+=dz; } else lasting[i]=0; }
    if (any) for (const cells of pieces(left,W,H).groups) {
      if (cells.length*g*g<.8 || cells.reduce((m,i)=>Math.max(m,lasting[i]),0)<1) continue;
      const t=2*Math.max(...cells.map(i=>Math.sqrt(d[i])-.5))*g;
      if (t<o.wall-.15) { wall=Math.min(wall,t); note("thin",cells[0],t,z,"mm wide, "+(cells.length*g*g).toFixed(1)+" mm2"); }
    }
    below=m;
  });
  function note(kind,i,amount,z,text) {
    // The same flaw shows on many layers. Keep the worst one at each place.
    const at=[...place(i),+z.toFixed(1)],key=kind+Math.round(at[0]/6)+","+Math.round(at[1]/6),old=seen[key];
    const worse=kind==="thin"?amount<(old?.size??Infinity):amount>(old?.size??0);
    if (old) { if (worse) Object.assign(old,{at,size:+amount.toFixed(2),note:text}); return; }
    found.push(seen[key]={kind,at,size:+amount.toFixed(2),note:text});
  }
  const bed=bedCells*g*g;
  if (bed<20 || size[2]>6*Math.sqrt(bed)) report("bed",[0,0,0],bed,"mm2 on the plate for "+size[2].toFixed(0)+" mm of height");
  return {name:part.name,size:size.map(x=>+x.toFixed(2)),volume:+(volume/1000).toFixed(2),bed:+bed.toFixed(0),bridge:+bridge.toFixed(1),wall,faults:found};
}

// Squared distance in cells to the nearest set cell (Felzenszwalb).
function distance(set,W,H) {
  const big=1e9,d=new Float32Array(W*H),n=Math.max(W,H),fn=new Float32Array(n),v=new Int32Array(n),z=new Float32Array(n+1);
  for (let i=0;i<d.length;i++) d[i]=set[i]?0:big;
  function line(at,step,len) {
    for (let i=0;i<len;i++) fn[i]=d[at+i*step];
    let k=0; v[0]=0; z[0]=-big; z[1]=big;
    for (let q=1;q<len;q++) {
      let s; do { const p=v[k]; s=((fn[q]+q*q)-(fn[p]+p*p))/(2*q-2*p); } while (s<=z[k] && --k>=0);
      if (k<0) k=-1;
      v[++k]=q; z[k]=k?s:-big; z[k+1]=big;
    }
    for (let q=0,j=0;q<len;q++) { while (z[j+1]<q) j++; d[at+q*step]=(q-v[j])**2+fn[v[j]]; }
  }
  for (let x=0;x<W;x++) line(x,W,H);
  for (let y=0;y<H;y++) line(y*W,1,W);
  return d;
}
// Connected groups of set cells, four neighbours.
function pieces(set,W,H) {
  const label=new Int32Array(W*H).fill(-1),groups=[];
  for (let s=0;s<set.length;s++) if (set[s] && label[s]<0) {
    const list=[s]; label[s]=groups.length;
    for (let k=0;k<list.length;k++) { const i=list[k]; for (const j of [i-1,i+1,i-W,i+W]) if (set[j] && label[j]<0) { label[j]=groups.length; list.push(j); } }
    groups.push(list);
  }
  return {label,groups};
}
module.exports={faults,limits};
