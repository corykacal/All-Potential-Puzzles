// Solid parts on a table in soft daylight, drawn in plain Node. The same input gives the same picture.
//
//   shot(parts,{look,tilt,yaw,away,scale,width,height}) returns the bytes of a PNG.
//
// parts are {color,v,f} in mm, standing on the table z = 0. The camera looks at the point
// look from away mm, tilt degrees from above the horizon and yaw degrees around. scale is
// pixels per mm at that point. Nothing is fitted to the parts, so two pictures with the
// same numbers have the same camera.
"use strict";
const zlib=require("node:zlib");
const range=n=>Array.from({length:n},(_,i)=>i), rad=Math.PI/180;
const unit=a=>{ const l=Math.hypot(...a); return a.map(x=>x/l); };
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const linear=c=>[1,3,5].map(i=>(parseInt(c.slice(i,i+2),16)/255)**2.2);

// All corners and triangles in flat lists. Normals are smoothed where faces meet at less than 40 degrees.
function gather(parts) {
  const V=[], F=[], N=[], C=[];
  for (const {v,f,color} of parts) {
    const at=V.length/3, paint=linear(color), around=v.map(()=>[]);
    const face=f.map(([a,b,c],k)=>{
      for (const i of [a,b,c]) around[i].push(k);
      return cross([0,1,2].map(q=>v[b][q]-v[a][q]),[0,1,2].map(q=>v[c][q]-v[a][q]));
    }), size=face.map(n=>Math.hypot(...n));
    for (const p of v) V.push(p[0],p[1],p[2]);
    f.forEach((t,k)=>{
      if (!size[k]) return;
      for (const i of t) {
        let x=0,y=0,z=0; const n=face[k];
        for (const o of around[i]) { const m=face[o]; if (m[0]*n[0]+m[1]*n[1]+m[2]*n[2]>=.766*size[k]*size[o]) { x+=m[0]; y+=m[1]; z+=m[2]; } }
        const l=Math.hypot(x,y,z)||1; N.push(x/l,y/l,z/l); F.push(at+i);
      }
      C.push(...paint);
    });
  }
  return {V:Float64Array.from(V),F:Int32Array.from(F),N:Float32Array.from(N),C:Float32Array.from(C)};
}
// Fill triangles that face the eye. q holds x, y and nearness of every corner, y upwards.
function fill(q,F,W,H,near,who) {
  for (let t=0;t<F.length;t+=3) {
    const a=3*F[t],b=3*F[t+1],c=3*F[t+2], ax=q[a],ay=q[a+1],bx=q[b]-ax,by=q[b+1]-ay,cx=q[c]-ax,cy=q[c+1]-ay, area=bx*cy-by*cx;
    if (area<=1e-9) continue;
    const gx=((q[b+2]-q[a+2])*cy-(q[c+2]-q[a+2])*by)/area, gy=((q[c+2]-q[a+2])*bx-(q[b+2]-q[a+2])*cx)/area;
    const y0=Math.max(0,Math.ceil(ay+Math.min(0,by,cy)-.5)), y1=Math.min(H-1,Math.floor(ay+Math.max(0,by,cy)-.5));
    for (let y=y0;y<=y1;y++) {
      const v=y+.5-ay; let l=-Infinity, r=Infinity;
      // Each edge bounds the row on one side
      for (let e=0;e<3;e++) {
        const px=e?e<2?bx:cx:0, py=e?e<2?by:cy:0, dx=(e?e<2?cx:0:bx)-px, dy=(e?e<2?cy:0:by)-py;
        if (dy===0) { if (dx*(v-py)<0) l=Infinity; continue; }
        const x=px+dx*(v-py)/dy; if (dy<0) { if (x>l) l=x; } else if (x<r) r=x;
      }
      const x0=Math.max(0,Math.ceil(ax+l-.5)), x1=Math.min(W-1,Math.floor(ax+r-.5));
      for (let x=x0,d=q[a+2]+(x0+.5-ax)*gx+v*gy,i=y*W+x0;x<=x1;x++,i++,d+=gx) if (d>near[i]) { near[i]=d; if (who) who[i]=t; }
    }
  }
}
function png(w,h,rgb) {
  const raw=Buffer.alloc(h*(3*w+1)), line=3*w, sum=b=>{ let s=0; for (const x of b) s+=x<128?x:256-x; return s; };
  for (let y=0;y<h;y++) {
    const row=rgb.subarray(y*line,(y+1)*line), over=y?rgb.subarray((y-1)*line,y*line):new Uint8Array(line); let best=null;
    for (const k of [1,2,4]) {
      const b=Buffer.alloc(line);
      for (let x=0;x<line;x++) {
        const l=x>2?row[x-3]:0,u=over[x],c=x>2?over[x-3]:0,p=l+u-c,dl=Math.abs(p-l),du=Math.abs(p-u),dc=Math.abs(p-c);
        b[x]=row[x]-(k===1?l:k===2?u:dl<=du && dl<=dc?l:du<=dc?u:c);
      }
      const s=sum(b); if (!best || s<best.s) best={s,k,b};
    }
    raw[y*(line+1)]=best.k; best.b.copy(raw,y*(line+1)+1);
  }
  const chunk=(type,data)=>{ const t=Buffer.concat([Buffer.from(type),data]), o=Buffer.alloc(t.length+8); o.writeUInt32BE(data.length,0); t.copy(o,4); o.writeUInt32BE(zlib.crc32(t),t.length+4); return o; };
  const size=Buffer.alloc(13); size.writeUInt32BE(w,0); size.writeUInt32BE(h,4); size[8]=8; size[9]=2;
  return Buffer.concat([Buffer.from([137,80,78,71,13,10,26,10]),chunk("IHDR",size),chunk("IDAT",zlib.deflateSync(raw,{level:9})),chunk("IEND",Buffer.alloc(0))]);
}

function shot(parts,{look=[0,0,0],tilt=42,yaw=-20,away=700,scale=4,width=1200,height=800,sun=[-.42,-.34,.84],table="#eef2f4",fine=2}={}) {
  const {V,F,N,C}=gather(parts), W=width*fine, H=height*fine, M=W*H, s=scale*fine, n=V.length/3;
  const ca=Math.cos(yaw*rad),sa=Math.sin(yaw*rad),sb=Math.sin(tilt*rad),cb=Math.cos(tilt*rad);
  const right=[ca,-sa,0], up=[sa*sb,ca*sb,cb], eye=[-sa*cb,-ca*cb,sb];
  // What the camera sees: a triangle for every small pixel, or the table.
  const q=new Float64Array(3*n), near=new Float32Array(M), who=new Int32Array(M).fill(-1);
  for (let i=0;i<3*n;i+=3) {
    const x=V[i]-look[0],y=V[i+1]-look[1],z=V[i+2]-look[2], k=away/(away-(x*eye[0]+y*eye[1]+z*eye[2]));
    q[i]=W/2+(x*right[0]+y*right[1])*k*s; q[i+1]=H/2+(x*up[0]+y*up[1]+z*up[2])*k*s; q[i+2]=k;
  }
  fill(q,F,W,H,near,who);
  const P=new Float32Array(3*M), D=new Float32Array(3*M), E=look.map((x,i)=>x+away*eye[i]);
  for (let i=0;i<M;i++) {
    const u=(i%W+.5-W/2)/s, v=((i/W|0)+.5-H/2)/s, t=who[i], dx=u*right[0]+v*up[0]-away*eye[0], dy=u*right[1]+v*up[1]-away*eye[1], dz=v*up[2]-away*eye[2];
    const far=t<0?-E[2]/dz:1/near[i];                       // along the line of sight, 1 is the distance of look
    const x=E[0]+dx*far, y=E[1]+dy*far, z=E[2]+dz*far; let a=0,b=0,c=1;
    if (t>=0) {
      const A=3*F[t],B=3*F[t+1],G=3*F[t+2], px=i%W+.5-q[A],py=(i/W|0)+.5-q[A+1], bx=q[B]-q[A],by=q[B+1]-q[A+1],cx=q[G]-q[A],cy=q[G+1]-q[A+1], area=bx*cy-by*cx;
      const g=(px*cy-py*cx)/area, h=(bx*py-by*px)/area, f=1-g-h, o=3*t;
      a=N[o]*f+N[o+3]*g+N[o+6]*h; b=N[o+1]*f+N[o+4]*g+N[o+7]*h; c=N[o+2]*f+N[o+5]*g+N[o+8]*h;
      const l=Math.hypot(a,b,c)||1; a/=l; b/=l; c/=l;
    }
    D[3*i]=a; D[3*i+1]=b; D[3*i+2]=c; P[3*i]=x+.3*a; P[3*i+1]=y+.3*b; P[3*i+2]=z+.3*c;
  }
  // Light from many directions, each with its own shadow: a cluster for the sun, the rest for the sky.
  const S=unit(sun), sx=unit(cross(S,[0,0,1])), sy=cross(S,sx), turn=2.399963, suns=16, skies=110;
  const dirs=[...range(suns).map(i=>{ const r=.1*Math.sqrt((i+.5)/suns); return {sun:true,d:unit(S.map((x,k)=>x+r*Math.cos(i*turn)*sx[k]+r*Math.sin(i*turn)*sy[k]))}; }),
    ...range(skies).map(i=>{ const z=1-(i+.5)/skies*.92, r=Math.sqrt(1-z*z); return {d:[r*Math.cos(i*turn),r*Math.sin(i*turn),z]}; })];
  const direct=new Float32Array(M), sky=new Float32Array(M), total=dirs.reduce((t,o)=>t+(o.sun?0:o.d[2]),0), step=.3;
  for (const {d,sun:bright} of dirs) {
    const a=Math.abs(d[2])>.999?[1,0,0]:unit(cross(d,[0,0,1])), b=cross(d,a), w=new Float64Array(3*n); let x0=Infinity,x1=-Infinity,y0=Infinity,y1=-Infinity;
    for (let i=0;i<3*n;i+=3) {
      const x=(V[i]*a[0]+V[i+1]*a[1]+V[i+2]*a[2])/step, y=(V[i]*b[0]+V[i+1]*b[1]+V[i+2]*b[2])/step;
      w[i]=x; w[i+1]=y; w[i+2]=V[i]*d[0]+V[i+1]*d[1]+V[i+2]*d[2]; if (x<x0) x0=x; if (x>x1) x1=x; if (y<y0) y0=y; if (y>y1) y1=y;
    }
    for (let i=0;i<3*n;i+=3) { w[i]-=x0; w[i+1]-=y0; }
    const w1=Math.ceil(x1-x0)+1, h1=Math.ceil(y1-y0)+1, map=new Float32Array(w1*h1).fill(-1e9), to=bright?direct:sky, part=bright?1/suns/S[2]:1/total;
    fill(w,F,w1,h1,map);
    for (let i=0,j=0;i<M;i++,j+=3) {
      const c=D[j]*d[0]+D[j+1]*d[1]+D[j+2]*d[2]; if (c<=0) continue;
      const x=P[j],y=P[j+1],z=P[j+2], u=Math.floor((x*a[0]+y*a[1]+z*a[2])/step-x0), v=Math.floor((x*b[0]+y*b[1]+z*b[2])/step-y0);
      if (u<0 || v<0 || u>=w1 || v>=h1 || map[v*w1+u]<=x*d[0]+y*d[1]+z*d[2]+.1) to[i]+=c*part;
    }
  }
  // Colour, a small bright spot of the sun and a little shine at flat angles.
  const wood=linear(table), h=unit(S.map((x,i)=>x+eye[i])), out=new Float32Array(3*width*height), rgb=new Uint8Array(3*width*height);
  for (let i=0,j=0;i<M;i++,j+=3) {
    const t=who[i], o=3*((height-1-(i/W/fine|0))*width+(i%W/fine|0)), light=.5*sky[i]+.56*direct[i]; let shine=0;
    if (t>=0) {
      const e=Math.max(0,D[j]*eye[0]+D[j+1]*eye[1]+D[j+2]*eye[2]), g=Math.max(0,D[j]*h[0]+D[j+1]*h[1]+D[j+2]*h[2]);
      shine=.45*g**120*Math.min(1,direct[i])+.16*(1-e)**4*sky[i];
    }
    for (let k=0;k<3;k++) out[o+k]+=Math.min(1,(t<0?wood[k]:C[t+k])*light+shine)/fine/fine;
  }
  for (let i=0;i<out.length;i++) rgb[i]=Math.min(255,Math.round(255*Math.min(1,out[i])**(1/2.2)/3)*3);
  return png(width,height,rgb);
}
module.exports={shot};
