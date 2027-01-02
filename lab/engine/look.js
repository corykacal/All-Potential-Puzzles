// A quick picture of parts, drawn in plain Node in about a second.
//
//   node lab/engine/look.js FOLDER [seed] [options]
//     --level N --size N --set name=value   which puzzle
//     --view iso|top|low|back|under         camera (default iso). Or --tilt D --yaw D
//     --poses start,mid,win                 named poses of the rig, side by side
//     --film 6       that many steps of the walkthrough, evenly spread
//     --plate 1      parts in print pose instead
//     --explode X    pull parts apart, 0.5 is plenty
//     --hide A,B*    leave parts out (* matches the rest of a name)
//     --one 1        one colour, for a cold look at the shapes alone
//     --out FILE     default is FOLDER/look.png
//
// For the finished house-style picture use classics/lib/render.js (Blender).
// From code: picture([{parts,poses}],{tilt,yaw,one,width}) returns PNG bytes.
"use strict";
const fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib");
const {load,rigOf}=require("./load.js");

function crc(buf) {
  let c=~0;
  for (const b of buf) { c^=b; for (let k=0;k<8;k++) c=c>>>1^(c&1?0xedb88320:0); }
  return ~c>>>0;
}
function png(w,h,rgb) {
  const raw=Buffer.alloc(h*(3*w+1));
  for (let y=0;y<h;y++) Buffer.from(rgb.buffer,rgb.byteOffset+3*w*y,3*w).copy(raw,y*(3*w+1)+1);
  const chunk=(type,data)=>{
    const t=Buffer.concat([Buffer.from(type),data]),o=Buffer.alloc(8+data.length+4);
    o.writeUInt32BE(data.length,0); t.copy(o,4); o.writeUInt32BE(crc(t),8+data.length); return o;
  };
  const head=Buffer.alloc(13); head.writeUInt32BE(w,0); head.writeUInt32BE(h,4); head[8]=8; head[9]=2;
  return Buffer.concat([Buffer.from([137,80,78,71,13,10,26,10]),chunk("IHDR",head),
    chunk("IDAT",zlib.deflateSync(raw,{level:6})),chunk("IEND",Buffer.alloc(0))]);
}
const views={iso:[38,-28],top:[90,0],low:[14,-28],back:[38,152],under:[-50,-28],front:[0,0]};
// Engine colours as the website shows them.
const paints={"#eeaa3d":"#f2b62b","#528fb5":"#2f78c4","#2a9b8c":"#2aa08a","#dd7152":"#d8432f",
  "#8678b7":"#7a5fb5","#82b268":"#5da845","#3b6c91":"#44708f","#cf758c":"#d9709a","#394e61":"#43576b"};
const hex=c=>[1,3,5].map(i=>parseInt(c.slice(i,i+2),16)/255);

// One frame: orthographic z-buffer, two lamps, soft contact shade, drawn edges.
function frame(solids,{tilt,yaw,width,height,scale,centre,one}) {
  const n=2,W=width*n,H=height*n,depth=new Float32Array(W*H).fill(-Infinity),id=new Int32Array(W*H).fill(-1);
  const N=new Float32Array(3*W*H),a=yaw*Math.PI/180,b=tilt*Math.PI/180;
  const ca=Math.cos(a),sa=Math.sin(a),sb=Math.sin(b),cb=Math.cos(b);
  const view=([x,y,z])=>{
    x-=centre[0]; y-=centre[1]; z-=centre[2];
    const u=x*ca-y*sa,v=x*sa+y*ca;
    return [u,v*sb+z*cb,-v*cb+z*sb]; // right, up, toward the eye
  };
  solids.forEach((p,k)=>{
    const q=p.v.map(view),s=scale*n;
    for (const t of p.f) {
      const [A,B,C]=t.map(i=>q[i]);
      const nx=(B[1]-A[1])*(C[2]-A[2])-(B[2]-A[2])*(C[1]-A[1]),ny=(B[2]-A[2])*(C[0]-A[0])-(B[0]-A[0])*(C[2]-A[2]),
        nz=(B[0]-A[0])*(C[1]-A[1])-(B[1]-A[1])*(C[0]-A[0]);
      if (nz<=1e-12) continue;
      const len=Math.hypot(nx,ny,nz),P=[A,B,C].map(([x,y])=>[W/2+x*s,H/2-y*s]);
      const x0=Math.max(0,Math.floor(Math.min(P[0][0],P[1][0],P[2][0]))),x1=Math.min(W-1,Math.ceil(Math.max(P[0][0],P[1][0],P[2][0])));
      const y0=Math.max(0,Math.floor(Math.min(P[0][1],P[1][1],P[2][1]))),y1=Math.min(H-1,Math.ceil(Math.max(P[0][1],P[1][1],P[2][1])));
      const gx=-nx/nz/s,gy=ny/nz/s; // Slope of depth across the picture
      const e=(p,q,x,y)=>(q[0]-p[0])*(y-p[1])-(q[1]-p[1])*(x-p[0]);
      for (let y=y0;y<=y1;y++) for (let x=x0;x<=x1;x++) {
        const X=x+.5,Y=y+.5;
        if (e(P[0],P[1],X,Y)>1e-9 || e(P[1],P[2],X,Y)>1e-9 || e(P[2],P[0],X,Y)>1e-9) continue;
        const d=A[2]+(X-P[0][0])*gx+(Y-P[0][1])*gy,i=y*W+x;
        if (d>depth[i]) { depth[i]=d; id[i]=k; N[3*i]=nx/len; N[3*i+1]=ny/len; N[3*i+2]=nz/len; }
      }
    }
  });
  const out=new Float32Array(3*width*height),back=[.93,.945,.955],r=Math.max(2,Math.round(1.6*scale*n));
  const lamp=[-.45,.72,.53],fill=[.7,.1,.7],dirs=Array.from({length:12},(_,i)=>[Math.cos(i*Math.PI/6),Math.sin(i*Math.PI/6)]);
  const px=1/(scale*n);
  for (let y=0;y<H;y++) for (let x=0;x<W;x++) {
    const i=y*W+x,o=3*(Math.floor(y/n)*width+Math.floor(x/n)); let c=back;
    if (id[i]>=0) {
      const k=3*i,l=Math.max(0,N[k]*lamp[0]+N[k+1]*lamp[1]+N[k+2]*lamp[2]),m=Math.max(0,N[k]*fill[0]+N[k+1]*fill[1]+N[k+2]*fill[2]);
      let shade=.34+.62*l+.16*m,dark=0,edge=0;
      for (const [u,v] of dirs) for (const f of [1,2.2]) {
        const X=Math.round(x+u*r*f),Y=Math.round(y+v*r*f);
        if (X<0||Y<0||X>=W||Y>=H) continue;
        const d=depth[Y*W+X]-depth[i]-(-N[k]*(X-x)+N[k+1]*(Y-y))/Math.max(.2,N[k+2])*px;
        if (d>.25) dark+=Math.min(1,d/3)*Math.max(0,1-d/40);
      }
      shade*=1-.42*Math.min(1,dark/12);
      for (const [u,v] of [[1,0],[0,1],[-1,0],[0,-1]]) {
        const X=x+u,Y=y+v; if (X<0||Y<0||X>=W||Y>=H) continue;
        const j=Y*W+X;
        if (id[j]!==id[i]) { if (!(depth[j]>depth[i])) edge=Math.max(edge,.55); }
        else if (Math.abs(depth[j]-depth[i])>4*px+6*px*(1/Math.max(.12,N[k+2])-1)) edge=Math.max(edge,.5);
        else if (N[3*j]*N[k]+N[3*j+1]*N[k+1]+N[3*j+2]*N[k+2]<.86) edge=Math.max(edge,.3);
      }
      const col=one?[.85,.72,.5]:hex(paints[solids[id[i]].color]||solids[id[i]].color||"#528fb5");
      c=col.map(q=>Math.min(1,q*shade)*(1-edge));
    }
    for (let q=0;q<3;q++) out[o+q]+=c[q]/(n*n);
  }
  return out;
}
// frames: [{parts}] of posed {name,color,v,f}. All frames share one scale.
function picture(frames,{tilt=38,yaw=-28,one=false,width=560,height,gap=8}={}) {
  const a=yaw*Math.PI/180,b=tilt*Math.PI/180;
  let lo=[Infinity,Infinity],hi=[-Infinity,-Infinity],bl=[Infinity,Infinity,Infinity],bh=[-Infinity,-Infinity,-Infinity];
  const centre=[0,0,0];
  for (const {parts} of frames) for (const p of parts) for (const q of p.v) for (let i=0;i<3;i++) { bl[i]=Math.min(bl[i],q[i]); bh[i]=Math.max(bh[i],q[i]); }
  for (let i=0;i<3;i++) centre[i]=(bl[i]+bh[i])/2;
  for (const {parts} of frames) for (const p of parts) for (const q of p.v) {
    const x=q[0]-centre[0],y=q[1]-centre[1],z=q[2]-centre[2],u=x*Math.cos(a)-y*Math.sin(a),v=(x*Math.sin(a)+y*Math.cos(a))*Math.sin(b)+z*Math.cos(b);
    lo=[Math.min(lo[0],u),Math.min(lo[1],v)]; hi=[Math.max(hi[0],u),Math.max(hi[1],v)];
  }
  const ex=2*Math.max(-lo[0],hi[0]),ey=2*Math.max(-lo[1],hi[1]);
  height||=Math.round(Math.min(1.3*width,Math.max(.45*width,width*ey/ex)));
  const scale=.93*Math.min(width/ex,height/ey),tiles=frames.map(({parts})=>frame(parts,{tilt,yaw,width,height,scale,centre,one}));
  const across=Math.min(frames.length,frames.length>4?3:frames.length),down=Math.ceil(frames.length/across);
  const W=across*width+(across-1)*gap,H=down*height+(down-1)*gap,rgb=new Uint8Array(3*W*H).fill(255);
  tiles.forEach((t,k)=>{
    const ox=(k%across)*(width+gap),oy=Math.floor(k/across)*(height+gap);
    for (let y=0;y<height;y++) for (let x=0;x<width;x++) for (let q=0;q<3;q++)
      rgb[3*((oy+y)*W+ox+x)+q]=Math.round(255*Math.min(1,t[3*(y*width+x)+q])**(1/1.05));
  });
  return png(W,H,rgb);
}
function move(p,pose) { // p is {v,f,...} in world coordinates, pose as in check.js
  if (!pose) return p;
  const {m,t}=require("./load.js").motion(pose);
  return {...p,v:p.v.map(([x,y,z])=>[m[0]*x+m[1]*y+m[2]*z+t[0],m[3]*x+m[4]*y+m[5]*z+t[1],m[6]*x+m[7]*y+m[8]*z+t[2]])};
}
module.exports={picture,png,move,views};

if (require.main===module) {
  const {folder,seed,level,size,set,opt}=require("./load.js").arguments(process.argv.slice(2));
  const {id,result}=load(folder,{seed,level,size,set});
  const hide=(opt.hide||"").split(",").filter(Boolean);
  const gone=n=>hide.some(h=>h.endsWith("*")?n.startsWith(h.slice(0,-1)):n===h);
  const spread=+(opt.explode||0);
  let frames;
  if (+opt.plate) frames=[{parts:result.plate}];
  else if (+opt.film) {
    const w=result.walkthrough,n=Math.min(+opt.film,w.length);
    frames=Array.from({length:n},(_,i)=>({parts:w[Math.round(i*(w.length-1)/Math.max(1,n-1))].parts.filter(p=>!gone(p.name)).map(PuzzleCheck.world)}));
  }
  else {
    const rig=rigOf(result),base=result.parts.filter(p=>!gone(p.name)).map(p=>spread?PuzzleGeometry.assemble(p,spread):PuzzleCheck.world(p));
    const names=opt.poses?opt.poses.split(","):[null];
    frames=names.map(n=>{
      // Without named poses, play the stored solution for the win.
      if (n && !rig?.show?.[n] && rig && (n==="start" || n==="win")) {
        let s=rig.start; if (n==="win") for (const id of rig.solution) s=rig.moves(s).find(m=>m.id===id).to;
        const pose=rig.pose(s)||{}; return {parts:base.filter(p=>pose[p.name]!==false).map(p=>move(p,pose[p.name]))};
      }
      if (n && !rig?.show?.[n]) throw Error("The rig shows no pose named "+n+". It has "+Object.keys(rig?.show||{}).join(", "));
      const pose=n?rig.show[n]:rig?rig.pose(rig.start):{};
      return {parts:base.filter(p=>pose[p.name]!==false).map(p=>move(p,pose[p.name]))};
    });
  }
  const [tilt,yaw]=views[opt.view||"iso"]||(()=>{ throw Error("Unknown view "+opt.view); })();
  const out=opt.out||path.join(folder,"look.png");
  fs.writeFileSync(out,picture(frames,{tilt:+(opt.tilt??tilt),yaw:+(opt.yaw??yaw),one:!!+(opt.one||0),width:+(opt.width||(frames.length>1?480:760))}));
  console.log(out);
}
