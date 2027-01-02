// Draws a tilt cube as a player meets it and solved, with one camera and scale.
// The clear lids are blended over the picture of the other parts.
//
//   node classics/tiltcube/pictures.js [length] [seed] [folder]
//
// writes start.png, win.png and look.png, the two side by side. Without
// arguments it draws the stored cube, which the generator gives for length 8
// and seed 10 and which ends standing the way it started.
"use strict";
const fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib");
for (const f of ["geometry","core","solid"]) require("../../docs/"+f+".js");
const M=require("./tiltcube-mesh.js");
require("./tiltcube.js");
const {picture,png}=require("../../lab/engine/look.js"), T=PuzzleLab.engines.tiltcube;
const [length=0,seed=10,folder=__dirname]=process.argv.slice(2);
const stored={mazes:["1302332220101110","3330221220221100","3312201222221010"].map(s=>[...s].map(Number)),homes:[6,10,9],end:4};
function chosen() {
  if (!+length) return stored;
  const q=T.design(+length,+seed);
  let s=T.start(); for (const m of q.path) s=T.move(q.mazes,s,m);
  return {...q,end:s.side};
}
const cube=chosen(), parts=M.parts(cube,{gap:.2});
// The raw pixels of a picture that look.js made. It never filters a row.
function pixels(file) {
  const w=file.readUInt32BE(16),h=file.readUInt32BE(20),data=[];
  for (let i=8;i<file.length;) { const n=file.readUInt32BE(i); if (file.toString("latin1",i+4,i+8)==="IDAT") data.push(file.subarray(i+8,i+8+n)); i+=n+12; }
  const raw=zlib.inflateSync(Buffer.concat(data)),rgb=new Uint8Array(3*w*h);
  for (let y=0;y<h;y++) rgb.set(raw.subarray(y*(3*w+1)+1,(y+1)*(3*w+1)),3*w*y);
  return {w,h,rgb};
}
const bare=p=>({name:p.name,color:p.color,v:p.v,f:[]});      // keeps the frame the same
const glare=M.glare();
// Mix a second picture, which shows only the clear things, over the first.
function veil(under,over,share) {
  const q=over.rgb,o=under.rgb,paper=q.slice(0,3);
  for (let i=0;i<o.length;i+=3) {
    const d=Math.abs(q[i]-paper[0])+Math.abs(q[i+1]-paper[1])+Math.abs(q[i+2]-paper[2]);
    if (d>2 && o[i]!==255) for (let k=0;k<3;k++) o[i+k]=Math.round((1-share)*o[i+k]+share*Math.max(200,q[i+k]));
  }
}
function shot(states,width) {
  const view={tilt:33,yaw:-135,width}, lists=states.map(s=>M.place(parts,s));
  const under=pixels(picture(lists.map(l=>({parts:l.map(p=>p.clear?bare(p):p)})),view));
  const only=(list,extra)=>pixels(picture(lists.map(l=>({parts:[...l.map(p=>list(p)?p:bare(p)),...extra]})),view));
  veil(under,only(p=>p.clear,[]),.07);
  veil(under,only(()=>false,glare),.16);
  return png(under.w,under.h,under.rgb);
}
const start=T.start(), win={side:cube.end,balls:cube.homes};
fs.writeFileSync(path.join(folder,"start.png"),shot([start],900));
fs.writeFileSync(path.join(folder,"win.png"),shot([win],900));
fs.writeFileSync(path.join(folder,"look.png"),shot([start,win],760));
