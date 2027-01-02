// From a packed ball and tables of teeth to printable parts.
//
//   bites(layout,tables,i)     every bite of dial i, in its own frame
//   ballKit(layout,tables,marks,size)
//        -> {parts,pose(state),capPose(i,angle)}  parts as they print
//
// A cap is a cone that starts on a flat face of the core and ends on the sphere.
// Seen from the centre its outline is the same at every depth, so the cap is
// drawn on the plane of its core face, in mm, and swelled outwards from there.
// The core is the solid whose edges touch the balls of the packing: one flat
// face under each cap. Pins are printed lying down, for strength along the
// layers. One end locks in the core. On the other the cap snaps and turns.
"use strict";
require("../../docs/geometry.js"); require("../../docs/solid.js");
const P=globalThis.PuzzleSolid,{outline,wrap,TAU}=require("./shape.js"),{frame,dot,cross,unit}=require("./web.js");
const range=n=>Array.from({length:n},(_,i)=>i),polar=(r,a)=>[r*Math.cos(a),r*Math.sin(a)];
const around=(c,r,n)=>range(n).map(i=>{ const [x,y]=polar(r,(i+.5)*TAU/n); return [c[0]+x,c[1]+y]; });

const standard={
  radius:40,      // of the finished ball
  core:27,        // from the middle to the flat face a cap sits on
  lap:3.6,        // how deep two full dials would cross at the surface
  clearance:.3,   // gap per side between parts that slide
  slack:2,        // degrees a dial may stand off while its neighbour turns
  sides:240,      // of an outline
  step:4.5,       // between points of a domed top
  thick:5         // of a pin
};
// Bites are where table[p] shows none, turned back into the frame of the dial.
function bites(layout,tables,i,size) {
  const {lap,clearance:g}=size,half=j=>layout.sites[j].size+size.grow,step=TAU/tables[i].length,out=new Map();
  tables[i].forEach((t,p)=>layout.contacts[i].forEach(({to,angle,far},k)=>{ if (t>>k&1) return; const at=wrap(angle-p*step); out.set(at.toFixed(6)+":"+half(to).toFixed(6),{at,far,reach:half(to)+size.gap,contact:k,setting:p}); }));
  return [...out.values()];
}
// Everything a slab solid has in view from its flat side: the face and the
// hollows that open in it, without the outer walls. Hollows stay within `rim`.
function dent(mesh,z,rim) {
  const key=(a,b)=>a<b?a+","+b:b+","+a,side=new Map(); mesh.f.forEach((t,n)=>t.forEach((a,i)=>{ const k=key(a,t[(i+1)%3]); if (!side.has(k)) side.set(k,[]); side.get(k).push(n); }));
  const flat=t=>t.every(i=>Math.abs(mesh.v[i][2]-z)<1e-9),first=mesh.f.findIndex(flat),seen=new Set([first]);
  for (const n of seen) mesh.f[n].forEach((a,i,t)=>{ const b=t[(i+1)%3]; const out=[a,b].every(i=>Math.hypot(...mesh.v[i].slice(0,2))>rim); for (const m of side.get(key(a,b))) if (!out || flat(mesh.f[m])) seen.add(m); });
  return [...seen].map(n=>mesh.f[n]);
}
// Join triangles by position. Corners that should meet are up to `tol` apart.
function weld(list,tol=2e-3) {
  const v=[],f=[],grid=new Map(),w=tol*8,near=x=>{ const c=Math.floor(x/w),u=x-c*w; return u<tol?[c,c-1]:w-u<tol?[c,c+1]:[c]; };
  const key=(a,b,c)=>((a+32768)*65536+(b+32768))*65536+(c+32768);
  // One corner must always get one number, also when a closer one turns up later.
  const known=new Map(),id=p=>{ const k=p.join(); let i=known.get(k); if (i===undefined) known.set(k,i=find(p)); return i; };
  const find=p=>{
    const [X,Y,Z]=p.map(near);
    for (const x of X) for (const y of Y) for (const z of Z) for (const i of grid.get(key(x,y,z))||[]) if (Math.hypot(v[i][0]-p[0],v[i][1]-p[1],v[i][2]-p[2])<tol) return i;
    const k=key(X[0],Y[0],Z[0]); if (!grid.has(k)) grid.set(k,[]); grid.get(k).push(v.length); v.push(p); return v.length-1;
  };
  for (const t of list) { const q=t.map(id); if (q[0]!==q[1] && q[1]!==q[2] && q[2]!==q[0]) f.push(q); }
  return {v,f};
}
// The corners of the solid cut out by the planes n.x=h, face by face.
function corners(planes) {
  const pts=[],of=planes.map(()=>[]);
  for (let a=0;a<planes.length;a++) for (let b=a+1;b<planes.length;b++) for (let c=b+1;c<planes.length;c++) {
    const [n,m,k]=[planes[a],planes[b],planes[c]],d=dot(n.axis,cross(m.axis,k.axis)); if (Math.abs(d)<1e-6) continue;
    const x=cross(m.axis,k.axis).map((v,i)=>(v*n.far+cross(k.axis,n.axis)[i]*m.far+cross(n.axis,m.axis)[i]*k.far)/d);
    if (planes.some(p=>dot(p.axis,x)>p.far+1e-6)) continue;
    let id=pts.findIndex(q=>Math.hypot(...q.map((v,i)=>v-x[i]))<1e-5); if (id<0) { id=pts.length; pts.push(x); }
    for (const q of [a,b,c]) if (!of[q].includes(id)) of[q].push(id);
  }
  return of.map((list,i)=>{ const {e1,e2}=frame(planes[i].axis); return list.map(k=>({at:pts[k],xy:[dot(pts[k],e1),dot(pts[k],e2)]})).sort((a,b)=>Math.atan2(a.xy[1],a.xy[0])-Math.atan2(b.xy[1],b.xy[0])); });
}

// The pin, seen from the side. 0 is the face of the core, up is into the cap.
// Its foot is off centre, so it goes in one way and its click sits right.
const joint={bore:5.1,lip:1.6,groove:5.85,room:1.9,facet:4.9,top:9.8,foot:15.5,left:4.75,right:4.1,barb:.45};
// Round every inward corner of an outline, as far as its sides are long enough.
function fillet(loop,r) {
  const turn=(p,q,s)=>(q[0]-p[0])*(s[1]-q[1])-(q[1]-p[1])*(s[0]-q[0]),out=[];
  const ccw=loop.reduce((s,p,i)=>{ const q=loop[(i+1)%loop.length]; return s+p[0]*q[1]-p[1]*q[0]; },0)>0?1:-1;
  loop.forEach((q,i)=>{
    const p=loop[(i+loop.length-1)%loop.length],s=loop[(i+1)%loop.length];
    if (turn(p,q,s)*ccw>=-1e-9) return out.push(q);
    const a=Math.hypot(p[0]-q[0],p[1]-q[1]),b=Math.hypot(s[0]-q[0],s[1]-q[1]),u=[(p[0]-q[0])/a,(p[1]-q[1])/a],v=[(s[0]-q[0])/b,(s[1]-q[1])/b];
    const half=Math.acos(u[0]*v[0]+u[1]*v[1])/2,cut=Math.min(r/Math.tan(half),a*.45,b*.45),rr=cut*Math.tan(half),w=[u[0]+v[0],u[1]+v[1]],L=Math.hypot(...w);
    if (L<1e-6 || cut<.05) return out.push(q);
    const c=[q[0]+w[0]/L*rr/Math.sin(half),q[1]+w[1]/L*rr/Math.sin(half)],from=[q[0]+u[0]*cut,q[1]+u[1]*cut],A=Math.atan2(from[1]-c[1],from[0]-c[0]),to=[q[0]+v[0]*cut,q[1]+v[1]*cut];
    const d=wrap(Math.atan2(to[1]-c[1],to[0]-c[0])-A),n=Math.max(1,Math.ceil(Math.abs(d)/.3)); for (let k=0;k<=n;k++) out.push([c[0]+rr*Math.cos(A+d*k/n),c[1]+rr*Math.sin(A+d*k/n)]);
  });
  return out;
}
function pin(size) {
  const J=joint,c=size.clearance,hook=4.95,s=4.1,t=1.5,z=c+J.lip+.2,L=J.left,tip=z+6.9;
  const right=[[s,-.2],[s,z],[hook,z+.15],[hook,z+.9],[s,z+1.9],[s,tip-.6],[s-.6,tip],[s-t,tip],[s-t,-4.4]];
  const left=[[-(s-t),-4.4],[-(s-t),tip],[-(s-.6),tip],[-s,tip-.6],[-4.8,tip-1.6],[-4.8,tip-3.2],[-s,tip-4.2],[-s,z+1.9],[-hook,z+.9],[-hook,z+.15],[-s,z],[-s,-.2],[-L,-.85]];
  const low=[[-L,-10.6],[-L-J.barb,-11.2],[-L-J.barb,-12.2],[-L+.2,-J.foot+.9],[-L+1,-J.foot+.3],[-L+1.5,-J.foot+.3],[-L+1.5,-6.2],[J.right-1.5,-6.2],[J.right-1.5,-J.foot+.3],[J.right-1,-J.foot+.3],[J.right-.2,-J.foot+.9],[J.right+J.barb,-12.2],[J.right+J.barb,-11.2],[J.right,-10.6]];
  // Rounded roots, where a prong would break.
  const region=[fillet([...right,...left,...low],.6)];
  return P.layers([{region,z0:0,z1:size.thick}]);
}
// The hollow for it in the core, as slabs of what is left standing.
function socket(region,size) {
  const J=joint,g=.12,t=size.thick/2+g,slot=P.rect(-J.left-g,-t,J.right+g,t),wide=P.rect(-J.left-J.barb-.25,-t,J.right+J.barb+.25,t),mouth=P.rect(-5.2,-t,4.9,t);
  return P.stack([
    {region,z0:-J.foot-2,z1:-J.foot},{region:P.difference(region,slot),z0:-J.foot,z1:-13.9},
    {region:P.difference(region,wide),z0:-13.9,z1:-10.95},{region:P.difference(region,slot),z0:-10.95,z1:-1},
    {region:P.difference(region,P.union(slot,mouth)),z0:-1,z1:0}]);
}
// And in the cap, drawn once for each number of settings. Its ceiling has one
// flat side for every setting. Only the hollow is kept, the face comes later.
const hubs=new Map();
function hub(settings) {
  if (hubs.has(settings)) return hubs.get(settings);
  const J=joint,far=J.facet/Math.cos(Math.PI/settings),poly=[range(settings).map(k=>polar(far,(k+.5)*TAU/settings))],block=P.disc(0,0,J.groove+2,72);
  const bore=P.disc(0,0,J.bore,72),wide=P.disc(0,0,J.groove,72),z=J.lip+J.room,rise=(x,y)=>z+Math.max(0,J.groove-Math.hypot(x,y)),cut=P.intersection(poly,wide);
  const body=P.stack([
    {region:P.difference(block,bore),z0:0,z1:J.lip},
    {region:P.difference(block,wide),z0:J.lip,z1:J.top+2},
    {region:P.difference(wide,cut),z0:rise,z1:J.top+2},
    {region:cut,z0:J.top,z1:J.top+2}]);
  const low=t=>t.every(p=>p[2]<1e-9),hollow=dent(body,0,J.groove+1).map(t=>t.map(k=>body.v[k])).filter(t=>!low(t));
  // The mouth as the hollow has it, with the points its ceiling adds.
  const next=new Map(),name=p=>p.map(x=>x.toFixed(5)).join(); hollow.forEach(t=>t.forEach((p,i)=>{ const q=t[(i+1)%3]; if (p[2]<1e-9 && q[2]<1e-9) next.set(name(q),[p,name(p)]); }));
  const mouth=[]; for (let at=next.keys().next().value,k=0;k<next.size;k++) { const [p,to]=next.get(at); mouth.push(p.slice(0,2)); at=to; }
  const made={hollow,bore:[mouth]}; hubs.set(settings,made); return made;
}
function cap(layout,i,list,mark,settings,size,aim=layout.contacts[i][0].angle) {
  const h=size.core,al=layout.sites[i].size,M=size.sides,rim=outline({full:al+size.grow,bites:list},true,size.slack*TAU/360);
  const raw=[range(M).map(k=>polar(h*Math.tan(rim(k*TAU/M)),k*TAU/M))],region=raw.map(l=>l.filter((p,k)=>k%2===0 || Math.abs(rim(k*TAU/M)*2-rim((k-1)*TAU/M)-rim((k+1)*TAU/M))>1e-4));
  const top=R=>(x,y)=>R/Math.sqrt(1+(x*x+y*y)/h/h),slabs=[{region,rim:region,z0:h,z1:top(size.radius),c1:.9,step:size.step}];
  let creases=[];
  if (mark?.figure) {
    // The cap is a piece of a solid that can be seen whole from the middle.
    const {height,edges,turn=0}=mark.figure(h),c=Math.cos(turn),d=Math.sin(turn);
    creases=edges.map(l=>l.map(([x,y])=>[x*c+y*d,y*c-x*d]));
    slabs[0]={...slabs[0],z1:(x,y)=>height(x*c-y*d,x*d+y*c),step:0};
  }
  const shell=P.stack(slabs,{creases}),flat=t=>t.every(k=>Math.abs(shell.v[k][2]-h)<1e-6),up=shell.f.filter(t=>!flat(t)),next=new Map();
  up.forEach(t=>t.forEach((a,k)=>{ const b=t[(k+1)%3]; if (Math.abs(shell.v[a][2]-h)<1e-6 && Math.abs(shell.v[b][2]-h)<1e-6) next.set(a,b); }));
  const loop=[next.keys().next().value]; while (next.get(loop.at(-1))!==loop[0]) loop.push(next.get(loop.at(-1)));
  const foot=[loop.map(k=>shell.v[k].slice(0,2))],click=aim+Math.PI;
  const {hollow,bore}=hub(settings),c=Math.cos(click),d=Math.sin(click),face=P.layers([{region:P.difference(foot,P.transform(bore,{rotate:click})),z0:0,z1:1}]);
  const tris=[...up.map(t=>t.map(k=>{ const [x,y,w]=shell.v[k]; return [x*w/h,y*w/h,w-h]; })),
    ...face.f.filter(t=>t.every(k=>face.v[k][2]<1e-9)).map(t=>t.map(k=>face.v[k])),
    ...hollow.map(t=>t.map(([x,y,z])=>[x*c-y*d,x*d+y*c,z]))];
  return {mesh:weld(tris),region,rim,click};
}
const turnTo=n=>{ const {e1,e2}=frame(n); return [e1[0],e2[0],n[0],e1[1],e2[1],n[1],e1[2],e2[2],n[2]]; };
const apply=(m,p)=>[0,1,2].map(i=>m[3*i]*p[0]+m[3*i+1]*p[1]+m[3*i+2]*p[2]);
const times=(a,b)=>range(9).map(k=>{ const i=Math.floor(k/3),j=k%3; return a[3*i]*b[j]+a[3*i+1]*b[3+j]+a[3*i+2]*b[6+j]; });
const back=m=>[m[0],m[3],m[6],m[1],m[4],m[7],m[2],m[5],m[8]];
const about=(n,a)=>{ const c=Math.cos(a),s=Math.sin(a),k=1-c,[x,y,z]=n; return [c+x*x*k,x*y*k-z*s,x*z*k+y*s,y*x*k+z*s,c+y*y*k,y*z*k-x*s,z*x*k-y*s,z*y*k+x*s,c+z*z*k]; };

// Packed circles of different sizes sit at different depths: the face of a
// circle of angular size a is cos a from the middle of a ball that touches
// every edge. `core` is the depth of the deepest face.
// The core prints on one of its faces. A socket that runs in level would have a
// flat roof, so each pin points at the neighbour that puts its socket on a corner.
function core(layout,size) {
  const low=layout.sites.reduce((b,s,i)=>s.axis[2]<layout.sites[b].axis[2]?i:b,0),{e1:lx,e2:ly}=frame(layout.sites[low].axis),down=[...ly,...lx,...layout.sites[low].axis.map(x=>-x)];
  const aim=layout.sites.map((s,i)=>{
    const {e1,e2}=frame(s.axis),z=v=>Math.abs(apply(down,v)[2]),roof=a=>Math.max(z(e1.map((x,k)=>x*Math.cos(a)+e2[k]*Math.sin(a))),z(e1.map((x,k)=>-x*Math.sin(a)+e2[k]*Math.cos(a))));
    const best=list=>list.reduce((b,a)=>roof(a)<roof(b)-1e-6?a:b),near=best(layout.contacts[i].map(c=>c.angle));
    return roof(near)<Math.sin(46*TAU/360)?near:best(range(72).map(k=>k*TAU/72));
  });
  const all=layout.sites,least=Math.min(...all.map(s=>Math.cos(s.size))),far=all.map(s=>size.core*Math.cos(s.size)/least);
  const planes=all.map((s,i)=>({axis:s.axis,far:far[i]-size.clearance})),tris=[];
  corners(planes).forEach((list,i)=>{
    const m=turnTo(planes[i].axis),loop=[list.map(c=>c.xy)],click=aim[i]+Math.PI;
    const spun=P.transform(loop,{rotate:-click-Math.PI}),body=socket(spun,size);
    const c=Math.cos(click+Math.PI),s=Math.sin(click+Math.PI);
    for (const t of dent(body,0,7)) tris.push(t.map(k=>{ const [x,y,z]=body.v[k]; return apply(m,[x*c-y*s,x*s+y*c,planes[i].far+z]); }));
  });
  return {mesh:weld(tris,4e-3),far,aim,down};
}
// Everything for one ball: parts lying the way they print, and where each one
// goes when dial i stands at setting s[i]. marks[i] is
// {figure(h)} giving {height,edges,turn}, what that cap carries, see picture.js.
function ballKit(layout,tables,marks,options={}) {
  const size={...standard,...options}; size.grow=size.lap/2/size.radius; size.gap=size.clearance/size.core;
  const G=globalThis.PuzzleGeometry,L=globalThis.PuzzleLab,body=core(layout,size),n=layout.sites.length,parts=[],poses={};
  const add=(name,mesh,color)=>{ const {lo,size:s}=G.bounds(mesh.v); parts.push(G.part(name,mesh,color,lo.map((x,i)=>x+s[i]/2))); };
  add("Core",{v:body.mesh.v.map(p=>apply(body.down,p)),f:body.mesh.f},L.dark); poses.Core={matrix:back(body.down),t:[0,0,0]};
  const rod=pin(size),turned=[],base=layout.sites.map((s,i)=>s.axis.map(x=>x*body.far[i]));
  layout.sites.forEach((s,i)=>{
    const face=turnTo(s.axis),a=body.aim[i],c=Math.cos(a),d=Math.sin(a);
    add("Cap "+(i+1),cap(layout,i,bites(layout,tables,i,size),marks?.[i],tables[i].length,{...size,core:body.far[i]},a).mesh,L.colors[0]); turned[i]=face;
    add("Pin "+(i+1),rod,L.dark);
    // Pin x points where the core aims it, its y runs out of the ball.
    const m=times(face,[c,0,d,d,0,-c,0,1,0]),shift=apply(m,[0,0,-size.thick/2]); poses["Pin "+(i+1)]={matrix:m,t:base[i].map((x,k)=>x+shift[k])};
  });
  const capPose=(i,angle)=>{ const c=Math.cos(angle),d=Math.sin(angle); return {matrix:times(turned[i],[c,-d,0,d,c,0,0,0,1]),t:base[i]}; };
  const pose=state=>{ const o={...poses}; for (let i=0;i<n;i++) o["Cap "+(i+1)]=capPose(i,state[i]*TAU/tables[i].length); return o; };
  // The finished ball may stand another way up than the packing was drawn.
  const up=size.turn,stand=p=>up?{matrix:times(up,p.matrix),t:apply(up,p.t)}:p;
  return {parts,pose:s=>Object.fromEntries(Object.entries(pose(s)).map(([k,p])=>[k,stand(p)])),capPose:(i,a)=>stand(capPose(i,a)),axes:layout.sites.map(s=>up?apply(up,s.axis):s.axis),size};
}
module.exports={ballKit,standard,joint,bites,cap,core,pin,corners,weld,turnTo,apply,times,back,about};
