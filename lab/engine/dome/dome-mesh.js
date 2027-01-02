// Printed parts for DOME, in mm: a round base with seven hubs, seven posts and
// seven spring clips. Posts stand on the plate as they print, clips lie down.
//
// A clip is a wide U. Its bar sits in a pocket under the base and cannot turn.
// Its two arms reach up through the hub into the post, hook over a ledge there,
// and press on six flat walls. So the clip holds the post down and clicks it.
(() => {
  "use strict";
  if (!globalThis.PuzzleSolid && typeof require==="function") require("../../../docs/solid.js");
  const {disc,rect,union,difference,intersection,transform,offset,stroke,stack,distance}=PuzzleSolid;
  const deg=Math.PI/180, cos30=Math.cos(30*deg), range=n=>Array.from({length:n},(_,i)=>i);
  const polar=(r,a)=>[r*Math.cos(a*deg),r*Math.sin(a*deg)];
  // Heights from the table up. The base plate is 6 thick, posts stand on it.
  const base={plate:6,pocket:3.8,hub:12,margin:2.6};
  const clip={wide:8,bar:28.4,thick:3.4,arm:3.4,nose:11,hook:1.35,foot:3.3};
  const round=1;                       // radius of a sharp corner

  // Every size follows from the pitch of the posts and the gap per side.
  function sizes({pitch,clearance:c}) {
    const flat=pitch/2-c-.1, run=c+.25, sharp=flat/cos30-round*(1/cos30-1);
    return {pitch,c,flat,run,sharp,blunt:pitch-flat-run,scoop:sharp+run,
      hub:14.4,bore:14.4+Math.max(.15,c-.1),dome:2.05*pitch,top:50*pitch/44,
      chamber:clip.nose+.1,hole:clip.nose+.1-clip.hook};
  }
  const hexagon=(r,turn=0)=>[range(6).map(k=>polar(r/cos30,60*k+30+turn))];
  // Seen from above in the dome pose. Side k faces 60k degrees and corner k sits
  // between sides k and k+1. corners and flats are bit masks.
  function outline(corners,flats,s) {
    const wedge=k=>[[[0,0],polar(40,60*k),polar(50,60*k+30),polar(40,60*k+60)]];
    const sharp=range(6).filter(k=>corners>>k&1).map(wedge);
    let r=intersection(hexagon(s.flat),sharp.length?union(disc(0,0,s.blunt,90),...sharp):disc(0,0,s.blunt,90));
    const bites=range(6).filter(k=>!(flats>>k&1)).map(k=>disc(...polar(s.pitch,60*k),s.scoop,120));
    if (bites.length) r=difference(r,...bites);
    return offset(offset(r,-round,16),round,16).map(l=>tidy(l,.08));
  }
  // Leave out points that crowd each other, so no needle triangles appear.
  const tidy=(l,eps)=>{ const out=[]; for (const p of l) if (!out.length || Math.hypot(p[0]-out.at(-1)[0],p[1]-out.at(-1)[1])>eps) out.push(p); while (Math.hypot(out[0][0]-out.at(-1)[0],out[0][1]-out.at(-1)[1])<=eps) out.pop(); return out; };
  // The same outline moved inward. Its corners are rounder than d, so points keep apart.
  const inset=(l,d)=>l.map((p,i)=>{
    const a=l[(i+l.length-1)%l.length],b=l[(i+1)%l.length],u=[p[0]-a[0],p[1]-a[1]],v=[b[0]-p[0],b[1]-p[1]],m=Math.hypot(...u),n=Math.hypot(...v);
    const x=-(u[1]/m+v[1]/n),y=u[0]/m+v[0]/n,q=(x*x+y*y)/2; return [p[0]+d*x/q,p[1]+d*y/q];
  });
  const ring=(r,n=72)=>{ const l=disc(0,0,r,n)[0]; return [...l,l[0]]; }, closed=l=>[...l,l[0]];
  // Height of the finished hill above the base plate.
  const hill=(s,x,y)=>s.top-s.dome+Math.sqrt(Math.max(0,s.dome**2-x*x-y*y));

  // A number sunk in the foot of each post and in the base under it. They meet in
  // the dome pose. The centre has a dot. Seen from below the number reads right.
  const digits=[null,[[[-.9,1.2],[.2,2.1],[.2,-2.1]]],[[[-1.4,2.1],[1.4,2.1],[1.4,0],[-1.4,0],[-1.4,-2.1],[1.4,-2.1]]],
    [[[-1.4,2.1],[1.4,2.1],[1.4,-2.1],[-1.4,-2.1]],[[-.8,0],[1.4,0]]],[[[-1.4,2.1],[-1.4,0],[1.4,0]],[[1.4,2.1],[1.4,-2.1]]],
    [[[1.4,2.1],[-1.4,2.1],[-1.4,0],[1.4,0],[1.4,-2.1],[-1.4,-2.1]]],[[[1.4,2.1],[-1.4,2.1],[-1.4,-2.1],[1.4,-2.1],[1.4,0],[-1.4,0]]]];
  const deepMark=.8;
  function mark(k,mirror) {
    const a=k?60*(k-1)+210:30, [dx,dy]=polar(18.1,a);
    const shape=k?stroke(digits[k].map(l=>l.map(([x,y])=>[mirror?-x:x,y])),1,12):disc(0,0,1.4,24);
    return transform(shape,{rotate:(a-90)*deg,dx,dy});
  }

  // One post in its own frame, standing at angle 60(k-1) from the centre.
  function post(k,layout,s) {
    const o=outline(layout.corners[k],layout.flats[k],s), a=60*(k-1), [cx,cy]=k?polar(s.pitch,a):[0,0];
    const edge=distance(o), high=.9, low=.5, fall=(x,y,c)=>{ const d=edge(x,y); return d>c-.02?0:c-d; };
    const top=(x,y)=>hill(s,x+cx,y+cy)-fall(x,y,high);
    const bore=disc(0,0,s.bore,72), chamber=hexagon(s.chamber), hole=hexagon(s.hole);
    const rb=base.hub+.5, ledge=rb+s.bore-s.hole+1.5;          // above the post's foot
    const cone=(x,y)=>rb+Math.max(0,s.bore-Math.hypot(x,y));
    const roofAt=ledge+4.6, far=s.chamber/cos30, roof=(x,y)=>roofAt+Math.min(far-5,far-Math.hypot(x,y));
    const dips=k?[]:dial.dips, sign=mark(k,true), solid=difference(o,sign,...dips), step=2.2;
    const mesh=stack([
      {region:difference(solid,bore),z0:(x,y)=>fall(x,y,low),z1:top,step},
      {region:sign,z0:deepMark,z1:top,step},
      {region:difference(bore,chamber),z0:cone,z1:k?top:dial.floor(s),step},
      {region:difference(chamber,hole),z0:cone,z1:ledge,step},
      {region:chamber,z0:roof,z1:k?top:dial.floor(s),step},
      ...(k?[]:[{region:dial.bar,z0:base.hub+22,z1:top,step},{region:difference(union(...dips),bore),z0:(x,y)=>fall(x,y,low),z1:dial.floor(s),step}])
    ],{creases:[...o.flatMap(l=>[closed(inset(l,high)),closed(inset(l,low))]),ring(5,36),...(k?[]:[ring(dial.foot,72)])]});
    return {mesh,top};
  }
  // A dial sunk in the summit: two finger dips with a bar between them.
  const dial=(()=>{
    const R=16, half=3.5, deep=8.5, lean=1.8, foot=R-deep/lean, disk=disc(0,0,R,72);
    const dips=[1,-1].map(m=>intersection(disk,rect(-R-1,m>0?half:-R-1,R+1,m>0?R+1:-half)));
    return {foot,dips,bar:intersection(disk,rect(-R-1,-half,R+1,half)),floor:s=>(x,y)=>hill(s,x,y)-Math.min(deep,lean*(R-Math.hypot(x,y)))};
  })();
  function plate(layout,s) {
    const spots=range(7).map(k=>k?polar(s.pitch,60*(k-1)):[0,0]), R=s.pitch+s.sharp+base.margin;
    const slot=([x,y])=>rect(x-clip.nose-.35,y-clip.wide/2-.35,x+clip.nose+.35,y+clip.wide/2+.35);
    const pocket=([x,y])=>rect(x-clip.bar/2-.3,y-clip.wide/2-.35,x+clip.bar/2+.3,y+clip.wide/2+.35);
    const edge=difference(disc(0,0,R,144),disc(R+.6,0,2.4,24)), signs=spots.map(([dx,dy],k)=>transform(mark(k),{dx,dy})), slots=spots.map(slot), hubs=union(...spots.map(([x,y])=>disc(x,y,s.hub,72)));
    const rim=(c,x,y)=>Math.max(0,c-(R-Math.hypot(x,y))), near=(x,y)=>Math.min(...spots.map(([u,v])=>Math.hypot(x-u,y-v)));
    const top=base.plate+base.hub, ease=(x,y)=>Math.max(0,1-(s.hub-near(x,y)));
    const around=(r,[x,y])=>ring(r,72).map(([u,v])=>[u+x,v+y]);
    return stack([
      {region:difference(edge,...spots.map(pocket)),z0:(x,y)=>rim(.8,x,y),z1:base.pocket},
      {region:difference(edge,...slots,...signs),z0:base.pocket,z1:(x,y)=>base.plate-rim(1.2,x,y)},
      {region:union(...signs),z0:base.pocket,z1:base.plate-deepMark},
      {region:difference(hubs,...slots),z0:base.plate-1,z1:(x,y)=>top-ease(x,y)}
    ],{creases:[ring(R-.8,144),ring(R-1.2,144),...spots.map(q=>around(s.hub-1,q))]});
  }
  // Lying down, bar at the bottom end of y.
  function clipMesh(s) {
    const {bar,thick,arm,nose,hook,foot,wide}=clip, out=nose-hook-1.05, low=.4;
    const ledge=base.plate+base.hub+.5+s.bore-s.hole+1.5+.3, tip=ledge+7;
    const half=[[0,low],[bar/2,low],[bar/2,low+foot],[out,low+foot],[out,ledge],[nose,ledge],[nose,ledge+3],[out-.6,tip],[out-arm+.6,tip],[out-arm,tip-1],[out-arm,low+thick+1.2],[out-arm-1.6,low+thick],[0,low+thick]];
    const shape=[[...half,...half.slice(1,-1).toReversed().map(([x,y])=>[-x,y])]];
    return {mesh:stack([{region:shape,z0:0,z1:wide,c0:.4,c1:.4}]),low,tip};
  }
  const names=["Centre","Post 1","Post 2","Post 3","Post 4","Post 5","Post 6"];
  function parts(layout,p) {
    const s=sizes(p), {part,bounds}=PuzzleGeometry, {colors,dark}=PuzzleLab, list=[];
    const put=(name,mesh,color,[x,y],z)=>{ const {lo,size}=bounds(mesh.v); return part(name,mesh,color,[x+lo[0]+size[0]/2,y+lo[1]+size[1]/2,z+lo[2]+size[2]/2]); };
    list.push(put("Base",plate(layout,s),dark,[0,0],0));
    const tint=[colors[0],colors[1],colors[2],colors[1],colors[2],colors[1],colors[2]];
    for (const k of range(7)) list.push(put(names[k],post(k,layout,s).mesh,tint[k],spot(s,k),base.plate));
    for (const k of range(7)) { const c=clipMesh(s), {size}=bounds(c.mesh.v); list.push({...part("Clip "+(k+1),c.mesh,colors[3],[...spot(s,k),(c.low+c.tip)/2]),shape:"clip",tall:size}); }
    return list;
  }
  const spot=(s,k)=>k?polar(s.pitch,60*(k-1)):[0,0];
  globalThis.DomeMesh={parts,sizes,outline,hill,spot,names,base,clip,polar,post,plate,clipMesh,hexagon};
})();
