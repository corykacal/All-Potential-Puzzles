// Solid parts of Landslide in millimetres: a tray with low posts at the corners of the
// cells, bars and a coin that ride between the posts on a keel, and a flat lid.
// Still missing: grooves that hold the lid, a print check.
(() => {
  "use strict";
  const G=PuzzleGeometry,S=PuzzleSolid,range=n=>Array.from({length:n},(_,i)=>i);
  // Heights in the closed box. The slot is higher than the coin and lower than a bar.
  const Z={floor:2,post:4,body:4.3,coin:7,slot:7.6,bar:10,lid:10.5,top:12},post=3,wall=4;
  const round=(x0,y0,x1,y1,r)=>S.offset(S.rect(x0+r,y0+r,x1-r,y1-r),r,24);
  const box=(w,h,r)=>round(-w/2,-h/2,w/2,h/2,r);
  const star=(x,y,r)=>[range(10).map(i=>{ const a=Math.PI*(i/5+.5),q=i%2?r*.43:r; return [x+q*Math.cos(a),y+q*Math.sin(a)]; })];

  function sizes({w,h,slot},P,c) {
    const X=w*P/2,Y=h*P/2,door=Y-(slot+.5)*P;
    return {P,c,w,h,X,Y,door,cup:X+wall+P/2+1,body:P-2*c-.1,keel:P-post-2*c,at:(x,y)=>[(x+.5)*P-X,Y-(y+.5)*P]};
  }

  const shell=d=>round(-d.X-wall,-d.Y-wall,d.X+wall,d.Y+wall,4);
  function tray(d) {
    const {P,X,Y,w,h,door}=d,g=P/2+.2,k=(P-post)/2,out=shell(d),past=X+wall+1;
    const posts=range((w-1)*(h-1)).map(i=>{ const x=(i%(w-1)+1)*P-X,y=(Math.floor(i/(w-1))+1)*P-Y; return round(x-post/2,y-post/2,x+post/2,y+post/2,.7); });
    const edge=S.rect(-X+post/2,-Y+post/2,X-post/2,Y-post/2),inside=S.rect(-X,-Y,X,Y),lid=S.rect(-X-1.6,-Y-1.6,X+1.6,Y+1.6);
    return S.layers([{region:out,z0:0,z1:Z.floor},
      {region:S.union(S.difference(out,edge,S.rect(X-post,door-k,past,door+k)),...posts),z0:Z.floor,z1:Z.post},
      {region:S.difference(out,inside,S.rect(X-post,door-g,past,door+g)),z0:Z.post,z1:Z.slot},
      {region:S.difference(out,inside),z0:Z.slot,z1:Z.lid},{region:S.difference(out,lid),z0:Z.lid,z1:Z.top}]);
  }

  // The open cup in which the coin lands, with a frame around the slot. Its floor shows
  // the same star as the coin.
  function cup(d) {
    const {P,X,door}=d,g=P/2+.2,x=X+wall,out=shell(d),pan=r=>S.union(S.disc(d.cup,door,r,64),S.rect(x-1,door-r,d.cup,door+r));
    const full=S.difference(pan(P/2+2.6),out),rim=S.difference(full,pan(P/2+.4)),frame=S.difference(S.rect(x-1,door-g-2.4,x+2.4,door+g+2.4),out);
    const way=S.rect(x-2,door-g,x+3,door+g);
    return S.layers([{region:S.union(full,frame),z0:0,z1:Z.floor-.8},{region:S.difference(S.union(full,frame),star(d.cup,door,d.body*.31)),z0:Z.floor-.8,z1:Z.floor},
      {region:S.difference(S.union(rim,frame),way),z0:Z.floor,z1:5.5},{region:S.difference(frame,way),z0:5.5,z1:Z.slot},{region:frame,z0:Z.slot,z1:Z.lid}]);
  }

  // Bars and coin print upside down, so the face that shows is the smooth one.
  function bar(d,n) {
    const L=n*d.P-.4,body=box(L,d.body,2.5),line=S.stroke([[-L/2+6,0],[L/2-6,0]],3,24);
    return S.stack([{region:S.difference(body,line),z0:0,z1:.6,c0:.6,rim:body},{region:body,z0:.6,z1:Z.bar-Z.body},
      {region:box(L-3.4,d.keel,2),z0:Z.bar-Z.body,z1:Z.bar-Z.floor}]);
  }
  function coin(d) {
    const r=d.body/2,top=Z.coin-Z.body,disc=S.disc(0,0,r,72);
    return S.stack([{region:S.union(S.difference(disc,S.disc(0,0,r*.74,72)),star(0,0,r*.56)),z0:0,z1:.7},{region:disc,z0:.7,z1:top},
      {region:box(d.keel,d.keel,2),z0:top,z1:Z.coin-Z.floor}]);
  }

  /** Every part where it stands at the start. board is the one from rules.js. */
  function parts({board,pitch,clearance,names}) {
    const d=sizes(board,pitch,clearance),[amber,blue,teal]=PuzzleLab.colors,list=[];
    const add=(name,mesh,color,x,y,z,rotate=0,invert=false)=>{
      const {lo,size}=G.bounds(mesh.v);
      list.push(G.part(name,mesh,color,[x+lo[0]+size[0]/2,y+lo[1]+size[1]/2,z+size[2]/2],rotate,invert));
    };
    add("Tray",tray(d),PuzzleLab.dark,0,0,0);
    add("Cup",cup(d),amber,0,0,0);
    board.bars.forEach((p,i)=>{
      const [x,y]=d.at(p.x,p.y),s=(p.n-1)/2*pitch,a=p.axis==="x";
      add(names[i],bar(d,p.n),a?blue:teal,x+(a?s:0),y-(a?0:s),Z.floor,a?0:Math.PI/2,true);
    });
    add("Coin",coin(d),amber,...d.at(...board.coin),Z.floor,0,true);
    add("Lid",S.layers([{region:S.rect(-d.X-1.3,-d.Y-1.3,d.X+1.3,d.Y+1.3),z0:0,z1:Z.top-Z.lid}]),"#d5e4ea",0,0,Z.lid);
    return list;
  }
  globalThis.LandslideMesh={sizes,parts,Z};
  if (typeof module==="object" && module.exports) module.exports=globalThis.LandslideMesh;
})();
