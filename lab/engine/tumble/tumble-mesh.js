// Plastic for Tumble, in mm. x runs left to right, y from the foot to the top and
// z from the back to the front of the frame. Every part prints as it lies here.
(() => {
  "use strict";
  if (!globalThis.PuzzleSolid && typeof require==="function") require("../../../docs/solid.js");
  const {disc,rect,union,difference,intersection,offset,stack}=PuzzleSolid;
  const wall=3.2, rim=7, side=4.6, rail=1.5;
  const z={skin:2,plate:4,floor:4.2,tile:4.4,face:9.4,top:11.4,front:11.7,rib:13.6,out:15,arc:15.8};
  const flare={x:.5,y:1.2}, cut={x:4,y:1.6};      // mouths of the shafts, long shallow shoulders of the tiles

  // All sizes that the rig and the shapes share. below = tiles that fit under the bar.
  function sizes({tile:h,below,clearance:c}) {
    const play=c+.1, W=h+2*play, P=W+wall, deep=below*h+c+.05, row=h+.2+2*c, high=h+c+.05;
    const tall=deep+row+high, Y0=-tall/2, half=2*P+wall/2+.1;
    return {h,below,c,play,W,P,deep,row,high,tall,Y0,Y1:Y0+deep,Y2:Y0+deep+row,Y3:Y0+tall,half,
      X:[-P/2,P/2],mid:Y0+deep+row/2,bar:h+.2,wide:2*(half+side),long:tall+2*rim,
      see:{in:wall/2+2,out:P/2+h/2-3.4}};
  }
  const rounded=(x0,y0,x1,y1,r)=>union(rect(x0+r,y0,x1-r,y1),rect(x0,y0+r,x1,y1-r),
    disc(x0+r,y0+r,r,48),disc(x1-r,y0+r,r,48),disc(x0+r,y1-r,r,48),disc(x1-r,y1-r,r,48));
  const outline=s=>rounded(-s.wide/2,-s.long/2,s.wide/2,s.long/2,18);
  const loop=(...p)=>[p];
  // One shaft, with its mouth flared where it meets the bar.
  const shaft=(s,x,lower)=>{
    const w=s.W/2,f=w+flare.x,[a,b]=lower?[s.Y0,s.Y1]:[s.Y3,s.Y2],k=lower?-flare.y:flare.y;
    const p=[[x-w,a],[x+w,a],[x+w,b+k],[x+f,b],[x-f,b],[x-w,b+k]];
    return loop(...(lower?p:p.reverse()));
  };
  // The picture: a ring over the cells under the bar, or a long ring on three rows.
  const oval=(s,r)=>{ const a=s.Y0+s.h,b=s.Y0+(s.below-1)*s.h; return b-a<1e-9?disc(0,a,r,120):union(disc(0,a,r,120),disc(0,b,r,120),rect(-r,a,r,b)); };
  const ring=s=>{ const R=s.see.out-.8; return difference(oval(s,R),oval(s,R-s.h/3)); };

  const pegs=s=>{ const x=(s.X[1]+s.W/2+s.half)/2+1,lo=s.Y0+5,hi=s.Y1-9; return [[x,lo],[x,hi],[x,(s.Y2+s.Y3)/2+2]].flatMap(([a,b])=>[[a,b],[-a,b]]); };
  const hex=(x,y,flat)=>loop(...Array.from({length:6},(_,i)=>{ const a=Math.PI/3*i,r=flat/Math.sqrt(3); return [x+r*Math.cos(a),y+r*Math.sin(a)]; }));
  const peg=(x,y)=>union(hex(x,y,6),...[30,150,270].map(d=>{ const a=d*Math.PI/180; return disc(x+2.7*Math.cos(a),y+2.7*Math.sin(a),.5,16); }));

  function back(s) {
    const out=outline(s),slot=rect(-s.half,s.Y1,s.half,s.Y2),wells=union(slot,...s.X.flatMap(x=>[shaft(s,x,true),shaft(s,x,false)]));
    return stack([
      {region:out,z0:0,z1:z.skin,c0:1},
      {region:difference(out,slot),z0:z.skin,z1:z.floor},
      {region:difference(out,wells),z0:z.floor,z1:z.front},
      {region:union(...pegs(s).map(([x,y])=>peg(x,y))),z0:z.front,z1:z.out-.4,c1:.5}]);
  }
  function front(s) {
    const out=outline(s),v=s.see,long=s.P*1.5+(s.h-5)/2,tall=(s.h-5)/2;
    const open=union(rounded(-v.out,s.Y0+1.2,v.out,s.Y3-1.2,3),rounded(-long,s.mid-tall,long,s.mid+tall,3));
    const holes=union(...pegs(s).map(([x,y])=>hex(x,y,6.2))),entry=union(...pegs(s).map(([x,y])=>hex(x,y,7.2)));
    // The pad in the bar's row catches a tile that tips forward on its way across,
    // and the sloped back edge leads it under.
    const rib=union(rect(-v.in,s.Y0-2,v.in,s.Y3+2),rounded(-v.in-1.6,s.mid-s.h/2,v.in+1.6,s.mid+s.h/2,1.5)),arcs=intersection(ring(s),rect(-v.in,-200,v.in,200));
    // A raised border on three sides says where the picture belongs.
    const near=d=>rounded(-v.out-d,s.Y0+1.2-d,v.out+d,s.Y3,3+d),border=intersection(difference(near(4.4),near(2.2)),rect(-200,-200,200,s.Y1-2.5));
    return stack([
      // The first layers spread a little, so the peg holes start wider.
      {region:difference(out,open,entry),z0:z.front,z1:z.out,c1:1,rim:[...out,...open]},
      {region:difference(entry,holes),z0:z.front+.6,z1:z.out},
      {region:rib,z0:z.front,z1:z.rib,c0:1.2},
      {region:arcs,z0:z.rib,z1:z.arc,c1:.5},
      {region:border,z0:z.out,z1:z.arc,c1:.4}]);
  }
  function bar(s) {
    const b=s.bar/2,end=1.5*s.P+wall/2,body=(x0,x1)=>{ const f=flare.x,g=flare.y; return loop([x0+f,-b],[x1-f,-b],[x1,-b+g],[x1,b-g],[x1-f,b],[x0+f,b],[x0,b-g],[x0,-b+g]); };
    const post=x=>body(x-wall/2,x+wall/2),block=body(s.P/2-wall/2,end);
    // A deep cross on the block says "shut" by sight and by touch.
    const m=s.P,stroke=a=>PuzzleSolid.transform(rect(-5.2,-1.3,5.2,1.3),{rotate:a,dx:m}),cross=union(stroke(Math.PI/4),stroke(-Math.PI/4));
    return stack([
      {region:rect(-end,-b,end,b),z0:z.skin+.1,z1:z.plate,c0:.4},
      {region:union(post(-1.5*s.P),post(-.5*s.P),block),z0:z.plate,z1:z.top-1.6},
      {region:difference(union(post(-1.5*s.P),post(-.5*s.P),block),cross),z0:z.top-1.6,z1:z.top,c1:.5}]);
  }
  const plan=h=>{ const a=h/2,{x,y}=cut; return loop([-a+x,-a],[a-x,-a],[a,-a+y],[a,a-y],[a-x,a],[-a+x,a],[-a,a-y],[-a,-a+y]); };
  // home = [column, row] of the piece of ring this tile carries, or null for a blank.
  function tile(s,home) {
    const a=s.h/2,body=plan(s.h),rails=intersection(body,union(rect(-a,-a,-a+rail,a),rect(a-rail,-a,a,a)));
    const art=home?PuzzleSolid.transform(ring(s),{dx:-s.X[home[0]],dy:-(s.Y0+(home[1]+.5)*s.h)}):rect(-2.5,-2.5,2.5,2.5);
    return stack([
      {region:body,z0:z.tile,z1:z.face,c0:.8},
      {region:union(rails,intersection(body,art)),z0:z.face,z1:z.top,c1:.6}]);
  }
  // The same shape is asked for again with every seed, so keep the last few.
  const shelf=new Map(),keep=(name,make)=>(s,home)=>{
    const k=name+JSON.stringify([s.h,s.below,s.c,home]); if (!shelf.has(k)) { if (shelf.size>60) shelf.clear(); shelf.set(k,make(s,home)); } return shelf.get(k);
  };
  globalThis.TumbleMesh={sizes,back:keep("back",back),front:keep("front",front),bar:keep("bar",bar),tile:keep("tile",tile),z,wall,cut,flare,ring,outline,pegs};
})();
