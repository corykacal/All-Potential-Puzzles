// Solid parts of Landslide in millimetres: a box with low posts at the corners of the cells,
// bars and a coin that ride between the posts, a grid lid that slides in from the right, a cup
// that hooks on to the right wall, and a foot on which the box rocks.
// Still missing: test_landslide_parts.js (least friction that could wedge a bar, tipping worked
// out from the meshes), new pictures, and a hold for the foot and the cup when the box is turned
// over. Next step: write that test, starting with the wedging of each bar length at every place.
(() => {
  "use strict";
  const G=PuzzleGeometry,S=PuzzleSolid,range=n=>Array.from({length:n},(_,i)=>i),rad=Math.PI/180;
  // Heights in the closed box. Above lean the edge of the coin and the shoulders of the door
  // slope in at 45 degrees, so the coin passes and the square edges of a bar do not.
  const Z={floor:2.4,post:5.4,body:5.8,lean:8.6,piece:11.4,lid:11.9,lip:14.1,rim:16.4,hook:9,cup:9.4};
  // Posts are so wide that a bar of two cells always has two of them on each side of its keel.
  // lead is how long and how deep the ends of a keel are tapered: flat, so that they do not wedge.
  const post=8,rib=4,lead=[2.8,1.2],wall=3.6,groove=1.7,seat=1;
  // The foot: half the level part front to back, radius of the rocking edge, angle of the
  // stop, width of the arms, and how far the edge of the box is beveled.
  const rock={flat:21,radius:60,angle:30,arm:10,bevel:.5};
  const round=(x0,y0,x1,y1,r,n=24)=>S.offset(S.rect(x0+r,y0+r,x1-r,y1-r),r,n);
  const box=(w,h,r)=>round(-w/2,-h/2,w/2,h/2,r);
  const star=(x,y,r)=>[range(10).map(i=>{ const a=Math.PI*(i/5+.5),q=i%2?r*.45:r; return [x+q*Math.cos(a),y+q*Math.sin(a)]; })];

  /** All sizes that the parts share. b and k are half the width of a body and of its keel. */
  function sizes({w,h,slot},P,c) {
    const X=w*P/2,Y=h*P/2,door=Y-(slot+.5)*P,out=X+wall,cup=out+P/2+.25;
    // Rise of the rocking edge at a distance past the level part: chords of 5 degrees, then straight.
    const {flat,radius,angle,bevel}=rock,slope=Math.tan(angle*rad),knots=range(angle/5+1).map(i=>[radius*Math.sin(5*i*rad),radius*(1-Math.cos(5*i*rad))]);
    const last=knots[knots.length-1],rise=s=>{
      if (s<=0) return 0;
      const i=knots.findIndex(k=>k[0]>=s);
      if (i<0) return last[1]+(s-last[0])*slope;
      const [a,u]=knots[i-1],[b,v]=knots[i];
      return u+(v-u)*(s-a)/(b-a);
    };
    // The middle of the foot lies half a cell to the right, because the cup makes that side longer.
    const mid=P/2,height=rise(Y+wall-bevel-flat);
    return {P,c,w,h,X,Y,door,out,cup,b:P/2-c-.05,k:(P-post)/2-c,at:(x,y)=>[(x+.5)*P-X,Y-(y+.5)*P],
      foot:{mid,flat:[flat+mid+X-Y,flat],reach:out-mid-2.4,height,rise,knots}};
  }

  const shell=d=>round(-d.out,-d.Y-wall,d.out,d.Y+wall,3);
  // Dovetail hooks for the cup on the right wall. grow is the gap around them.
  const hooks=(d,grow=0)=>[d.door+d.P,d.door+4*d.P].map(y=>[[d.out-.5,y-2.4-grow],[d.out+3+grow,y-4-grow],[d.out+3+grow,y+4+grow],[d.out-.5,y+2.4+grow]]);
  // The lane that leads out through the wall: half its width, from one x to another.
  const lane=(d,half,x0,x1)=>S.rect(x0,d.door-half,x1,d.door+half);

  function tray(d) {
    const {P,X,Y,w,h,door,out}=d,full=shell(d),inside=S.rect(-X,-Y,X,Y),hook=hooks(d),far=out+5;
    const posts=range((w+1)*(h+1)).map(i=>{ const x=i%(w+1)*P-X,y=Math.floor(i/(w+1))*P-Y; return round(x-post/2,y-post/2,x+post/2,y+post/2,.8,12); });
    const ring=S.difference(full,inside),g=P/2,deep=Z.lid-Z.lean,bed=S.union(full,hook);
    const sole=S.transform(footprint(d,.2),{dx:d.foot.mid}),slide=m=>S.rect(-X-m,-Y-m,far,Y+m);
    const side=s=>S.rect(X,door+(s>0?g-deep:-g),out,door+(s>0?g:deep-g));
    return S.stack([{region:S.difference(bed,sole),z0:0,z1:seat,c0:rock.bevel,rim:bed},{region:bed,z0:seat,z1:Z.floor},
      {region:S.union(S.difference(ring,lane(d,g-post/2,X-post,far)),...posts.map(p=>S.intersection(p,full)),hook),z0:Z.floor,z1:Z.post},
      {region:S.union(S.difference(ring,lane(d,g,X-1,far)),hook),z0:Z.post,z1:Z.lean},
      {region:S.union(S.difference(ring,lane(d,g,X-1,far)),hook),z0:Z.lean,z1:Z.hook},
      {region:S.difference(ring,lane(d,g,X-1,far)),z0:Z.hook,z1:Z.lid},
      ...[1,-1].map(s=>({region:side(s),z0:(x,y)=>Z.lean+g-Math.abs(y-door),z1:Z.lid})),
      {region:S.difference(full,slide(groove)),z0:Z.lid,z1:Z.lip},
      {region:S.difference(full,slide(0)),z0:Z.lip,z1:Z.rim,c0:groove,rim:slide(0)}]);
  }

  // The lid carries a window over every cell. No piece fits through a window.
  function lid(d) {
    const {P,X,Y,w,h,out}=d,e=groove-.2,g=(P-rib)/2;
    return S.layers([{region:S.difference(S.rect(-X-e,-Y-e,out-.1,Y+e),...range(w*h).map(i=>{ const [x,y]=d.at(i%w,Math.floor(i/w)); return round(x-g,y-g,x+g,y+g,2,12); })),z0:0,z1:2}]);
  }

  // The cup drops over the hooks from above. Its floor is level with the floor of the box,
  // and its high side keeps the lid from sliding out.
  function cup(d) {
    const {P,Y,door,out,cup}=d,x=out+.3,low=P/2-post/2+.15,high=P/2+.15,deep=5;
    const pan=r=>S.union(S.intersection(S.disc(cup,door,r,72),S.rect(x,-400,400,400)),S.rect(x,door-r,cup,door+r));
    const keel=pan(low),base=pan(high-2.4),whole=pan(high+1.6),slot=hooks(d,.25),away=S.distance(base);
    const side=y=>S.rect(x,door+y,x+deep,Y+wall-1);
    return S.stack([{region:S.difference(whole,keel),z0:(px,py)=>S.within(base,px,py)?0:away(px,py),z1:Z.post},
      {region:S.difference(keel,star(cup,door,9.5)),z0:0,z1:Z.floor},{region:S.difference(whole,pan(high)),z0:Z.post,z1:Z.cup},
      {region:S.difference(side(low),slot),z0:0,z1:Z.post},{region:S.difference(side(high),slot),z0:Z.post,z1:Z.hook},
      {region:side(high),z0:Z.hook,z1:Z.rim}],{creases:base.map(l=>[...l,l[0]])});
  }

  // The foot: a short bar with two arms at each end. Its underside is level in the middle and
  // rises towards all four sides, so the box stands level and rocks to a side when pressed.
  // The arms follow the edges between two of these sides. It prints with the wide side down.
  function footprint({foot:{flat,reach}},grow=0) {
    const e=flat[0]-flat[1],far=reach+50,ends=[1,-1].flatMap(a=>[1,-1].map(b=>[[a*e,0],[a*far,b*(far-e)]]));
    return S.intersection(S.stroke([[[-e,0],[e,0]],...ends],rock.arm+2*grow),S.rect(-reach-grow,e-reach-grow,reach+grow,reach-e+grow));
  }
  function foot(d) {
    const {flat:[a,b],rise,knots,height,reach}=d.foot,top=height+seat,ring=s=>{ const l=S.rect(-a-s,-b-s,a+s,b+s)[0]; return [...l,l[0]]; };
    const ridges=[1,-1].flatMap(u=>[1,-1].map(v=>[[u*a,v*b],[u*(reach+9),v*(reach+9-a+b)]]));
    return S.stack([{region:footprint(d),z0:0,z1:(x,y)=>top-rise(Math.max(Math.abs(x)-a,Math.abs(y)-b))}],{creases:[...knots.map(k=>ring(k[0])),...ridges]});
  }

  // Bars and coin print upside down, so the face that shows is the smooth one. The keel fills
  // the lane from end to end. Its ends taper, so it finds its way past the posts, and it rides
  // on two low runners.
  function bar(d,n) {
    const L=n*d.P-.4,high=Z.piece-Z.body,e=L/2-.2,body=box(L,2*d.b,3),line=S.stroke([[-L/2+9,0],[L/2-9,0]],3,24);
    const [s,t]=[e-lead[0],d.k-lead[1]],keel=[[[-e,-t],[-s,-d.k],[s,-d.k],[e,-t],[e,t],[s,d.k],[-s,d.k],[-e,t]]];
    const runners=S.union(...[-9,9].map(y=>S.rect(3-e,y-1.5,e-3,y+1.5)));
    return S.stack([{region:S.difference(body,line),z0:0,z1:.6,c0:.6,rim:body},{region:body,z0:.6,z1:high},
      {region:keel,z0:high,z1:Z.piece-Z.floor-.4},{region:runners,z0:Z.piece-Z.floor-.4,z1:Z.piece-Z.floor,c1:.4}]);
  }
  function coin(d) {
    const high=Z.piece-Z.body,lean=Z.piece-Z.lean,top=d.b-lean,ring=S.difference(S.disc(0,0,top-1.4,72),star(0,0,9.5));
    return S.stack([{region:S.difference(S.disc(0,0,d.b,72),ring),z0:0,z1:lean,c0:lean,rim:S.disc(0,0,d.b,72)},{region:ring,z0:.6,z1:lean},
      {region:S.disc(0,0,d.b,72),z0:lean,z1:high},{region:S.disc(0,0,d.k,72),z0:high,z1:Z.piece-Z.floor,c1:.8}]);
  }

  /** Every part where it stands at the start. board is the one from rules.js. */
  function parts({board,pitch,clearance,names}) {
    const d=sizes(board,pitch,clearance),[amber,blue,teal]=PuzzleLab.colors,list=[];
    const add=(name,mesh,color,x,y,z,rotate=0,invert=false)=>{
      const {lo,size}=G.bounds(mesh.v);
      list.push(G.part(name,mesh,color,[x+lo[0]+size[0]/2,y+lo[1]+size[1]/2,z+size[2]/2],rotate,invert));
    };
    add("Tray",tray(d),PuzzleLab.dark,0,0,0);
    add("Foot",foot(d),PuzzleLab.colors[6],d.foot.mid,0,-d.foot.height,0,true);
    add("Cup",cup(d),amber,0,0,0);
    board.bars.forEach((p,i)=>{
      const [x,y]=d.at(p.x,p.y),s=(p.n-1)/2*pitch,a=p.axis==="x";
      add(names[i],bar(d,p.n),a?blue:teal,x+(a?s:0),y-(a?0:s),Z.floor,a?0:Math.PI/2,true);
    });
    add("Coin",coin(d),amber,...d.at(...board.coin),Z.floor,0,true);
    add("Lid",lid(d),"#d5e4ea",0,0,Z.lid);
    return list;
  }
  globalThis.LandslideMesh={sizes,parts,Z,rock,post};
  if (typeof module==="object" && module.exports) module.exports=globalThis.LandslideMesh;
})();
