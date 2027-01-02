// Solid parts of Landslide in millimetres: a box with low posts at the corners of the cells, bars
// and a coin that ride between the posts, and a grid lid that slides in from the left and clicks.
// The box is 40 mm deep and stands on any of its four sides, so the full weight of a piece pulls
// along its lane. The cup is part of the box: the coin crosses no joint. The lid carries the left
// side, which makes one pull enough to open the box.
// Still missing: the wedging and standing tests. Next step: finish test_landslide_parts.js.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.PuzzleSolid) { require("../../docs/geometry.js"); require("../../docs/solid.js"); }
  const G=PuzzleGeometry,S=PuzzleSolid,range=n=>Array.from({length:n},(_,i)=>i);
  // Heights above the table with the box lying flat. A piece has 1 mm of play under the lid.
  const Z={floor:2.4,jamb:4.4,step:4.8,post:6.8,body:7.2,piece:14.4,lid:15.4,lip:18.8,rim:21.1,high:40};
  const post=7,lead=[2.2,1],spare=.15,taper=8,rib=5,wall=4.2,groove=1.7,skin=3.2,hold=.8;
  const round=(x0,y0,x1,y1,r,n=24)=>S.offset(S.rect(x0+r,y0+r,x1-r,y1-r),r,n);
  // One tip of the star points to the left, towards the slot.
  const star=(x,y,r)=>[range(10).map(i=>{ const a=Math.PI*(i/5+1),q=i%2?r*.45:r; return [x+q*Math.cos(a),y+q*Math.sin(a)]; })];

  function sizes({w,h,slot},P,c) {
    const X=w*P/2,Y=h*P/2,out=X+wall,top=Y+wall,door=Y-(slot+.5)*P,lane=(P-post)/2;
    // short: a bar is this much shorter than its cells. blunt: half its width at the very end, so
    // that a bar which hangs a little low cannot catch the next one that crosses its lane.
    const short=2*c+spare,b=P/2-c-spare,blunt=b-short-.4,k=lane-c,r=P/2-.1,g=P/2+c;
    // The coin stands on a narrow foot. The slot has two low blocks that let the foot through and
    // stop the wide keel of a bar.
    const foot=lane-4,jamb=foot+c+.1,cup=X+1+r;
    return {P,c,w,h,X,Y,out,top,door,lane,short,b,blunt,k,r,g,foot,jamb,cup,right:cup+g+skin,at:(x,y)=>[(x+.5)*P-X,Y-(y+.5)*P]};
  }
  // The click at the back (s=1) or front edge of the lid: a tongue beside the first window, cut
  // free at its left end, with a bump that falls into a notch of the box.
  function click({X,Y,P,c},s) {
    const e=Y+groove-c,x=2.4-X,flip=l=>l.map(([u,v])=>[u,s*v]);
    return {gap:[flip([[1-X,Y-4],[P-X-rib/2,Y-4],[P-X-rib/2,e-2.4],[x,e-2.4],[x,e+9],[1-X,e+9]])],
      bump:[flip([[x,e-1],[x,e+.2],[x+hold+c-.2,e+hold+c],[x+2.6,e+hold+c],[x+5.2,e],[x+5.2,e-1]])]};
  }
  function tray(d) {
    const {P,X,Y,w,h,out,top,door,lane,r,g,jamb,cup,right}=d,far=out+5;
    const full=round(-out,-top,right,top,2.5),field=S.rect(-X,-Y,X,Y),pocket=S.rect(out,door-g,cup+g,door+g);
    const grip=round(out,door+g+skin,cup+g,top-wall,2),walls=S.difference(full,field,pocket,grip),base=S.difference(full,grip);
    const slot=half=>S.rect(X-post,door-half,out+1,door+half),slide=m=>S.rect(-far,-Y-m,X+m,Y+m);
    const posts=range((w+1)*(h+1)).map(i=>{ const p=i%(w+1),q=Math.floor(i/(w+1)),x=p*P-X,y=q*P-Y; return {free:p>0&&p<w&&q>0&&q<h,l:round(x-post/2,y-post/2,x+post/2,y+post/2,.8)}; });
    const free=S.union(...posts.filter(p=>p.free).map(p=>p.l)),edge=S.union(walls,...posts.filter(p=>!p.free).map(p=>S.intersection(p.l,S.rect(-out,-top,out,top))));
    const mark=S.difference(S.disc(cup,door,r-1.8,96),star(cup,door,r-2.4)),notch=S.union(...[1,-1].map(s=>S.offset(click(d,s).bump,.35,16)));
    const inside=S.rect(-far,1-top,right-skin,top-1);
    return S.stack([{region:base,z0:0,z1:1,c0:.5},{region:base,z0:1,z1:Z.floor-.8},{region:S.difference(base,mark),z0:Z.floor-.8,z1:Z.floor},
      {region:free,z0:Z.floor,z1:Z.post,c1:.4},{region:S.difference(edge,slot(jamb)),z0:Z.floor,z1:Z.jamb},{region:S.difference(edge,slot(lane)),z0:Z.jamb,z1:Z.post},
      {region:S.difference(walls,slot(g)),z0:Z.post,z1:Z.lid},
      {region:S.difference(walls,slot(g),slide(groove),notch),z0:Z.lid,z1:Z.lip},
      {region:S.difference(full,slide(0),pocket,grip,slot(g)),z0:Z.lip,z1:Z.rim,c0:groove,rim:slide(0)},
      {region:S.difference(full,inside),z0:Z.rim,z1:Z.high,c1:.6}]);
  }
  function lid(d) {
    const {P,X,Y,w,h,out,c}=d,e=groove-c,g=(P-rib)/2,plate=round(.3-out,-Y-e,X+e,Y+e,1.2),clicks=[1,-1].map(s=>click(d,s));
    const windows=range(w*h).map(i=>{ const [x,y]=d.at(i%w,Math.floor(i/w)); return round(x-g,y-g,x+g,y+g,2,12); });
    const grid=S.union(S.difference(plate,...windows,...clicks.map(k=>k.gap)),...clicks.map(k=>k.bump));
    return S.stack([{region:grid,z0:0,z1:3,c0:.4},{region:S.rect(.3-out,c-Y,3.3-out,Y-c),z0:3,z1:Z.high-Z.lid,c1:.6}]);
  }
  // Bars and coin print upside down, with the wide face on the bed.
  function bar(d,n) {
    const L=n*d.P-d.short,e=L/2,f=e-.2,high=Z.piece-Z.body,[s,t]=[f-lead[0],d.k-lead[1]];
    const body=S.offset(S.offset([[[-e,-d.blunt],[taper-e,-d.b],[e-taper,-d.b],[e,-d.blunt],[e,d.blunt],[e-taper,d.b],[taper-e,d.b],[-e,d.blunt]]],-1,24),1,24);
    const line=S.stroke([[[10-e,0],[e-10,0]]],3,24),keel=[[[-f,-t],[-s,-d.k],[s,-d.k],[f,-t],[f,t],[s,d.k],[-s,d.k],[-f,t]]];
    const runners=S.union(...[3-d.k,d.k-3].map(y=>S.rect(3-f,y-1.5,f-3,y+1.5)));
    return S.stack([{region:S.difference(body,line),z0:0,z1:.8,c0:.8,rim:body},{region:body,z0:.8,z1:high},
      {region:keel,z0:high,z1:Z.piece-Z.floor-.4},{region:runners,z0:Z.piece-Z.floor-.4,z1:Z.piece-Z.floor,c1:.3}]);
  }
  function coin(d) {
    const high=Z.piece-Z.body,rim=S.disc(0,0,d.r,96),ring=S.difference(S.disc(0,0,d.r-1.8,96),star(0,0,d.r-2.4));
    return S.stack([{region:S.difference(rim,ring),z0:0,z1:.8,c0:.8,rim},{region:rim,z0:.8,z1:high,c1:.4},
      {region:S.disc(0,0,d.k,72),z0:high,z1:Z.piece-Z.step},{region:S.disc(0,0,d.foot,72),z0:Z.piece-Z.step,z1:Z.piece-Z.floor,c1:.8}]);
  }
  /** All parts at their places. board comes from the rules, names follow the order of its bars. */
  function parts({board,pitch,clearance,names}) {
    const d=sizes(board,pitch,clearance),made=new Map(),list=[];
    const mesh=(key,f)=>{ if (!made.has(key)) made.set(key,f()); return made.get(key); };
    const add=(name,m,color,x,y,z,rotate=0,invert=false)=>{
      const {lo,size}=G.bounds(m.v); // A part that is turned has its middle on the axis.
      list.push(G.part(name,m,color,invert?[x,y,z+size[2]/2]:[x+lo[0]+size[0]/2,y+lo[1]+size[1]/2,z+size[2]/2],rotate,invert));
    };
    add("Tray",tray(d),PuzzleLab.dark,0,0,0);
    board.bars.forEach((p,i)=>{
      const across=p.axis==="x",[x,y]=d.at(p.x,p.y),s=(p.n-1)/2*pitch;
      add(names[i],mesh(p.n,()=>bar(d,p.n)),PuzzleLab.colors[across?1:2],x+(across?s:0),y-(across?0:s),Z.floor,across?0:Math.PI/2,true);
    });
    add("Coin",coin(d),PuzzleLab.colors[0],...d.at(...board.coin),Z.floor,0,true);
    add("Lid",lid(d),"#d5e4ea",0,0,Z.lid);
    return list;
  }
  globalThis.LandslideMesh={sizes,parts,Z,post};
  if (typeof module==="object" && module.exports) module.exports=globalThis.LandslideMesh;
})();
