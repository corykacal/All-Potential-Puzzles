// Plastic for the flower bed, in mm. Every part is given the way it prints,
// flat side down. W is the street width, a block is 2 W wide, and the middle
// of the board is the origin. See README.md for the rule.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.PuzzleSolid) require("../../../docs/solid.js");
  const {disc,rect,union,difference,intersection,offset,stroke,transform,stack,distance,within}=PuzzleSolid;
  const range=n=>Array.from({length:n},(_,i)=>i), tau=2*Math.PI;
  const z={floor:2.8,edge:3.2,slack:.2,land:1,rise:4.6,groove:.9,post:4.2};
  const rim=4.6;                                  // width of the outer wall
  // How far walls lean out over the street. At W=18 a petal can tip out over the middle crossing with 1.6, and not with 3.3.
  const lipOf=W=>Math.max(3.3,.19*W);
  const flatOf=W=>z.edge+lipOf(W)+z.slack+z.land;  // street floor to the top of a lip
  const square=h=>rect(-h,-h,h,h);
  // Height gained outside a region: nothing inside, then 45 degrees up.
  const outside=region=>{ const d=distance(region); return (x,y)=>within(region,x,y)?0:d(x,y); };

  // Relief drawn about the middle of a home block. Kind 0 has rays, kind 1 has rings.
  // Three rays or two rings fall on each petal. Ridges are 1.5 mm wide or more, apart from tapering ends.
  const ring=(r,w,n)=>difference(disc(0,0,r+w/2,n),disc(0,0,r-w/2,n));
  const reliefs=[
    W=>union(...range(20).map(i=>{ const a=i*tau/20,c=Math.cos(a),s=Math.sin(a); return stroke([[W*.62*c,W*.62*s],[3*W*c,3*W*s]],1.6,12); }),ring(W*.62,1.9,64)),
    W=>union(...[.34,.68,1.02].map(r=>ring(W*r,1.9,r<.8?40:72)),...[1.36,1.57].map(r=>ring(W*r,1.6,72)))
  ];
  // Flat loops in the colour of the flower press flush into the floor and show where petals belong. Each is
  // the outline of a petal, with a bar that the block holds down. grow>0 gives the hollow for it.
  const sheet={thick:1,deep:1.1,wide:2.2,tuck:1.8,gap:.2};
  function outline(W,grow=0) {
    const r=W*.695, w=sheet.wide, t=sheet.tuck, half=(r,low)=>intersection(union(disc(0,0,r,64),rect(-r,-t-1,r,0)),rect(-W,low,W,W));
    const ribs=grow?[]:[30,90,150].map(a=>transform([[[r-.5,-.9],[r+sheet.gap+.1,0],[r-.5,.9]]],{rotate:a*tau/360}));
    return difference(union(half(r+grow,-t-grow),...ribs),half(r-w-grow,-t+w+grow));
  }
  function loop({W}) { return stack([{region:outline(W),z0:0,z1:sheet.thick,c0:.3}]); }

  function board({W}) {
    const core=square(5*W/2), e=lipOf(W), inner=offset(core,W,48), lip=offset(core,W-e,48), outer=offset(core,W+rim,48);
    const d=distance(inner), top=z.floor+flatOf(W);
    const posts=union(...[-1,1].flatMap(i=>[-1,1].map(j=>transform(postShape(0),{dx:1.5*W*i,dy:1.5*W*j}))));
    const plain=union(...[-1,1].flatMap(i=>[-1,1].map(j=>transform(square(half),{dx:1.5*W*i,dy:1.5*W*j}))));
    const slab=difference(outer,...[[1.5,-3],[-1.5,3],[3,-1.5],[-3,1.5]].map(([x,y])=>disc(x*W,y*W,pegR+.15,24)));
    return stack([
      {region:slab,z0:0,z1:z.floor-sheet.deep,c0:.6,rim:outer},
      {region:difference(slab,...[-1,1].flatMap(s=>range(4).map(k=>transform(transform(outline(W,sheet.gap),{dy:W}),{rotate:k*tau/4}))).map((r,i)=>transform(r,{dx:1.5*W*(i<4?-1:1),dy:1.5*W*(i<4?-1:1)}))),z0:z.floor-sheet.deep-.4,z1:z.floor},
      {region:difference(outer,inner),z0:z.floor-.4,z1:z.floor+z.edge+z.slack},
      {region:difference(outer,lip),z0:(x,y)=>z.floor+z.edge+z.slack+(within(inner,x,y)?d(x,y):0),z1:top,c1:.8},
      // The ribs stop short of the top, which leaves a plain lead-in.
      {region:posts,z0:z.floor-.4,z1:z.floor+z.post-1},
      {region:plain,z0:z.floor-.4,z1:z.floor+z.post}
    ]);
  }
  // A square post with two crush ribs a side. grow>0 gives the socket.
  const half=7;
  function postShape(gap) {
    if (gap) return square(half+gap);
    const ribs=[0,1,2,3].flatMap(k=>[-1,1].map(s=>transform([[[half-.5,4*s-.9],[half+.25,4*s],[half-.5,4*s+.9]]],{rotate:k*Math.PI/2})));
    return union(square(half),...ribs);
  }
  // kind: 0 rays, 1 rings, null plain
  function block({W},kind) {
    const e=lipOf(W), flat=flatOf(W), base=square(W), top=offset(base,e,40), up=outside(base), low=z.edge+z.slack;
    const socket=postShape(.15), deep=z.post+.3, list=[
      // The 0.4 mm chamfer keeps a bulging first layer clear of the petals and leads the post in.
      {region:difference(base,socket),z0:0,z1:low,c0:.4},
      {region:top,z0:(x,y)=>low+up(x,y),z1:flat,c1:.8,rim:top}
    ];
    // The socket ceiling is a step, so give the middle its own slab.
    list[1].region=difference(top,socket);
    list.push({region:socket,z0:deep,z1:flat});
    if (kind!==null) {
      const pad=intersection(square(W+e-.2),disc(0,0,1.36*W,96)), cut=reliefs[kind](W), c=1.2, T=flat+z.rise;
      list.push({region:pad,z0:flat-1,z1:T-z.groove-.03,c1:c-z.groove,rim:pad});
      list.push({region:difference(pad,cut),z0:flat-1,z1:T,c1:c,rim:pad});
    }
    else {
      // A lawn: low tufts, clearly no flower, and below the petals so that fingers reach past.
      const half3=W+e-1.9, n=4, pitch=2*half3/n, tuft=union(...range(n).flatMap(i=>range(n).map(j=>{ const x=-half3+(i+.5)*pitch, y=-half3+(j+.5)*pitch, r=pitch/2-.6; return rect(x-r,y-r,x+r,y+r); })));
      list.push({region:tuft,z0:flat-1,z1:flat+.8,c1:.6});
    }
    // Spokes at each corner keep the rounded lip a true 45 degree cone.
    const spokes=top[0].filter(([x,y])=>Math.abs(x)>W+.01 && Math.abs(y)>W+.01).map(([x,y])=>[[Math.sign(x)*W,Math.sign(y)*W],[x,y]]);
    return stack(list,{creases:spokes});
  }
  // A half-moon. The origin is the point it swings about, its flat side is the
  // line y = gap and it lies on the +y side.
  function halfDisc(R,y0,n=40) {
    const a=Math.asin(Math.min(1,y0/R));
    return [range(n+1).map(i=>{ const t=a+(Math.PI-2*a)*i/n; return [R*Math.cos(t),R*Math.sin(t)]; })];
  }
  function petal({W,clearance:g},kind) {
    const R=W-2*g, e=lipOf(W), flat=flatOf(W), shape=halfDisc(R,0), neck=halfDisc(R-e,e), d=distance(shape), T=flat+z.rise;
    const seam=s=>range(9).map(i=>{ const t=e*i/8; return [s*Math.sqrt((R-t)**2-t*t),t]; });
    const cut=transform(reliefs[kind](W),{dy:-W-g}), c=1.2;
    const m=stack([
      {region:shape,z0:0,z1:(x,y)=>z.edge+(within(neck,x,y)?e:Math.min(e,d(x,y))),c0:.4},
      {region:neck,z0:z.edge+e-1,z1:T-z.groove-.03,c1:c-z.groove,rim:neck},
      {region:difference(neck,cut),z0:z.edge+e-1,z1:T,c1:c,rim:neck}
    ],{creases:[seam(1),seam(-1),[...neck[0],neck[0][0]]]});
    return {v:m.v.map(([x,y,h])=>[x,y+g,h]),f:m.f};
  }
  // A hedge fills one street. Printed upside down, its peg presses into the floor.
  const pegR=3;
  function hedge({W}) {
    const wide=W/2-lipOf(W)-.35, long=W-.3, base=rect(-wide,-long,wide,long), T=flatOf(W)+2.4;
    const ribs=[0,1,2].map(k=>transform([[[pegR-.6,-.8],[pegR+.25,0],[pegR-.6,.8]]],{rotate:(k+.25)*2*Math.PI/3})), peg=union(disc(0,0,pegR,24),...ribs);
    return stack([{region:offset(offset(base,-2.5,32),2.5,32),z0:0,z1:T,c0:1.4,c1:.4},{region:peg,z0:T-1,z1:T+z.floor-.3,c1:.4}]);
  }
  globalThis.RoundblockMesh={sheet,loop,hedge,board,block,petal,z,lipOf,flatOf,rim};
  if (typeof module==="object" && module.exports) module.exports=globalThis.RoundblockMesh;
})();
