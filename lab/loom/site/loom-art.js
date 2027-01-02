// The picture of Loom: frame, fish and floats as flat shapes, for the play view and for the printed guide.
// Seen from above and a little from the front. Height z moves a point right and up, so every leg can be
// followed from its float down to the lane it stands in. All outlines come from fish.js, in mm.
(() => {
  "use strict";
  if (typeof require==="function") {
    if (!globalThis.PuzzleSolid) require("../../../docs/solid.js");
    if (!globalThis.Loom) require("../loom.js");
    if (!globalThis.LoomFish) require("../fish.js");
  }
  const F=LoomFish, {P,X,Y}=F, {rect,disc,offset,stack}=PuzzleSolid, range=LoomRules.range;
  const pin=2.7, slack=F.lane-pin;                          // half a leg, and how far a part still moves until the leg touches
  const lean=[.34,.6], floor=1.3, top=4.2, bank=6, rail=21;  // heights
  const ink="#17324d", frameEnd=rods=>rods.at(-1)*P+15;
  const colors=[["#ee3a2c","#a81f15"],["#2f6fe0","#1b489b"],["#2a9b5c","#17663a"],["#9156c8","#5f3190"]];
  const coat={low:"#dd8a12",side:"#c98306",high:"#ffd93d",edge:"#8a5a00"};
  const n=x=>+x.toFixed(2);
  const spot=(x,y,z=0)=>[n(x+lean[0]*z),n(-y-lean[1]*z)];     // mm on the table to mm in the picture
  const line=(pts,z,closed=true)=>"M"+pts.map(([x,y])=>spot(x,y,z).join(" ")).join("L")+(closed?"Z":"");
  const path=(region,z=0)=>region.map(loop=>line(loop,z)).join("");
  const circle=([x,y],r)=>"M"+n(x-r)+" "+y+"a"+r+" "+r+" 0 1 0 "+2*r+" 0a"+r+" "+r+" 0 1 0 "+-2*r+" 0Z";
  // An upright block: its outline repeated from z0 to z1 in the side colour, then its top.
  function block(region,z0,z1,side,face,edge) {
    const steps=Math.ceil((z1-z0)/.8), d=path(region,z0);
    return [...range(steps).map(i=>{ const z=(z1-z0)*i/steps; return {d,fill:side,move:[n(lean[0]*z),n(-lean[1]*z)]}; }),
      {d:path(region,z1),fill:face,stroke:edge,width:.35}];
  }
  const pole=(x,y,z0,z1,r,fill,edge)=>{                       // a round upright bar is a thick line with round ends
    const d="M"+spot(x,y,z0).join(" ")+"L"+spot(x,y,z1).join(" ");
    return [{d,stroke:edge,width:2*r+.9,round:true},{d,stroke:fill,width:2*r,round:true}];
  };
  const pill=(x0,y0,x1,y1,r)=>offset(rect(x0+r,y0+r,x1-r,y1-r),r,24);

  // ---- The frame ---------------------------------------------------------------
  const back=-42, hook=(F.lock-1)*P+F.shoulder-slack;         // the latch ends where the shoulder of the locked fish touches it
  const water=rods=>[{d:path(pill(back,-36,frameEnd(rods),36,7)),fill:"#a3def3",stroke:"#5aa9c9",width:.6}];
  const shore=(rods,side)=>block(side>0?pill(back,26.9,frameEnd(rods),36,4):pill(back,-36,frameEnd(rods),-26.9,4),0,bank,"#5d9c3c","#8fcf63","#4c8430");
  const latch=side=>block(side>0?rect(back+1,18.4,hook,30):rect(back+1,-30,hook,-18.4),floor,bank,"#7b5230","#c48b55","#5a3a1e");
  const post=(x,side)=>pole(x,side*31.6,bank,rail,1.5,"#e8b06a","#8d5d28");
  const bar=x=>["#8d5d28","#d99a55"].map((stroke,i)=>({d:line([[x,-31.6],[x,31.6]],rail,false),stroke,width:i?3:4,round:true}));

  // ---- The fish ------------------------------------------------------------------
  const cache=new Map();
  const made=(key,make)=>{ if (!cache.has(key)) { if (cache.size>60) cache.clear(); cache.set(key,make()); } return cache.get(key); };
  const walls=card=>made(card.map.join("/"),()=>F.walls(card.map));
  const fish=card=>made("fish "+card.stripes+card.map.join("/"),()=>[{d:path(F.outline,0),fill:coat.low,stroke:coat.edge,width:.6},
    ...block(F.top(card),floor,top,coat.side,coat.high,coat.edge),
    {d:circle(spot(-6.5,13.5,top),2.9),fill:"#fff",stroke:ink,width:.5},{d:circle(spot(-5.9,13.5,top),1.6),fill:ink}]);
  const body=path(F.outline,top);                             // also what a finger can hold

  // ---- The floats -----------------------------------------------------------------
  const ball=7, centre=rail+1;
  const float=(i,x,y)=>{
    const [cx,cy]=spot(x,y,centre), [low,edge]=[colors[i-1][0],colors[i-1][1]];
    return [...pole(x,y,floor,centre,pin,"#fffdf7",ink),{d:circle([cx,cy],ball),fill:low,stroke:edge,width:.8},
      {d:"M"+n(cx-ball)+" "+cy+"a7 7 0 0 0 14 0a7 2.6 0 0 1 -14 0Z",fill:"#fffdf7",stroke:edge,width:.6},
      {d:circle([n(cx-2.3),n(cy-3)],1.5),fill:"#fff",opacity:.7},
      // One to four dots, so that the floats differ without colour too.
      ...range(i).map(k=>({d:circle([n(cx+(k-(i-1)/2)*2.3),n(cy+.3)],.8),fill:"#fff"}))];
  };
  /** Only the leg that touches, and only the wall it touches. shift is where the fish lies. */
  const leg=(x,y)=>[{d:"M"+spot(x,y,floor).join(" ")+"L"+spot(x,y,centre-ball+1).join(" "),stroke:"#fff",width:2*pin+2.6,round:true},
    {d:"M"+spot(x,y,floor).join(" ")+"L"+spot(x,y,centre-ball+1).join(" "),stroke:"#d4145a",width:2*pin+.6,round:true}];
  function wall(hit,shift) {
    const half=P/2-F.lane, w=hit.wall;
    if (hit.latch) return [-1,1].flatMap(s=>block(rect(back+1,s>0?18.4:-30,hook,s>0?30:-18.4),bank-.5,bank,"#d4145a","#d4145a","#fff"));
    if (!w) return [];
    const region=w.flat?rect(X(w.column)-F.lane,Y(w.row)+P/2-half,X(w.column)+F.lane,Y(w.row)+P/2+half):
      rect(X(w.edge)+P/2-half,Y(w.row)-F.lane,X(w.edge)+P/2+half,Y(w.row)+F.lane);
    return block(region.map(l=>l.map(([x,y])=>[x+shift,y])),floor,top,"#d4145a","#d4145a","#fff");
  }
  // The outline of a part where it will come to rest.
  const ghostFish=()=>[{d:body,fill:"#fff",opacity:.22},{d:body,stroke:"#fff",width:1.6},{d:body,stroke:ink,width:.8,dash:"3 2"}];
  const ghostFloat=(x,y)=>{
    const a=circle(spot(x,y,centre),ball), b=circle(spot(x,y,floor),pin);
    return [{d:a,fill:"#fff",opacity:.35},...[a,b].flatMap(d=>[{d,stroke:"#fff",width:1.6},{d,stroke:ink,width:.8,dash:"2 1.4"}])];
  };

  // ---- One position ------------------------------------------------------------------
  const along=stop=>(stop-1)*P;
  /** A whole picture, layer by layer. at may hold fractions. */
  function picture(card,at,{ghost}={}) {
    const {rods}=card, move=[n(along(at[0])),0];
    return [...water(rods),...fish(card).map(s=>({...s,move:[n((s.move?.[0]||0)+move[0]),s.move?.[1]||0]})),
      ...shore(rods,1),...shore(rods,-1),...latch(1),...latch(-1),
      ...(ghost?.[0]!==undefined && ghost[0]!==at[0]?ghostFish().map(s=>({...s,move:[n(along(ghost[0])),0]})):[]),
      ...rods.flatMap(r=>[...post(r*P,1),...bar(r*P),...post(r*P,-1)]),
      ...rods.flatMap((r,i)=>[...(ghost && ghost[i+1]!==at[i+1]?ghostFloat(r*P,Y(ghost[i+1])):[]),...float(i+1,r*P,Y(at[i+1]))])];
  }
  const svg=shapes=>shapes.map(s=>'<path d="'+s.d+'" fill="'+(s.fill||"none")+'"'+(s.stroke?' stroke="'+s.stroke+'" stroke-width="'+s.width+'"':"")+
    (s.round?' stroke-linecap="round"':"")+(s.dash?' stroke-dasharray="'+s.dash+'"':"")+(s.opacity?' opacity="'+s.opacity+'"':"")+
    (s.move?' transform="translate('+s.move.join(" ")+')"':"")+' fill-rule="evenodd"/>').join("");
  /** Draw shapes on a canvas so that box [x,y,width,height] fills it. */
  function paint(canvas,shapes,[x,y,w,h]) {
    const c=canvas.getContext("2d"), k=Math.min(canvas.width/w,canvas.height/h);
    c.fillStyle="#fff"; c.fillRect(0,0,canvas.width,canvas.height);
    for (const s of shapes) {
      const p=new Path2D(s.d);
      c.setTransform(k,0,0,k,(canvas.width-k*w)/2+k*((s.move?.[0]||0)-x),(canvas.height-k*h)/2+k*((s.move?.[1]||0)-y));
      c.globalAlpha=s.opacity||1; c.lineCap=s.round?"round":"butt"; c.lineJoin="round"; c.setLineDash(s.dash?s.dash.split(" ").map(Number):[]);
      if (s.fill) { c.fillStyle=s.fill; c.fill(p,"evenodd"); }
      if (s.stroke) { c.strokeStyle=s.stroke; c.lineWidth=s.width; c.stroke(p); }
    }
    c.setTransform(1,0,0,1,0,0); c.globalAlpha=1;
  }
  /** What the picture has to show: the frame, and the fish from tail to nose. */
  const box=(card,stop)=>{
    const a=along(stop), x=Math.min(back,a+F.fin)-3, right=Math.max(frameEnd(card.rods)+9,a+F.nose+4);
    return [x,-50,right-x,90];
  };
  // How far a leg stands from the nearest wall of the fish, or 99 in the open. For the test.
  const gap=(card,x,y)=>{
    let best=99;
    for (const l of walls(card)) l.forEach(([a,b],i)=>{
      const [c,d]=l[(i+1)%l.length], u=c-a,v=d-b, t=Math.max(0,Math.min(1,((x-a)*u+(y-b)*v)/(u*u+v*v||1)));
      best=Math.min(best,Math.hypot(x-a-t*u,y-b-t*v));
    });
    return best;
  };
  const solid=card=>made("solid"+card.stripes+card.map.join("/"),()=>PuzzleGeometry.part("Fish",
    stack([{region:F.outline,z0:0,z1:1.2},{region:F.top(card),z0:1.2,z1:4}]),coat.high,[0,0,2]));

  globalThis.LoomArt={P,X,Y,pin,slack,ball,centre,along,spot,colors,picture,fish,body,float,leg,wall,ghostFish,ghostFloat,
    water,shore,latch,post,bar,svg,paint,box,gap,solid,frameEnd,back,circle};
  if (typeof module==="object" && module.exports) module.exports=globalThis.LoomArt;
})();
