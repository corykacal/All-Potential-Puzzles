// Give Way, the plastic. All sizes in mm. Ten flat parts.
//
// From the table up: a dark plate with bars, a bright frame whose floor the bars
// poke through, two feet that run between the bars, a slab with channels and
// four arms that reach out through the frame, a rim that closes the frame, and
// two knobs. Where the slab is closed it has a window over every bar it can cover.
// The frame is at most 105 mm wide, so the parts fit on two plates of 220 mm.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.PuzzleSolid) require("../../../docs/solid.js");
  const S=PuzzleSolid, G=PuzzleGeometry;
  const {union,difference,offset,stroke,disc,rect}=S;

  const H={plate:1.4,floor:1.2,sink:2,foot:3,slack:.5,slab:5.6,rise:.8,rim:3,hop:.5,peg:5.5,knob:11,home:3};
  H.top=H.plate+H.floor;                        // top of the floor
  H.under=H.top+.5+H.sink+H.foot+H.slack;       // underside of the slab
  H.bar=H.under-.5;                             // top of the bars
  H.deck=H.under+H.slab; H.lid=H.deck+H.rise;   // top of the slab, underside of the rim
  const light="#efe8d8";                        // the frame, so that floor and gap are bright

  function sizes(N,P,c) {
    const s={N,P,c,Q:N+1};
    s.half=(N-1)*P/2; s.channel=P/2; s.bar=3; s.barLong=P-3;
    s.blk=s.half+P/2+3.7; s.stop=Math.max(.15,c-.1);
    s.open=s.blk+P/2+s.stop; s.out=s.blk+P/2+7.25; s.mid=s.out-3.9;   // the border is 7 mm wide
    s.arm=(P+7.6)/2; s.slot=s.arm+P/2+.6; s.reach=s.out+P/2-.2;   // an arm ends flush, or one step out
    s.post=s.out-4.8;                           // pegs in the corners of the frame
    s.round=.46*P; s.crossA=.305*P; s.crossW=.39*P; s.fit=c-.05;
    s.wall=Math.min(2.2,P/4-1.4);               // a home is its knob's outline, this much wider
    s.pin=Math.min(2.8,.2758*P-1.4);            // half the square peg that carries a knob
    s.win=Math.min(4.2,P/2-3.2)/2;              // half the width of a window. Strips beside it stay 1.2 mm wide on the bed
    return s;
  }
  const at=(s,i,j)=>[(i-(s.N-1)/2)*s.P,-(j-(s.N-1)/2)*s.P];
  const cell=(s,a,b)=>[(a-(s.Q-1)/2)*s.P,-(b-(s.Q-1)/2)*s.P];
  const sides=[[1,0],[-1,0],[0,1],[0,-1]], corners=[[1,1],[-1,1],[-1,-1],[1,-1]];
  const move=(r,x,y)=>S.transform(r,{dx:x,dy:y});
  function box(x0,y0,x1,y1,r,n=4) {
    const p=[];
    for (const [x,y,a] of [[x1-r,y1-r,0],[x0+r,y1-r,1],[x0+r,y0+r,2],[x1-r,y0+r,3]]) for (let k=0;k<=n;k++) { const t=(a+k/n)*Math.PI/2; p.push([x+r*Math.cos(t),y+r*Math.sin(t)]); }
    return [p];
  }
  const square=(h,r,n)=>box(-h,-h,h,h,r,n);
  // A box that lies `from` to `to` away from the middle toward side (x,y), and `w` to each side.
  const toward=([x,y],from,to,w,r=.8)=>x?box(Math.min(x*from,x*to),-w,Math.max(x*from,x*to),w,r,2):box(-w,Math.min(y*from,y*to),w,Math.max(y*from,y*to),r,2);
  const cross=(a,w)=>union(stroke([[-a,-a],[a,a]],w,24),stroke([[-a,a],[a,-a]],w,24));
  const hex=(x,y,w)=>[Array.from({length:6},(_,k)=>[x+w/Math.sqrt(3)*Math.cos(k*Math.PI/3),y+w/Math.sqrt(3)*Math.sin(k*Math.PI/3)])];
  // Press fits leave .17 mm a side. Thin ribs reach .1 mm into the other part.
  const snug=.17, rib=(x,y,[a,b],r)=>disc(x+(r+snug-.25)*a,y+(r+snug-.25)*b,.35,10);
  const pegW=5.6, peg=(x,y)=>union(hex(x,y,pegW),...[1,5,9].map(k=>rib(x,y,[Math.cos(k*Math.PI/6),Math.sin(k*Math.PI/6)],pegW/2)));
  const cone=(cx,cy,r0,r1,h)=>(x,y)=>h*Math.max(0,Math.min(1,(r1-Math.hypot(x-cx,y-cy))/(r1-r0)));
  // The same with n flat sides, to match disc(cx,cy,r,n). Every side then leans exactly
  // 44 degrees, wherever the dimple stands.
  const facet=(cx,cy,r0,r1,h,n)=>(x,y)=>{ const a=Math.atan2(y-cy,x-cx),w=2*Math.PI/n,t=a-(Math.floor(a/w)+.5)*w; return h*Math.max(0,Math.min(1,(r1-Math.hypot(x-cx,y-cy)*Math.cos(t)/Math.cos(w/2))/(r1-r0))); };
  const ringOf=(x,y,r,n)=>{ const l=disc(x,y,r,n)[0]; return [...l,l[0]]; };

  // Which sides of a station are open. Sides are right, left, up, down in the world.
  function open(board,[i,j]) {
    const has=(x,y,d)=>board.streets.some(s=>s[0]===x && s[1]===y && s[2]===d);
    return [has(i,j,0),has(i-1,j,0),has(i,j-1,1),has(i,j,1)];
  }
  const used=(board,n)=>open(board,n).some(Boolean);   // a station that a channel leads to
  const isHome=(board,[i,j])=>[board.round,board.cross].findIndex(h=>h[0]===i && h[1]===j);
  function lanes(s,board,extra=0) {
    const w=s.channel/2+extra,list=[];
    for (const [i,j,d] of board.streets) { const [x,y]=at(s,i,j); list.push(d?rect(x-w,y-s.P,x+w,y):rect(x,y-w,x+s.P,y+w)); }
    for (let j=0;j<s.N;j++) for (let i=0;i<s.N;i++) if (used(board,[i,j])) list.push(move(square(w,.6,3),...at(s,i,j)));
    return union(...list);
  }
  // One window over every place beside a channel where the slab can cover a bar.
  // The boards never have a bar under the closed side of a home.
  function windows(s,board) {
    const list=[],bar=(x,y,d)=>board.walls.some(w=>w[2]===d && (w[0]===x || w[0]===x+1) && (w[1]===y || w[1]===y+1));
    for (let j=0;j<s.N;j++) for (let i=0;i<s.N;i++) {
      if (isHome(board,[i,j])>=0) continue;
      const way=open(board,[i,j]);
      sides.forEach((d,k)=>{
        if (way[k]) return;
        const n=[i+d[0],j-d[1]],inside=n[0]>=0 && n[1]>=0 && n[0]<s.N && n[1]<s.N;
        if (inside && (isHome(board,n)>=0 || k===1 || k===3)) return;
        if (!bar(i-(k===1),j-(k===2),k>>1) || !used(board,[i,j]) && !(inside && used(board,n))) return;
        list.push(move(toward(d,s.P/2-s.win,s.P/2+s.win,s.P*.28,1.2),...at(s,i,j)));
      });
    }
    return union(...list);
  }
  const plan=s=>union(square(s.blk,6,6),box(-s.reach,-s.arm,s.reach,s.arm,3),box(-s.arm,-s.reach,s.arm,s.reach,3));

  function bars(s,board) {
    const list=board.walls.map(([a,b,d])=>{ const [x,y]=cell(s,a,b),h=s.P/2,l=s.barLong/2; return d?box(x-l,y-h-1.5,x+l,y-h+1.5,1.2,3):box(x+h-1.5,y-l,x+h+1.5,y+l,1.2,3); });
    const slabs=[{region:square(s.out,6,6),z0:0,z1:H.plate,c0:.5}];
    for (const [x,y] of corners) slabs.push({region:peg(x*s.post,y*s.post),z0:1,z1:H.plate+H.peg,c1:.6});
    if (list.length) slabs.push({region:union(...list),z0:1,z1:H.bar,c1:.5});
    return {mesh:S.stack(slabs),list};
  }
  function base(s,list) {
    const plate=square(s.out,6,6),holes=corners.map(([x,y])=>hex(x*s.post,y*s.post,pegW+2*snug)),z=H.plate,w=s.slot;
    const ring=difference(plate,square(s.open,6,6),...holes),slots=[rect(-200,-w,200,w),rect(-w,-200,w,200)];
    // The first two layers stand back, so a fat first layer cannot close a slit.
    const slabs=[{region:difference(plate,...corners.map(([x,y])=>hex(x*s.post,y*s.post,pegW+2*snug+.7)),...list.map(r=>offset(r,.5,8))),z0:0,z1:.4},
      {region:difference(plate,...holes,...list.map(r=>offset(r,.2,8))),z0:.4,z1:H.floor},
      {region:ring,z0:H.floor-.5,z1:H.under-z},{region:difference(ring,...slots),z0:H.floor-.5,z1:H.lid-z}],creases=[];
    for (const [x,y] of sides) {
      const cx=x*s.mid,cy=y*s.mid,f=cone(cx,cy,.8,1.7,H.hop);
      slabs.push({region:disc(cx,cy,1.7,16),z0:H.under-z-1,z1:(a,b)=>H.under-z+f(a,b)}); creases.push(ringOf(cx,cy,.8,16));
    }
    return S.stack(slabs,{creases});
  }
  function block(s,board) {
    const all=plan(s),ch=lanes(s,board),win=windows(s,board),T=H.slab,creases=[],pits=[],grooves=[];
    const pockets=[0,1].map(k=>move(figure(s,k,s.wall+snug),...at(s,...(k?board.cross:board.round))));
    for (const [x,y] of sides) for (const u of [-1,1]) for (const v of [-1,1]) { const r=s.mid+u*s.P/2; pits.push(x?[x*r,v*s.P/2]:[v*s.P/2,y*r]); }
    for (const d of sides) for (const k of s.P<16?[0,1]:[0,1,2]) { const a=s.reach-4.6-4*k,b=a+1.6,w=s.arm-3; grooves.push(d[0]?rect(Math.min(a*d[0],b*d[0]),-w,Math.max(a*d[0],b*d[0]),w):rect(-w,Math.min(a*d[1],b*d[1]),w,Math.max(a*d[1],b*d[1]))); }
    const discs=pits.map(([x,y])=>disc(x,y,2.1,12)),body=difference(all,ch,win),solid=difference(body,...discs);
    const slabs=[{region:difference(offset(all,-.4,8),lanes(s,board,.4),win,...discs),z0:0,z1:.4},{region:solid,z0:.4,z1:T-H.home}];
    pits.forEach(([x,y],i)=>{ const f=facet(x,y,1.5,2.1,.6,12); slabs.push({region:discs[i],z0:f,z1:T-H.home}); creases.push(ringOf(x,y,1.5,12),...ringOf(x,y,1.5,12).slice(1).map(([a,b])=>[[a,b],[x+1.4*(a-x),y+1.4*(b-y)]])); });
    slabs.push({region:difference(body,...pockets,...grooves),z0:T-H.home-.5,z1:T,c1:.6,rim:[...difference(all,ch,...pockets)]});
    slabs.push({region:union(...grooves),z0:T-H.home-.5,z1:T-.9});
    return S.stack(slabs,{creases});
  }
  function rim(s) {   // printed top face down, pegs up
    const ring=difference(square(s.out,6,6),square(s.open,6,6)),slabs=[{region:ring,z0:0,z1:H.rim,c0:.8}];
    for (const [x,y] of corners) slabs.push({region:peg(x*s.post,y*s.post),z0:H.rim-.5,z1:H.rim+H.peg,c1:.6});
    return S.stack(slabs);
  }
  // The outline of a knob, made wider by `more`: a disc or a cross.
  const figure=(s,k,more)=>k?cross(s.crossA,s.crossW+2*more):disc(0,0,s.round+more,48);
  // A home is a socket in the shape of its knob, with a hole for the neck.
  function home(s,board,k) {
    const way=open(board,k?board.cross:board.round),w=s.channel/2+.3,outline=figure(s,k,s.wall);
    const cut=[square(w,.6,3),...sides.filter((d,q)=>way[q]).map(d=>toward(d,0,40,w,.1))],tip=s.crossA+(s.crossW/2+s.wall+snug-.25)*Math.SQRT1_2;
    const ribs=k?corners.map(([x,y])=>disc(x*tip,y*tip,.35,10)):sides.filter((d,q)=>!way[q]).map(d=>rib(0,0,d,s.round+s.wall));
    return S.stack([{region:difference(outline,...cut),z0:0,z1:H.home-H.sink,c0:.5},{region:difference(union(outline,...ribs),figure(s,k,s.fit),...cut),z0:.5,z1:H.home-.4},{region:difference(outline,figure(s,k,s.fit),...cut),z0:.5,z1:H.home,c1:.4}]);
  }
  function foot(s) {
    const h=(s.P-s.bar)/2-s.c,n=s.channel/2-s.c,neck=H.foot+H.slack+H.slab+.05;
    return S.stack([{region:square(h,1.5,5),z0:0,z1:H.foot,c0:.4,c1:.4},{region:square(n,.8,3),z0:1,z1:neck},
      {region:union(square(s.pin,.5,3),...sides.map(d=>rib(0,0,d,s.pin))),z0:neck-1,z1:neck+H.peg,c1:.6}]);
  }
  function knob(s,k) {   // a round button and a cross
    const body=k?cross(s.crossA,s.crossW):disc(0,0,s.round,48),top=k?body:disc(0,0,s.round-.8,48),hole=square(s.pin+snug,.5,3),z=H.peg+.6;
    const slabs=[{region:difference(body,hole),z0:0,z1:k?z:3,c0:.4,rim:body,...(k?{}:{c1:.6})},{region:difference(top,hole),z0:1,z1:z},{region:top,z0:z,z1:H.knob,c1:1.3}];
    return S.stack(slabs);
  }
  // Every part where it stands at the start.
  function parts(s,board,start) {
    const {colors,dark}=PuzzleLab,list=[];
    const put=(name,mesh,color,[x,y,z],invert=false)=>{
      const b=G.bounds(mesh.v),c=b.lo.map((q,i)=>q+b.size[i]/2);
      list.push(G.part(name,mesh,color,[x+c[0],y+(invert?-c[1]:c[1]),z+(invert?-c[2]:c[2])],0,invert));
    };
    const [bx,by]=[(start.u-.5)*s.P,-(start.v-.5)*s.P],low=bars(s,board);
    put("Bars",low.mesh,dark,[0,0,0]); put("Frame",base(s,low.list),light,[0,0,H.plate]);
    put("Slab",block(s,board),colors[1],[bx,by,H.under]); put("Rim",rim(s),dark,[0,0,H.lid+H.rim],true);
    for (const [k,name,color] of [[0,"Round",colors[0]],[1,"Cross",colors[3]]]) {
      const [x,y]=at(s,...(k?board.cross:board.round)),[kx,ky]=at(s,...(k?start.s:start.r));
      put(name+" home",home(s,board,k),color,[bx+x,by+y,H.deck-H.home]);
      put(name+" foot",foot(s),color,[bx+kx,by+ky,H.under-H.slack-H.foot]);
      put(name+" knob",knob(s,k),color,[bx+kx,by+ky,H.deck+.05]);
    }
    return list;
  }
  // Two groups of parts, each of which fits on one plate of 220 x 220 mm.
  const plates=parts=>[p=>/Bars|Frame|Rim/.test(p.name),p=>!/Bars|Frame|Rim/.test(p.name)].map(f=>G.plate(parts.filter(f),4));
  // What a player can look down through: channels and windows.
  const openings=(s,board)=>union(lanes(s,board),windows(s,board));
  globalThis.GiveWayMesh={H,sizes,at,cell,parts,plates,openings};
  if (typeof module==="object" && module.exports) module.exports=globalThis.GiveWayMesh;
})();
