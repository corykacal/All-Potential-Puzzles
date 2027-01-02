// Solid parts of Crosstown in millimetres. See README.md for the stack of layers.
(() => {
  "use strict";
  const G=PuzzleGeometry,S=PuzzleSolid,range=n=>Array.from({length:n},(_,i)=>i);
  const foot=2.7,collar=4.2,cap=5,rail=4.9,rib=2.4,bar=4;
  const Z={tile:2,floor:3.6,top:6.8,deck:7,low:8.8,mid:13,high:13.2,cap:17.6,end:19};

  function sizes(n,k,P,c) {
    const reach=(n-1)/2*P,slot=reach+foot+c,half=slot+rail,wall=P-2*foot-2*(c+.15);
    const Q=2*(half+c-.05)+3.4,tile=Math.min(n*P+7,Q-4),edge=(k-1)/2*Q,inner=edge+half+c-.05,frame=inner+10;
    return {P,c,reach,slot,half,wall,Q,tile,edge,inner,frame,at:range(k).map(i=>(i-(k-1)/2)*Q)};
  }
  const star=r=>[range(10).map(i=>{ const a=Math.PI*(i/5+.5),q=i%2?r*.62:r; return [q*Math.cos(a),q*Math.sin(a)]; })];
  const round=(x0,y0,x1,y1,r)=>S.offset(S.rect(x0+r,y0+r,x1-r,y1-r),r,24);

  // mark: 1 and up pips along the edge that was up before the tile was turned.
  function tile(t,n,d,mark) {
    const {P,wall,tile:T}=d,at=i=>(i-n/2)*P,h=T/2,inside=n*P/2-wall/2,lines=[];
    for (let y=1;y<n;y++) for (let x=1;x<n;x++) lines.push([[at(x),at(y)]]);
    for (let y=0;y<n;y++) for (let x=0;x<n;x++) {
      if (x<n-1 && t.right[y*n+x]) lines.push([[at(x+1),at(y)],[at(x+1),at(y+1)]]);
      if (y<n-1 && t.up[y*n+x]) lines.push([[at(x),at(y+1)],[at(x+1),at(y+1)]]);
    }
    const plate=round(-h,-h,h,h,1.5),rim=S.difference(plate,S.rect(-inside,-inside,inside,inside));
    const walls=S.union(rim,S.stroke(lines,wall,24)),y=(h+inside)/2;
    const pips=range(mark).map(i=>S.disc((i-(mark-1)/2)*3.4,y,1,16));
    const low=S.difference(plate,star(foot+c0(d)+.25));
    return S.layers([{region:low,z0:0,z1:1.6},{region:walls,z0:1.6,z1:4.2},{region:pips.length?S.difference(walls,...pips):walls,z0:4.2,z1:4.8}]);
  }
  const c0=d=>Math.min(.5,d.c+.15);

  function tray(d) {
    const out=d.frame+.3+2,lip=d.frame+.3,w=d.tile/2+.3;
    const wells=d.at.flatMap(x=>d.at.map(y=>S.rect(x-w,y-w,x+w,y+w))),base=round(-out,-out,out,out,4);
    const holes=d.at.flatMap(x=>d.at.map(y=>S.disc(x-d.tile/4,y-d.tile/4,6,40)));
    const body=S.difference(base,...wells),inner=d.edge+w;
    return S.layers([{region:S.difference(base,...holes),z0:0,z1:Z.tile},{region:body,z0:Z.tile,z1:Z.top},
      {region:S.difference(base,S.rect(-inner,-inner,inner,inner)),z0:Z.top,z1:Z.deck},
      {region:S.difference(base,S.rect(-lip,-lip,lip,lip)),z0:Z.deck,z1:8.4},
      // The rim stands taller wherever no column bar comes out.
      {region:S.difference(base,S.rect(-lip,-lip,lip,lip),S.rect(-d.inner-.5,-out-1,d.inner+.5,0)),z0:8.4,z1:12.6}]);
  }

  // One half of the deck as printed: a plate with windows, and channel walls along y.
  // Turned over about the line y=-x it becomes the other half, with channels along x.
  function deck(d,n) {
    const F=d.frame,plate=round(-F,-F,F,F,2),w=d.half-2.4,g=d.half+d.c-.05;
    const windows=d.at.flatMap(x=>d.at.map(y=>S.rect(x-w,y-w,x+w,y+w)));
    const channels=d.at.map(x=>S.rect(x-g,-F-1,x+g,F+1));
    const notches=d.at.flatMap(x=>[-1,1].flatMap(side=>range(n).map(i=>{
      const y=(i-(n-1)/2)*d.P,e=x+side*g; return [[[e-side*.5,y-2],[e-side*.01,y-2],[e+side*.8,y-.9],[e+side*.8,y+.9],[e-side*.01,y+2],[e-side*.5,y+2]]];
    })));
    const q=F-5,a=1.85,pins=[[q,q],[q+a,-q+a],[-q+a,q+a]],holes=[[-q,-q],[q-a,-q-a],[-q-a,q-a]];
    const walls=S.difference(plate,...channels,...notches),bored=S.difference(walls,...holes.map(([x,y])=>S.disc(x,y,1.75,32)));
    return S.layers([{region:S.difference(plate,...windows),z0:0,z1:1.6},{region:walls,z0:1.6,z1:2.6},{region:bored,z0:2.6,z1:6},
      ...pins.map(([x,y])=>({region:S.disc(x,y,1.7,32),z0:6,z1:9}))]);
  }

  // A bar lies along x with its grip at +x. Its slots stand across it, one for each maze.
  function slider(d) {
    const h=d.half,s=d.slot,end=-d.edge-foot-d.c-rib,grip=d.frame+.3+2+d.reach+1,tip=grip+15,cross=foot+d.c;
    const ribs=d.at.map(x=>S.difference(S.rect(x-cross-rib,-s-1,x+cross+rib,s+1),S.rect(x-cross,-s,x+cross,s)));
    const rails=[S.rect(end,s,tip-6,h),S.rect(end,-h,tip-6,-s)];
    const handle=S.difference(round(grip-4,-h,tip,h,4),S.stroke([[grip+5.5,-8],[grip+5.5,8]],9,32));
    // A springy finger in each rail carries the bump that clicks into the deck.
    const cuts=[-1,1].map(q=>[[[-17,q*(h-2.3)],[2.5,q*(h-2.3)],[2.5,q*(h+1)],[1.3,q*(h+1)],[1.3,q*(h-1.3)],[-17,q*(h-1.3)]]]);
    const bumps=[-1,1].map(q=>{ const b=h+d.c-.05; return [[[-1.9,q*(h-.4)],[1.3,q*(h-.4)],[1.3,q*h],[.5,q*(b+.55)],[-.5,q*(b+.55)],[-1.9,q*h]]]; });
    const flat=S.union(S.difference(S.union(...rails,...ribs,handle),...cuts),...bumps);
    return S.layers([{region:flat,z0:0,z1:bar}]);
  }

  const turned=rings=>{ // rings of [radius,z] from the bottom up, closed at both ends
    const N=40,v=[],f=[]; rings.forEach(([r,z])=>range(N).forEach(i=>v.push([r*Math.cos(G.tau*i/N),r*Math.sin(G.tau*i/N),z])));
    for (let k=0;k<rings.length-1;k++) for (let i=0;i<N;i++) { const a=k*N+i,b=k*N+(i+1)%N; f.push([a,b,b+N],[a,b+N,a+N]); }
    const lo=v.push([0,0,rings[0][1]])-1,hi=v.push([0,0,rings[rings.length-1][1]])-1,t=(rings.length-1)*N;
    for (let i=0;i<N;i++) f.push([lo,(i+1)%N,i],[hi,t+i,t+(i+1)%N]);
    return {v,f};
  };
  // Printed upside down: the foot that walks the maze is on top.
  const peg=()=>{ const top=21.6; return turned([[foot-.3,0],[foot,.3],[foot,top-8.7],[collar,top-7.2],[collar,top-7],[foot,top-7],[foot,top-4.2],[foot-.4,top-3.8]]); };
  const knob=()=>S.stack([{region:S.difference(S.disc(0,0,cap,48),S.disc(0,0,foot+.02,40)),z0:0,z1:4.2},{region:S.disc(0,0,cap,48),z0:4.2,z1:6.2,c1:1.4}]);

  function parts({board,n,k,pitch,clearance,names,start,marks}) {
    const d=sizes(n,k,pitch,clearance),list=[],[amber,blue,teal,red]=PuzzleLab.colors;
    // Stand a mesh drawn about the origin at (x,y) with its printed floor at z.
    const add=(name,mesh,color,[x,y,z],rotate=0,invert=false)=>{
      const {lo,size}=G.bounds(mesh.v),c=Math.cos(rotate),s=Math.sin(rotate);
      const mx=lo[0]+size[0]/2,my=(lo[1]+size[1]/2)*(invert?-1:1);
      list.push(G.part(name,mesh,color,[x+mx*c-my*s,y+mx*s+my*c,z+size[2]/2],rotate,invert));
    };
    add("Tray",tray(d),amber,[0,0,0]);
    for (let r=0;r<k;r++) for (let c=0;c<k;c++) add("Tile "+(r*k+c+1),tile(board[r*k+c],n,d,r*k+c+1),"#ece7da",[d.at[c],d.at[r],Z.tile]);
    const half=deck(d,n);
    add("Deck bottom",half,PuzzleLab.dark,[0,0,Z.deck]);
    const rod=slider(d),x=i=>(i-(n-1)/2)*pitch;
    for (let c=0;c<k;c++) add(names.bar(k+c),rod,teal,[d.at[c],x(start[k+c]),Z.low],-Math.PI/2);
    for (let r=0;r<k;r++) add(names.bar(r),rod,blue,[x(start[r]),d.at[r],Z.high]);
    add("Deck top",half,PuzzleLab.dark,[0,0,Z.mid-3],-Math.PI/2,true);
    for (let r=0;r<k;r++) for (let c=0;c<k;c++) {
      const p=[d.at[c]+x(start[r]),d.at[r]+x(start[k+c])];
      add(names.peg("Peg",r,c),peg(),red,[...p,3.8],0,true);
      add(names.peg("Cap",r,c),knob(),red,[...p,Z.cap]);
    }
    return list;
  }
  globalThis.CrosstownMesh={sizes,parts,Z};
  if (typeof module==="object" && module.exports) module.exports=globalThis.CrosstownMesh;
})();
