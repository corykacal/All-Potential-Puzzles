// The fish of Loom: a flat card with a maze of lanes in it, drawn as a fish. Nothing here reads files,
// so a web page can use it. Load rules.js and loom.js first.
//
// A fish lies with column k at x = -P*k, head to the right, row 0 nearest to the viewer. Head and tail
// lengthen the way in and the way out and add no choice. Behind the body it gets narrow all at once:
// there, at the shoulders, a flap drops in behind a fish that has been pushed in as far as the lock.
// One to four grooves across the tail show how hard a fish is.
(() => {
  "use strict";
  if (typeof require==="function") {
    if (!globalThis.PuzzleSolid) require("../../docs/solid.js");
    if (!globalThis.LoomRules) require("./rules.js");
  }
  const {disc,rect,union,difference,offset}=PuzzleSolid, R=LoomRules, {range}=R;
  const P=9.5, rows=5, head=2, body=7, tail=1, N=head+body+tail, lane=3.5;   // lane is half a lane
  const pin=c=>lane-3*c;                                    // half a leg, for a gap of c per side
  const lock=5, rods=[0,2,4];
  const X=k=>-k*P, Y=r=>(r-(rows-1)/2)*P;
  const half=26.2, shoulder=X(head+body-1)+3.5, neck=16, step=17;            // half width, end of the body, half width behind it
  const nose=6.4, fin=X(N-1)-20;

  // Lengthen a maze of seven columns to a fish.
  function dress(map) {
    const {length:L,across,down}=R.roads(map), A=new Uint8Array(rows*(N+1)), D=new Uint8Array((rows-1)*N);
    for (const r of range(rows)) {
      for (const e of range(N+1)) A[r*(N+1)+e]=across[r*(L+1)+Math.max(0,Math.min(L,e-head))];
      if (r<rows-1) for (const k of range(L)) D[r*N+head+k]=down[r*L+k];
    }
    return R.draw({length:N,rows,across:A,down:D});
  }

  const arc=(x,y,rx,ry,from,to,n=24)=>range(n+1).map(i=>{ const a=(from+(to-from)*i/n)*Math.PI/180; return [x+rx*Math.cos(a),y+ry*Math.sin(a)]; });
  const bend=(a,b,c,d,n=12)=>range(n+1).map(i=>{ const t=i/n,s=1-t; return [0,1].map(q=>s*s*s*a[q]+3*s*s*t*b[q]+3*s*t*t*c[q]+t*t*t*d[q]); });
  const outline=(()=>{
    const top=[...arc(X(head),0,nose-X(head),half,13,90),...arc(shoulder+1.5,half-1.5,1.5,1.5,90,180,6),
      ...arc(shoulder-1,step,1,1,0,-90,6),...bend([shoulder-4,neck],[shoulder-9,neck],[shoulder-9,8],[shoulder-14,8]),
      ...bend([shoulder-14,8],[shoulder-20,8],[shoulder-22,12],[shoulder-27,15.3]),...arc(fin+4,13,2.6,2.6,75,180,8),...bend([fin+1.4,12],[fin+3,9],[fin+4,6],[fin+4,0])];
    const mouth=union(disc(0,0,lane,40),[[[0,lane],[0,-lane],[18,-lane-8],[18,lane+8]]]);
    return difference([[...top,...top.map(([x,y])=>[x,-y]).reverse()]],mouth);
  })();
  const eye=disc(-6.5,13.5,2.6,40);
  const stripes=n=>range(n).map(i=>rect(X(N-1)-7.3-3.6*i,-30,X(N-1)-5.5-3.6*i,30));

  // Open lanes with round ends and round wall corners.
  function lanes(map) {
    const {across,down}=R.roads(map), list=[];
    const on=(r,k)=>k<N-1 && across[r*(N+1)+k+1], up=(r,k)=>r<rows-1 && down[r*N+k];
    for (const r of range(rows)) for (const k of range(N)) {
      const x=X(k), y=Y(r);
      if (across[r*(N+1)+k] || across[r*(N+1)+k+1] || up(r,k) || r && down[(r-1)*N+k]) list.push(disc(x,y,lane,32));
      if (on(r,k) || k===N-1 && across[r*(N+1)+N]) list.push(rect(x-(k<N-1?P:30),y-lane,x,y+lane));
      if (up(r,k)) list.push(rect(x-lane,y,x+lane,y+P));
      if (on(r,k) && up(r,k) && r<rows-1 && on(r+1,k) && up(r,k+1)) list.push(rect(x-P,y,x,y+P));
    }
    return offset(offset(union(...list),1),-1);
  }
  const walls=map=>difference(outline,lanes(map));           // what a leg can run into
  const top=({map,stripes:n=0})=>difference(walls(map),eye,...stripes(n));   // the same with eye and grooves

  // The floats whose legs have a wall right behind them, so that the fish cannot swim on.
  function held({map,rods},at) {
    const {length:L,across}=R.roads(map);
    return range(rods.length).filter(i=>{ const e=at[0]-rods[i]; return e>=0 && e<=L && !across[at[i+1]*(L+1)+e]; });
  }

  // ---- Dealing ---------------------------------------------------------------

  // Mouth and tail are in the middle row, which stays open as far as a fish is pushed in at the start.
  // The two last corners of the body carry no lane. The flap needs that room.
  const middle=(rows-1)/2, solid=[body-1,rows*body-1], keep=range(lock-1-head).map(k=>middle*(body+1)+k+1);
  const wish=pushes=>({beads:rods.length,pushes,columns:body,rows,doors:[[middle],[middle]],solid,keep,lock,calm:60,dress});
  /** A dealt fish with one shortest way out. states[0] is the locked start. */
  function fish(seed,pushes,stripes=1) {
    const card=Loom.deal(wish(pushes),PuzzleLab.random(seed)), p=R.weave(card), G=R.graph(p), path=R.solve(p,G), states=[p.start];
    for (const [i,,to] of path) states.push(states.at(-1).map((v,k)=>k===i?to:v));
    return {...card,seed,stripes,pushes:path.length,positions:G.size,states};
  }

  globalThis.LoomFish={P,rows,head,body,tail,N,lane,pin,lock,rods,X,Y,half,shoulder,neck,step,nose,fin,dress,outline,eye,lanes,walls,top,held,wish,fish};
  if (typeof module==="object" && module.exports) module.exports=globalThis.LoomFish;
})();
