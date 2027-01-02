// Loom as a toy, in two pictures: a fish has to get past three floats and into its pond.
//   node lab/loom/picture.js [folder]      writes start.png and win.png, here by default
//
// The mazes are dealt cards, and every part stands where a solution puts it. The code looks for the
// position in which a wall really rests against a leg. Only drawn, and not printable yet:
// - The rods run through solid floats and posts. Real rods are round with a flat underneath, and the
//   holes of floats and posts have the same flat. So a float slides, but it can neither turn nor
//   lift its leg over a wall.
// - The lips of the banks, which hold the fish down, have a flat underside and need a slope.
// - A ball needs a small flat to stand on while it prints. Second colours and eyes need a change of filament.
// - Nothing here has been through the checker for solid parts.
(() => {
"use strict";
const fs=require("node:fs"), path=require("node:path");
const {deal}=require("./loom.js"), {shot}=require("./daylight.js");
const {disc,rect,union,difference,offset,stack,distance}=PuzzleSolid;
const R=LoomRules, {range}=R, P=9.5, rows=5, body=7, head=2, tail=1, N=head+body+tail;
const lane=3.5, base=1.2, thick=4, half=26.2;               // half lane, floor, height and half width of a fish
const floor=2.2, axis=22.5, ball=7.8, pin=2.8;                // frame floor, height of the rods, float and its leg

// ---- The fish as a card ----------------------------------------------------

// Head and tail lengthen the way in and the way out. They add no choice.
function dress(map) {
  const {length:L,across,down}=R.roads(map), A=new Uint8Array(rows*(N+1)), D=new Uint8Array((rows-1)*N);
  for (const r of range(rows)) {
    for (const e of range(N+1)) A[r*(N+1)+e]=across[r*(L+1)+Math.max(0,Math.min(L,e-head))];
    if (r<rows-1) for (const k of range(L)) D[r*N+head+k]=down[r*L+k];
  }
  return R.draw({length:N,rows,across:A,down:D});
}
// Mouth and tail are in the middle row. The two last corners of the body carry no lane, so that the fish is round there.
const solid=[body-1,rows*body-1];
function fish(seed,pushes) {
  const card=deal({beads:3,pushes,columns:body,rows,doors:[[2],[2]],solid,calm:60,dress},PuzzleLab.random(seed));
  const p=R.weave(card), G=R.graph(p), moves=R.solve(p,G), states=[p.start];
  for (const [i,,to] of moves) states.push(states.at(-1).map((v,k)=>k===i?to:v));
  return {...card,seed,pushes:moves.length,positions:G.size,states};
}
// The floats whose legs have a wall right behind them, so that the fish cannot swim on.
function held({map,rods},at) {
  const {length:L,across}=R.roads(map);
  return range(rods.length).filter(i=>{ const e=at[0]-rods[i]; return e>=0 && e<=L && !across[at[i+1]*(L+1)+e]; });
}

// ---- Shapes ----------------------------------------------------------------
// A fish lies with column k at x = -P*k, head to the right, row 0 nearest to the viewer.

const X=k=>-k*P, Y=r=>(r-(rows-1)/2)*P, nose=6.4, fin=X(N-1)-20;
const arc=(x,y,rx,ry,from,to,n=24)=>range(n+1).map(i=>{ const a=(from+(to-from)*i/n)*Math.PI/180; return [x+rx*Math.cos(a),y+ry*Math.sin(a)]; });
const bend=(a,b,c,d,n=12)=>range(n+1).map(i=>{ const t=i/n,s=1-t; return [0,1].map(q=>s*s*s*a[q]+3*s*s*t*b[q]+3*s*t*t*c[q]+t*t*t*d[q]); });
const outline=(()=>{
  const b=X(head+body-1), z=X(N-1);                         // last column of the body and of the tail
  const top=[...arc(X(head),0,nose-X(head),half,13,90),...arc(b+P,half-16,16,16,90,168),
    ...bend([b-6.2,13.5],[b-7,11],[b-8,10],[b-10.5,10]),...bend([b-10.5,10],[b-16,10],[b-20,16],[b-24.5,21.6]),
    ...arc(z-17,half-6.4,3,3,50,185,14),...bend([fin,19.4],[fin+3.4,13],[fin+5.4,7],[fin+5.6,0])];
  const mouth=union(disc(0,0,lane,40),[[[0,lane],[0,-lane],[18,-lane-8],[18,lane+8]]]);
  return difference([[...top,...top.map(([x,y])=>[x,-y]).reverse()]],mouth);
})();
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
const walls=map=>difference(outline,lanes(map));             // what a leg can run into
function round(name,color,[x,y,z],r,n=40) {                 // a ball
  const v=[], f=[], m=n/2;
  for (const i of range(m+1)) for (const j of range(n)) { const a=Math.PI*i/m,b=2*Math.PI*j/n; v.push([x+r*Math.sin(a)*Math.cos(b),y+r*Math.sin(a)*Math.sin(b),z+r*Math.cos(a)]); }
  for (const i of range(m)) for (const j of range(n)) { const a=i*n+j,b=i*n+(j+1)%n; f.push([a,a+n,b+n],[a,b+n,b]); }
  return {name,color,v,f};
}
function bar(name,color,from,to,r,n=32) {                   // a round bar between two points, upright or along y
  const up=to[2]!==from[2], v=[], f=[];
  for (const p of [from,to]) for (const j of range(n)) { const a=2*Math.PI*j/n,c=r*Math.cos(a),s=r*Math.sin(a); v.push(up?[p[0]+c,p[1]+s,p[2]]:[p[0]+s,p[1],p[2]+c]); }
  for (const j of range(n)) { const b=(j+1)%n; f.push([j,b,n+b],[j,n+b,n+j]); if (j>1) f.push([0,j,j-1],[n,n+j-1,n+j]); }
  return {name,color,v,f};
}
const join=(a,b)=>({...a,v:[...a.v,...b.v],f:[...a.f,...b.f.map(t=>t.map(i=>i+a.v.length))]});
const slabs=(name,color,list)=>({name,color,...stack(list)});
// Lay a flat part down: turned by some degrees, then moved.
const lay=(part,[x,y,z],turn=0)=>{ const c=Math.cos(turn*Math.PI/180),s=Math.sin(turn*Math.PI/180); return {...part,v:part.v.map(([a,b,h])=>[x+a*c-b*s,y+a*s+b*c,z+h])}; };

function fishParts(name,{map},[low,high]) {
  // One solid. Everything above the floor of the lanes gets the second colour, as after a change of filament.
  const all=slabs(name,low,[{region:outline,z0:0,z1:base},{region:walls(map),z0:base,z1:thick}]), tall=t=>t.some(i=>all.v[i][2]>base+.01);
  return [{...all,f:all.f.filter(t=>!tall(t))},{...all,name:name+" walls",color:high,f:all.f.filter(tall)},
    slabs(name+" eye","#ffffff",[{region:disc(-7.5,14,5.6,48),z0:thick,z1:thick+.15}]),
    slabs(name+" pupil","#1c2733",[{region:disc(-6.3,14,3.3,40),z0:thick+.15,z1:thick+.3}]),
    slabs(name+" glint","#ffffff",[{region:disc(-5.3,15.3,1,24),z0:thick+.3,z1:thick+.4}])];
}
// A long soft hump over a region, like a worn pebble.
const hump=(region,z0,z1,r)=>{ const d=distance(region); return {region,z0,z1:(x,y)=>z1-r+Math.sqrt(Math.max(0,r*r-(r-Math.min(r,d(x,y)))**2)),step:.7}; };
const pill=(x0,y0,x1,y1,r)=>offset(rect(x0+r,y0+r,x1-r,y1-r),r,48);

const colors={bank:"#8fcf63",water:"#a3def3",deep:"#58b1e0",float:"#ee3a2c",white:"#fffdf7",post:"#e8b06a",rod:"#b9773c"};
const coats=[["#e69317","#ffd93d"],["#f0a3bf","#f7b9cf"],["#b9a5e0","#cabaea"],["#f3b487","#f9c7a1"]];

function frame(rods) {
  const x0=-15, x1=rods.at(-1)*P+15, side=31.6, parts=[slabs("River",colors.water,[{region:pill(x0,-36,x1,36,13),z0:0,z1:floor}])];
  for (const s of [-1,1]) {
    const strip=(a,b)=>s>0?pill(x0+1,a,x1-1,b,4.2):pill(x0+1,-b,x1-1,-a,4.2);
    parts.push(slabs("Bank",colors.bank,[{region:strip(26.8,35.6),z0:floor,z1:6.6},hump(strip(25,35.6),6.6,10.2,3.6)]));
    for (const r of rods) parts.push(join(bar("Post",colors.post,[r*P,s*side,8],[r*P,s*side,axis],3),round("Post",colors.post,[r*P,s*side,axis],4.4)));
  }
  for (const r of rods) parts.push(bar("Rod",colors.rod,[r*P,-side,axis],[r*P,side,axis],2.3));
  return parts;
}
// The pond: a shore that follows the fish like a puddle, and a hollow in the water that only a fish fits.
function pond([x,y]) {
  const blob=offset(offset(outline,24),-24), ring=r=>offset(blob,r,64), water=ring(5);
  return [slabs("Pond",colors.deep,[{region:ring(7),z0:0,z1:1}]),
    slabs("Water",colors.water,[{region:difference(water,offset(outline,.7)),z0:1,z1:4.6}]),
    slabs("Shore",colors.bank,[hump(difference(ring(8.5),water),0,6.8,2.5)])].map(p=>lay(p,[x-(nose+fin)/2,y,0]));
}
// A fishing float: red crown, white belly, and a white leg that stands in the lane.
function float(i,x,y) {
  const all=round("Float "+i,colors.float,[x,y,axis],ball), low=t=>t.reduce((h,k)=>h+all.v[k][2],0)/3<axis;
  return [{...all,f:all.f.filter(t=>!low(t))},{...all,color:colors.white,f:all.f.filter(low)},bar("Leg "+i,colors.white,[x,y,floor+base+.3],[x,y,axis],pin)];
}

// ---- The scene -------------------------------------------------------------

// at is a position: the stop of the fish, then the row of every float. A fish that is held has been pushed until
// the wall touches the leg. Spare fish lie in a fan: [x,y,z,turn].
const spot=[[105,80,0,8],[95,103,4,37],[75,119,8,66]];
function scene(cards,at) {
  const [card,...spare]=cards, {rods}=card, far=rods.at(-1)*P+97;
  const home=at[0]>N+rods.at(-1), where=home?[far-(nose+fin)/2,0,1]:[(at[0]-1)*P+(held(card,at).length?lane-pin:0),0,floor];
  return [...frame(rods),...pond([far,0]),...rods.flatMap((r,i)=>float(i+1,r*P,Y(at[i+1]))),
    ...spare.flatMap((c,i)=>{ const [x,y,z,turn]=spot[i], t=turn*Math.PI/180, m=(nose+fin)/2; return fishParts("Spare "+(i+1),c,coats[i+1]).map(p=>lay(p,[x-m*Math.cos(t),y-m*Math.sin(t),z],turn)); }),
    ...fishParts("Fish",card,coats[0]).map(p=>lay(p,where))];
}
// Seen from further left, every rod would hide the wall that stops its own leg.
const camera={look:[67,21,0],tilt:42,yaw:-35,away:700,scale:4.75,width:1200,height:800,sun:[.62,-.22,.75],table:"#ece6da"};
module.exports={fish,held,walls,scene,camera,P,Y,lane,pin};
if (require.main===module) {
  const folder=process.argv[2]||__dirname, cards=[[6,28],[7,24],[11,24],[3,24]].map(([seed,pushes])=>fish(seed,pushes)), [card]=cards;
  // The first position with the nose out of the frame and a wall against a leg that the front bank does not hide.
  const n=card.states.findIndex((at,k)=>k && at[0]>card.states[k-1][0] && (at[0]-1)*P+nose>card.rods.at(-1)*P+15 && held(card,at).some(i=>at[i+1]>0)), at=card.states[n];
  for (const [name,s] of [["start",at],["win",card.states.at(-1)]]) fs.writeFileSync(path.join(folder,name+".png"),shot(scene(cards,s),camera));
  console.log("Start: "+n+" of "+card.pushes+" pushes done, float "+held(card,at).map(i=>i+1).join(" and ")+" holds the fish. Win: all pushes done.");
}
})();
