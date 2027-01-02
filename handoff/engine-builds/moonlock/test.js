// Tests for Moonlock. node lab/engine/moonlock/test.js
// The second solver is written from the rules in README.md. It works on strings of bites
// with a plain breadth-first search and shares no code with the engine.
"use strict";
const assert=require("node:assert"),{load,rigOf}=require("../load.js"),{straight,turn,resting}=require("../sweep.js"),{reach}=require("./tip.js");
let n=0; const test=(name,f)=>{ const t=Date.now(),note=f(); n++; console.log("ok  "+name+(note?": "+note:"")+" ("+(Date.now()-t)+" ms)"); };
const six=[0,1,2,3,4,5];

// A moon is a ring of six letters, read clockwise from the side that faces outward.
// b is a bite, w is whole. One click to the right moves the last letter to the front.
const click=s=>s[5]+s.slice(0,5), NEXT=2,LID=3,PREV=4;
const clockwise=bites=>six.map(k=>bites[(6-k)%6]?"b":"w").join("");
const letters=(moons,start)=>moons.map((b,i)=>{ let s=clockwise(b); for (let k=0;k<start[i];k++) s=click(s); return s; });
function second(moons) {
  const open=m=>m.every(s=>s[LID]==="b"), may=(m,i)=>m[(i+5)%6][NEXT]==="b" && m[(i+1)%6][PREV]==="b";
  let front=[moons]; const seen=new Set([moons.join()]);
  for (let d=0;front.length;d++) {
    if (front.some(open)) return d;
    const next=[];
    for (const m of front) for (const i of six) if (may(m,i)) for (let k=1,s=m[i];k<6;k++) {
      s=click(s); const q=m.slice(); q[i]=s; const key=q.join(); if (!seen.has(key)) { seen.add(key); next.push(q); }
    }
    front=next;
  }
  return null;
}
const {result}=load(__dirname,{seed:42,level:1}), rig=rigOf(result), K=globalThis.Moonlock, M=globalThis.MoonlockMesh;
const moons=result.layout.moons.map(m=>m.bites), start=result.layout.moons.map(m=>m.start);

test("A second solver finds the same shortest number of turns",()=>{
  assert.equal(second(letters(moons,start)),result.metric[0]); const seen=[];
  for (let level=0;level<4;level++) for (const seed of [3,8]) {
    const [a,b,f,w]=K.levels[level],g=K.search(a,b,f,w,seed); assert(g.deepest>=a && g.deepest<=b); assert.equal(second(letters(g.moons,g.start)),g.deepest); seen.push(g.deepest);
  }
  return seen.join(" ");
});
test("A known set takes eleven turns from its hardest start, out of 7475 positions",()=>{
  const r=K.explore(["100010","101011","110010","110010","100101","100110"].map(s=>K.views([...s].map(Number)))); assert.equal(r.deepest,11); assert.equal(r.count,7475);
});
test("Every listed set needs the number of turns it is listed under",()=>{
  let sets=0; for (const [turns,text] of Object.entries(K.rare)) for (const w of text.match(/.{6}/g)) { assert.equal(K.explore(K.named(w,sets%6,sets%2).map(K.views)).deepest,+turns,w); sets++; }
  return sets+" sets";
});
// The limit in limit.md: n moons need at most 4n - 5 turns. Here every set of a ring of
// four. limit(5) does the same for a ring of five, and takes longer. `by` lists the most
// turns by the number of two-sided moons, which limit.md puts at 2(n - 1) for one.
function limit(n) {
  const kinds=[1,3,5,7,9,11,13,15,21,23,27,31], P=Array.from({length:n},(_,i)=>6**i), N=6**n, all=P.map((_,i)=>i);
  const sees=kinds.map(b=>six.map(t=>(b>>(2+t)%6&1)|(b>>(3+t)%6&1)<<1|(b>>(4+t)%6&1)<<2)), set=Array(n).fill(0), queue=new Int32Array(N), by=Array(n+1).fill(0); let most=0,sets=0;
  do {
    if (set.some(k=>k<set[0])) continue;             // the same ring, turned
    const dist=new Int8Array(N).fill(-1), two=set.filter(k=>sees[k].some(v=>(v&5)===5)).length; let end=0; sets++;
    for (let s=0;s<N;s++) { const v=all.map(i=>sees[set[i]][Math.floor(s/P[i])%6]); if (v.every((x,i)=>x&2 && (x&4 || v[(i+1)%n]&1))) { dist[s]=0; queue[end++]=s; } }
    for (let h=0;h<end;h++) {
      const s=queue[h], t=P.map(p=>Math.floor(s/p)%6), shows=t.map((t,i)=>sees[set[i]][t]); most=Math.max(most,dist[s]); by[two]=Math.max(by[two],dist[s]);
      for (const i of all) if (shows[(i+n-1)%n]&4 && shows[(i+1)%n]&1) for (const k of six) { const r=s+(k-t[i])*P[i]; if (dist[r]<0) { dist[r]=dist[s]+1; queue[end++]=r; } }
    }
  } while (all.some(i=>{ set[i]=(set[i]+1)%12; return set[i]; }));
  return {most,sets,by};
}
test("No set of four moons needs more than 4 x 4 - 5 turns",()=>{ const r=limit(4); assert.equal(r.most,11); assert(r.by[0]===0 && r.by[1]<=6); return r.most+" turns, "+r.sets+" sets solved, most turns with 0 to 4 two-sided moons: "+r.by.join(", "); });
test("The solution wins, and the lid stays in until its last step",()=>{
  let s=rig.start; for (const id of rig.solution) { assert(!rig.won(s)); const m=rig.moves(s).find(m=>m.id===id); assert(m,id); s=m.to; } assert(rig.won(s));
});
test("A set with one unbitten moon can never open",()=>{ const m=letters(moons,start); m[2]="wwwwww"; assert.equal(second(m),null); });

// How long do lazy players take? One turns any free moon at random. The other turns a bite
// to the lid whenever a free moon can, and otherwise does something at random.
function lazy(V,from,rand,greedy,games=21,cap=3000) {
  const runs=[];
  for (let g=0;g<games;g++) {
    const o=[...from]; let turns=0,last=-1;
    while (turns<cap && !K.open(V,o)) {
      let f=six.filter(i=>K.free(V,o,i)); if (f.length>1) f=f.filter(i=>i!==last);
      const good=greedy && rand(4)?f.filter(i=>!(V[i][o[i]]&K.LID)):[], list=good.length?good:f, i=list[rand(list.length)];
      const to=six.filter(t=>t!==o[i] && (!good.length || V[i][t]&K.LID)); o[i]=to[rand(to.length)]; last=i; turns++;
    }
    runs.push(turns);
  }
  return runs.sort((a,b)=>a-b)[games>>1];
}
test("Lazy play takes hundreds of turns at every level",()=>{
  const middle=[]; for (let level=0;level<4;level++) { const all=[]; for (const seed of [1,2,3,4,5]) { const [a,b,f,w]=K.levels[level],g=K.search(a,b,f,w,seed); all.push(lazy(g.moons.map(K.views),g.start,PuzzleLab.random(seed),true)); } middle.push(all.sort((a,b)=>a-b)[2]); }
  assert(middle[0]>100 && Math.min(...middle.slice(1))>1.5*middle[0]); return middle.join(", ")+" turns for a player who grabs visible progress";
});

// ---- Two moons at once, and stops between clicks ----
// Plan view of two neighbours at every pair of angles, 2 degrees apart. Both outlines are
// first made 0.35 mm smaller, which is how far a rim moves in one degree. So every free
// pair of angles, between the grid lines too, has a free pair on the grid. In each of them
// one moon must be within half a click of showing its bite. Then rounding every moon to its
// nearest click is a legal position at all times, whatever moves at once and at any speed.
function pairs(a,b,gap,apart,smaller=.35) {
  const S=PuzzleSolid,shrink=r=>S.offset(r,-smaller,16), A=shrink(M.face(a,gap))[0],B=shrink(M.face(b,gap))[0],N=180;
  const away=(bites,t,to)=>Math.min(...six.filter(k=>bites[k]).map(k=>{ const x=((t+60*k-to)%360+360)%360; return Math.min(x,360-x); }));
  // Radius of an outline by direction. Moons are star-shaped about their shaft.
  const radius=loop=>{ const r=new Float64Array(1440); for (let i=0;i<1440;i++) { const u=i*Math.PI/720,c=Math.cos(u),s=Math.sin(u); let best=0; for (let j=0;j<loop.length;j++) { const [x,y]=loop[j],[X,Y]=loop[(j+1)%loop.length],d=c*(Y-y)-s*(X-x); if (Math.abs(d)<1e-12) continue; const t=(x*(Y-y)-y*(X-x))/d,w=Math.abs(X-x)>Math.abs(Y-y)?(t*c-x)/(X-x):(t*s-y)/(Y-y); if (t>0 && w>=-1e-9 && w<=1+1e-9) best=Math.max(best,t); } r[i]=best; } return r; };
  const ra=radius(A),rb=radius(B),at=(r,deg)=>r[((Math.round(deg*4)%1440)+1440)%1440];
  // Points of the strip where the two discs overlap, seen from both shafts.
  const spots=[]; for (let y=-9.5;y<=9.5;y+=.25) for (let x=apart-20;x<=20;x+=.25) { const r=Math.hypot(x,y),q=Math.hypot(x-apart,y); if (r<20 && q<20) spots.push([r,Math.atan2(y,x)*180/Math.PI,q,Math.atan2(y,x-apart)*180/Math.PI]); }
  const cover=(r,k)=>Array.from({length:N},(_,i)=>{ const u=new Uint8Array(spots.length); spots.forEach((p,j)=>{ u[j]=p[k]<at(r,p[k+1]-2*i)?1:0; }); return u; });
  const ca=cover(ra,0),cb=cover(rb,2); let worst=0,free=0;
  for (let i=0;i<N;i++) { const wa=away(a,2*i,0); for (let j=0;j<N;j++) { const w=Math.min(wa,away(b,2*j,180)); if (w<=worst && free>200) continue; const p=ca[i],q=cb[j]; let hit=false; for (let k=0;k<p.length;k++) if (p[k]&q[k]) { hit=true; break; } if (!hit) { free++; if (w>worst) worst=w; } } }
  return {worst,free};
}
test("No trick with two moons at once or a stop between clicks",()=>{
  let worst=0; for (const gap of [.35,.55]) for (const i of six) { const r=pairs(moons[i],moons[(i+1)%6],gap,M.D+2*(gap-.1)); assert(r.free>50); worst=Math.max(worst,r.worst); }
  assert(worst<29,"free at "+worst+" degrees"); return "one of two neighbours is always within "+worst+" degrees of its bite, and 29 would be safe";
});
test("The same check catches moons that stand too far apart",()=>{ assert(pairs(moons[0],moons[1],.35,M.D+3.2).worst>=29); });
test("The outline used there is the outline of the printed moons, without folds",()=>{
  for (const i of six) {
    const w=result.parts.filter(p=>p.name==="Moon "+(2*i+1)||p.name==="Edge "+(2*i+1)).flatMap(p=>PuzzleCheck.world(p).v).filter(p=>p[2]>22.7 && p[2]<28.9),[x,y]=M.centre(i),u=(M.clock(i)-60*start[i])*Math.PI/180,loop=M.face(moons[i],.35)[0];
    loop.forEach(([p,q],k)=>{
      const X=x+p*Math.cos(u)-q*Math.sin(u),Y=y+p*Math.sin(u)+q*Math.cos(u); assert(w.some(v=>Math.hypot(v[0]-X,v[1]-Y)<.01),"corner missing");
      const a=loop.at(k-1),c=loop[(k+1)%loop.length]; assert((p-a[0])*(c[0]-p)+(q-a[1])*(c[1]-q)>0,"fold at "+p+" "+q);
    });
  }
});

// ---- Friction ----
// A neighbour that stands a few degrees off is touched by the full rim of a turning moon.
// From there the rim drags it on with friction while its push turns it back. Torques about
// the shaft of the neighbour, with the drag of its own bearing (6.4 mm), give the friction
// at which it would wedge. The shafts have 0.25 mm of play each, less than the gap, so the
// rims cannot rub anywhere else.
test("A neighbour that is dragged along is pushed back and does not wedge",()=>{
  const say=[]; for (const gap of [.2,.35,.55]) {
    const loop=M.face([1,0,0,0,0,0],gap)[0], touch=a=>{ const c=Math.cos(a),s=Math.sin(a); let g=99,at=0; for (const [x,y] of loop) { const X=x*c-y*s,Y=x*s+y*c,q=Math.hypot(X-M.D,Y); if (q<g) { g=q; at=Math.atan2(Math.abs(Y),M.D-X); } } return [g-20,at]; };
    let a=0; while (touch(a*Math.PI/180)[0]>0) a+=.01; const at=touch(a*Math.PI/180)[1], critical=M.D*Math.sin(at)/(M.D*Math.cos(at)-20+6.4);
    assert(a>1.5 && critical>=.6); say.push("gap "+gap+" touches at "+a.toFixed(2)+" degrees off, wedges only above friction "+critical.toFixed(2));
  } return say.join("; ");
});
// The click. One finger with its bump against the neck. Without friction the push of the
// spring turns the moon home by d'(a), and friction holds it by mu times the lever arm.
test("The click pulls a moon home from further off than a neighbour may stand, even at friction 0.6",()=>{
  const neck=M.neck()[0], face=4.1-.15, {r,high}=M.bump, c=face+r-high, half=Math.sqrt(r*r-(r-high)**2), finger=y=>Math.abs(y)<half?c-Math.sqrt(r*r-y*y):face;
  const fine=neck.flatMap((p,i)=>{ const q=neck[(i+1)%neck.length]; return Array.from({length:30},(_,k)=>[p[0]+(q[0]-p[0])*k/30,p[1]+(q[1]-p[1])*k/30]); });
  const push=a=>{ const C=Math.cos(a),S=Math.sin(a); let d=-9; for (const [x,y] of fine) { const X=x*C-y*S; if (X>0) d=Math.max(d,X-finger(x*S+y*C)); } return d; };
  const home=mu=>{ let a=.5; for (;a<30;a+=.25) { const t=a*Math.PI/180,e=.006,slope=(push(t+e)-push(t-e))/(2*e); if (slope<mu*(face+push(t))) break; } return a-.25; };
  const at=[.25,.5,.6].map(home); assert(at[1]>=5 && at[2]>=3.2); return "friction 0.25, 0.5 and 0.6: from "+at.join(", ")+" degrees";
});

// ---- Tipping the lid ----
const gaps={}; for (const gap of [.35,.55]) gaps[gap]=load(__dirname,{seed:42,level:1,set:{clearance:gap}}).result;
test("One leaning moon is enough to keep the lid in, tipped and shifted any way",()=>{
  const say=[]; for (const gap of [.35,.55]) { const r=reach({gap}); assert(!r.escaped && !r.full); say.push("gap "+gap+" lifts "+r.lift+" mm and tilts "+r.tilt+" degrees"); } return say.join(", ");
});
test("The same search finds the way out with no moon leaning, or with a short skirt",()=>{ assert(reach({moons:[],flat:true}).escaped); assert(reach({skirtEnd:14.5,flat:true}).escaped); });
test("The printed shapes agree with that search",()=>{
  let walls=0,pulls=0,least=99;
  for (const gap of [.35,.55]) {
    const world=Object.fromEntries(gaps[gap].parts.map(p=>[p.name,PuzzleCheck.world(p)])), shut=six.find(t=>!moons[1][(3+t)%6]), [x,y]=M.centre(1);
    const moon={rotate:-(shut-start[1])*Math.PI/3,pivot:[x,y,0]}, r=reach({gap,flat:true});
    // Where the search met a wall, the real parts overlap.
    for (const q of r.wall.slice(0,6)) { const w=Math.max(resting(world.Lid,world["Top plate"],{poseA:q,grid:.1}),resting(world.Lid,world["Moon 3"],{poseA:q,poseB:moon,grid:.1})); assert(w>0,"no wall at "+JSON.stringify(q)); walls++; }
    // At the furthest poses lid and moon already touch, so start 1.2 mm lower and pull up.
    for (const q of r.extremes) { const w=straight(world.Lid,world["Moon 3"],[0,0,20],{poseA:{...q,dz:q.dz-1.2},poseB:moon}).width; assert(w>=3,"weak hold "+w); least=Math.min(least,w); pulls++; }
  }
  return walls+" walls met by the real parts, "+pulls+" pulls held by "+least+" mm or more";
});
// ---- The gem between the claws ----
// If the gem came out through the window, its middle would cross the level of the claw tips.
// At that moment the flat cut through its middle would lie in the window, clear of all four
// claws. Here the gem is made 0.3 mm smaller, tilted in every way, turned in steps of 5
// degrees and shifted in steps of 0.5 mm, and its cut is looked for in the window.
function slips(claws=4,claw=M.view.claw,smaller=.3) {
  const g=M.gem, rad=Math.PI/180, mid=(g.z1+g.z2)/2, ring=(r,z)=>Array.from({length:8},(_,k)=>{ const q=(r-smaller)/Math.cos(Math.PI/8); return [q*Math.cos(45*k*rad),q*Math.sin(45*k*rad),z-mid]; });
  const levels=[ring(g.base,g.z0+smaller),ring(g.girdle,g.z1),ring(g.girdle,g.z2),ring(g.table,g.z3-smaller)], lines=[];
  levels.forEach((l,i)=>l.forEach((p,k)=>{ lines.push([p,l[(k+1)%8]]); if (i<3) lines.push([p,levels[i+1][k]]); }));
  // Points of the claws: a grid of 0.5 mm.
  const spots=[]; for (let k=0;k<claws;k++) for (let u=claw;u<=M.view.r;u+=.5) for (let v=-1.5;v<=1.5;v+=.5) { const a=360/claws*k*rad; spots.push([u*Math.cos(a)-v*Math.sin(a),u*Math.sin(a)+v*Math.cos(a)]); }
  for (let tilt=0;tilt<=90;tilt+=5) for (let dir=0;dir<45;dir+=7.5) {
    const a=tilt*rad,b=dir*rad,n=[Math.sin(a)*Math.cos(b),Math.sin(a)*Math.sin(b),Math.cos(a)],u=[Math.cos(a)*Math.cos(b),Math.cos(a)*Math.sin(b),-Math.sin(a)],v=[-Math.sin(b),Math.cos(b),0],dot=(p,q)=>p[0]*q[0]+p[1]*q[1]+p[2]*q[2];
    const pts=[]; for (const [p,q] of lines) { const x=dot(p,n),y=dot(q,n); if (Math.abs(x)<1e-9) pts.push([dot(p,u),dot(p,v)]); if (x*y<0) { const t=x/(x-y),c=p.map((w,i)=>w+(q[i]-w)*t); pts.push([dot(c,u),dot(c,v)]); } }
    const cut=pts.sort((p,q)=>Math.atan2(p[1],p[0])-Math.atan2(q[1],q[0]));
    for (let spin=0;spin<180;spin+=5) {
      const c=Math.cos(spin*rad),s=Math.sin(spin*rad),poly=cut.map(([x,y])=>[x*c-y*s,x*s+y*c]);
      for (let dx=-6;dx<=6;dx+=.5) for (let dy=-6;dy<=6;dy+=.5) {
        if (poly.some(([x,y])=>Math.hypot(x+dx,y+dy)>M.view.r)) continue;
        if (!spots.some(([x,y])=>poly.every(([X,Y],i)=>{ const [A,B]=poly[(i+1)%poly.length]; return (A-X)*(y-dy-Y)-(B-Y)*(x-dx-X)>=-1e-9; }))) return {tilt,dir,spin,dx,dy};
      }
    }
  }
  return null;
}
test("The gem cannot slip out between the claws",()=>{ assert.equal(slips(),null); assert(slips(0)); });
console.log(n+" tests passed");
