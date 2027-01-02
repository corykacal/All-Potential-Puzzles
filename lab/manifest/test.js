// node lab/manifest/test.js
"use strict";
const assert=require("node:assert"),W=require("./web.js"),L=require("./lean.js"),S=require("./shape.js");
let s=5; const random=()=>{ s=(s*48271)%2147483647; return s/2147483647; },deg=a=>a*360/S.TAU,pairs=(a,b)=>a.flatMap(x=>b.map(y=>[x,y]));
const near=(a,b,e=.05)=>assert(Math.abs(a-b)<e,a+" is not "+b);

// Known packings. web.js itself refuses a layout that overlaps or misses.
for (const [name,size] of [["tetrahedron",54.74],["cube",45],["dodecahedron",31.72]]) W.ball(W.solid(name)).sites.forEach(c=>near(deg(c.size),size));
const wheel=W.tray(W.fromEdges([..."ABCDEFG"],["AB","AC","AD","AE","AF","AG","BC","CD","DE","EF","FG","GB"].map(x=>[...x])));
wheel.sites.forEach(c=>near(c.size,1,1e-6));
for (let k=0;k<45;k++) { const w=W.randomBall(6+k%9,random); W.ball(w); W.tray(W.without(w,0)); }
const five=[..."ABCDE"];
assert.throws(()=>W.fromEdges(five,five.flatMap((a,i)=>five.slice(i+1).map(b=>[a,b]))),/without crossings/);
assert.throws(()=>W.fromEdges([..."ABCxyz"],pairs([..."ABC"],[..."xyz"])),/without crossings/);

// The fast solver against a plain search written from the rule in words.
const web=W.solid("cube"),settings=web.around.map(a=>a.length),slots=()=>[0,1,2,3];
for (let t=0,done=0;done<12;t++) {
  const teeth=settings.map(()=>1+Math.floor(random()*14)),G=L.game(web,teeth.map(m=>L.rim(4,4,m)));
  const tooth=(st,i,j)=>teeth[i]>>L.mod(web.around[i].indexOf(j)-st[i],4)&1,start=settings.map(()=>Math.floor(random()*4));
  const fine=st=>web.around.every((a,i)=>a.every(j=>!(tooth(st,i,j) && tooth(st,j,i)))); assert.equal(fine(start),G.legal(start)); if (!fine(start)) continue;
  const far=new Map([[start.join(),0]]),line=[start];
  for (const st of line) for (let i=0;i<6;i++) if (web.around[i].every(j=>!tooth(st,j,i))) for (let p=0;p<4;p++) { const q=st.with(i,p); if (!far.has(q.join())) { far.set(q.join(),far.get(st.join())+1); line.push(q); } }
  const E=L.explore(G,[start]); assert.equal(E.size,far.size); assert.equal(E.depth,Math.max(...far.values())); done++;
  const win=line.at(-1),walk=L.loops(web,random,1)[0],ends=L.ropes(web,walk,win,settings,slots); assert(L.closed(web,ends,settings,slots)(win));
}

// The plastic obeys the rule. With fewer degrees than half a step to spare,
// rounding each dial to its nearest setting never puts two teeth together.
for (const [name,mm] of [["dodecahedron",29],["cube",26]]) {
  const b=W.ball(W.solid(name)),n=b.contacts[0].length,step=S.TAU/n,far=2*b.sites[0].size,full=b.sites[0].size+1.8/mm;
  for (const teeth of [0,1,5]) {
    const at=[...Array(n).keys()].filter(k=>!(teeth>>k&1)).map(k=>k*step),bites=at.map(a=>({at:a,far,reach:full+.4/mm}));
    const dial={rim:S.outline({full,bites},true,2/57.3),angle:0,full,bites:at.map(a=>-a)},r=S.obey(dial,dial,far,true,{mm});
    assert(r.near<180/n,name+" "+teeth+": "+r.near);
  }
}
console.log("manifest: layouts, solver and outlines agree");

// The two tools. rules.js reads the example and refuses what the tray cannot do.
{
  const R=require("./rules.js"),D=require("./dials.js"),text=require("fs").readFileSync(__dirname+"/example.rules","utf8"),list=R.read(text),p=R.play(list);
  assert.equal(p.length,4); assert.equal(p.reach,9); assert.deepEqual(R.differences(list.spec),[]);
  for (const [bad,why] of [["A 2\nB 2\nA 0->1",/one-way/],["A 2\nB 3\nB 0-2",/next place/],["A 2\nB 2\nA B 0-1",/one moving slider/],["A 2\nB 2\nA 0-1 when C=1",/no slider/],["A 2\nB 2\nA 0-1 when B=2",/places 0 to 1/],["A 2\nB 2",/no rule/]]) assert.throws(()=>R.read(bad),why);
  assert.equal(R.play(R.read("A 2\nB 2\nA 0-1 when B=1")).length,undefined);
  const pairs="A-B A-C A-D B-C C-D D-B D-E C-E".split(" "),l=D.layout(pairs);
  l.names.forEach((a,i)=>l.names.forEach((b,j)=>{ if (j<=i) return; const d=l.discs[i],e=l.discs[j],gap=Math.hypot(d.x-e.x,d.y-e.y)-d.r-e.r; if (pairs.includes(a+"-"+b) || pairs.includes(b+"-"+a)) assert(Math.abs(gap)<1e-5); else assert(gap>.1); }));
  assert.throws(()=>D.layout("A-B A-C A-D A-E B-C B-D B-E C-D C-E D-E".split(" ")),/cannot lie flat/);
  const c=require("./capcube.js"); assert.deepEqual([0,1,2].map(k=>c.puzzle(k).turns),[75,105,117]);
}
console.log("manifest: both tools read, refuse and lay out as they should");
