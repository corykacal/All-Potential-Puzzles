// A gauge result must become enough air between the printed parts.
//   node --test test_print_fit.js
"use strict";
const test=require("node:test"),assert=require("node:assert/strict");
const {load,rigOf,motion}=require("./lab/engine/load.js"),{straight}=require("./lab/engine/sweep.js");
load("relay",{});                                    // Loads every script of the page.
const engines=PuzzleLab.engines,fit=PrintFit.fit,near=(a,b,say)=>assert.ok(Math.abs(a-b)<.003,say+": "+a+" is not "+b);
const fitted=["blocks","tilt","sliders","snake","dials","stopper","keybunch"];
const make=(family,pins,level,size,seed)=>{
  const f=fit(family,engines[family].defaults(level,size),pins);
  return {...f,result:PuzzleLab.generate(family,level,size,seed,f.settings,"none")};
};
const posed=(p,pose)=>{ const {m,t}=motion(pose); return {f:p.f,v:p.v.map(q=>[0,1,2].map(i=>m[3*i]*q[0]+m[3*i+1]*q[1]+m[3*i+2]*q[2]+t[i]))}; };

// Smallest distance from a corner of one part to a face of the other, up to `best`.
function toTriangle(p,a,b,c) {
  const s=(a,b)=>a.map((x,i)=>x-b[i]),d=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
  const ab=s(b,a),ac=s(c,a),ap=s(p,a),aa=d(ab,ab),bb=d(ac,ac),k=d(ab,ac),u=d(ap,ab),w=d(ap,ac),n=aa*bb-k*k;
  const v=(bb*u-k*w)/n,t=(aa*w-k*u)/n,far=(q,r,x)=>{ const e=s(r,q),h=Math.max(0,Math.min(1,d(s(x,q),e)/(d(e,e)||1))); return Math.hypot(...s(x,q.map((y,i)=>y+h*e[i]))); };
  if (n>1e-12 && v>=0 && t>=0 && v+t<=1) return Math.hypot(...p.map((x,i)=>x-a[i]-v*ab[i]-t*ac[i]));
  return Math.min(far(a,b,p),far(b,c,p),far(a,c,p));
}
function between(A,B,best) {
  const ends=v=>[0,1,2].map(i=>v.reduce(([l,h],q)=>[Math.min(l,q[i]),Math.max(h,q[i])],[1/0,-1/0]));
  for (const [P,Q] of [[A,B],[B,A]]) {
    const box=ends(Q.v),near=P.v.filter(v=>v.every((x,i)=>x>box[i][0]-best && x<box[i][1]+best));
    if (near.length) for (const f of Q.f) {
      const t=f.map(i=>Q.v[i]),e=ends(t);
      for (const p of near) if (p.every((x,i)=>x>e[i][0]-best && x<e[i][1]+best)) best=Math.min(best,toTriangle(p,...t));
    }
  }
  return best;
}
const closest=list=>{ let best=1.5; for (let i=0;i<list.length;i++) for (let j=0;j<i;j++) best=between(list[i],list[j],best); return best; };

test("every result gives settings the print menu allows, looser for fewer pins",()=>{
  for (const family of fitted) for (let level=0;level<4;level++) for (let size=0;size<3;size++) {
    const engine=engines[family],params=engine.defaults(level,size); let last={};
    for (const pins of ["5","4","3","2","1","0"]) {
      const {settings,air,short}=fit(family,params,pins),least=Math.min(.6,(7-pins)/10);
      assert.ok(Object.keys(settings).length,family);
      for (const [name,value] of Object.entries(settings)) {
        const [,,low,high,step]=engine.printFields.find(f=>f[0]===name);
        assert.ok(value>=low && value<=high,family+" "+name);
        assert.ok(Math.abs(value/step-Math.round(value/step))<1e-6,family+" "+name);
        assert.ok(!(value<last[name]),family+" "+name);
      }
      assert.equal(short,pins==="0" || air<least-1e-6,family+" "+pins);
      last=settings;
    }
  }
});
test("no result means the gaps of three pins, never tighter than the usual ones",()=>{
  for (const family of fitted) {
    const params=engines[family].defaults(1,1),safe=fit(family,params);
    assert.deepEqual(safe.settings,fit(family,params,"3").settings);
    assert.deepEqual(safe.settings,fit(family,params,"what").settings);
    assert.equal(safe.short,false);
    for (const [name,value] of Object.entries(safe.settings)) assert.ok(value>=params[name],family+" "+name);
  }
});
test("Relay and Roll have no gap to set",()=>{
  for (const family of ["relay","roll"]) {
    const f=fit(family,engines[family].defaults(1,1),"2");
    assert.deepEqual([f.settings,f.air,f.short],[{},null,false]);
  }
});
test("the printed parts have the promised air",()=>{
  // Beside the wall of its tray a Sliders bar has half the setting. A bar that
  // touches one wall has all of it on the other side.
  const beside={sliders:f=>f.settings.gap/2};
  for (const family of ["blocks","tilt","sliders","snake"]) for (const pins of ["5","","0"]) {
    const f=make(family,pins,1,1,42);
    let parts=f.result.parts.map(PuzzleCheck.world);
    // Pucks and bars rest on the tray. Lift them to measure only the sides.
    if (family==="tilt" || family==="sliders") parts=parts.map((p,i)=>i?{f:p.f,v:p.v.map(([x,y,z])=>[x,y,z+1])}:p);
    near(closest(parts),beside[family]?.(f)??f.air,family+" "+(pins||"untested"));
  }
});
test("Stopper blocks have the promised air when the box is full",()=>{
  for (const pins of ["5","","0"]) {
    const f=make("stopper",pins,1,1,42),rig=rigOf(f.result); let s=rig.start;
    for (const id of rig.solution) s=rig.moves(s).find(m=>m.id===id).to;
    assert.ok(rig.won(s));
    const pose=rig.pose(s),blocks=f.result.parts.filter(p=>p.name!=="Box" && p.name!=="Floor");
    const parts=blocks.map(p=>posed(PuzzleCheck.world(p),pose[p.name]));
    near(closest(parts),f.air,"stopper "+(pins||"untested"));
  }
});
test("the Key Bunch ring has the promised air above and below the keys",()=>{
  for (const pins of ["5","","0"]) {
    const f=make("keybunch",pins,1,1,42),rig=rigOf(f.result),pose=rig.pose(rig.start);
    const part=Object.fromEntries(f.result.parts.map(p=>[p.name,posed(PuzzleCheck.world(p),pose[p.name])]));
    // The two halves of the ring meet beside the keys: Clip below, Ring above.
    const reach=(half,key,z)=>straight(part[half],part[key],[0,0,z],{grid:.1}).at;
    near(reach("Clip","Round key",2),f.air,"below, "+(pins||"untested"));
    near(reach("Ring","Gold key",-2),f.air,"above, "+(pins||"untested"));
  }
});
test("a dial has the promised play round its spindle",()=>{
  for (const pins of ["5","","0"]) {
    const f=make("dials",pins,1,1,42),part=Object.fromEntries(f.result.parts.map(p=>[p.name,PuzzleCheck.world(p)]));
    // The round faces have corners, so some directions give a little more.
    const push=k=>straight(part["Disc A"],part.Spindle,[Math.cos(k*Math.PI/8),Math.sin(k*Math.PI/8),0],{grid:.1}).at;
    const free=Math.min(...Array.from({length:16},(_,k)=>push(k)));
    assert.ok(Math.abs(free-f.settings.play)<.01,"moves "+free);
  }
});
test("the page keeps a test result and leaves hand-set gaps alone",()=>{
  const memory={},store=()=>({getItem:k=>memory[k]??null,setItem:(k,v)=>{memory[k]=String(v);}});
  const usual=engines.stopper.defaults(1,1),gaps=new PrintFit.Gaps(store);
  const gap=()=>gaps.fill("stopper",usual).clearance;
  assert.equal(gap(),fit("stopper",usual,"").settings.clearance);
  gaps.choose("5"); assert.equal(gap(),fit("stopper",usual,"5").settings.clearance);
  assert.equal(new PrintFit.Gaps(store).pins,"5");
  gaps.changed("stopper",usual,"pitch"); assert.equal(gaps.own,false);
  gaps.changed("stopper",usual,"clearance"); assert.equal(gaps.own,true);
  assert.equal(gap(),usual.clearance); assert.equal(gaps.message("stopper",usual).short,false);
  gaps.choose("2"); assert.equal(gap(),fit("stopper",usual,"2").settings.clearance);
  assert.equal(gaps.message("stopper",usual).short,fit("stopper",usual,"2").short);
});
test("a shared puzzle keeps the gaps it came with",()=>{
  for (const family of fitted) {
    const engine=engines[family],usual=engine.defaults(1,1),gaps=new PrintFit.Gaps();
    gaps.opened(family,usual); assert.equal(gaps.own,true,family);
    assert.deepEqual(gaps.fill(family,usual),usual,family);
    const fits={...usual,...fit(family,usual).settings};
    gaps.opened(family,fits); assert.equal(gaps.own,false,family);
    assert.deepEqual(gaps.fill(family,usual),fits,family);
  }
});
test("blocked or damaged browser storage gives the safe gaps",()=>{
  const blocked=new PrintFit.Gaps(()=>{throw Error("blocked");}); blocked.choose("4"); assert.equal(blocked.pins,"4");
  assert.equal(new PrintFit.Gaps(()=>({getItem:()=>"many"})).pins,"");
});
test("the page links the test and names it as the slicers do",()=>{
  const html=require("node:fs").readFileSync("./docs/index.html","utf8");
  assert.ok(html.includes('href="'+PrintFit.gauge.url+'"'));
  for (const names of PrintFit.gauge.slicers) for (const name of names) assert.ok(html.includes(name),name);
});
