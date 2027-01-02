// node lab/latch/test.js     Checks the printed latch on its plan and its meshes. Takes a few seconds.
"use strict";
const test=require("node:test"),assert=require("node:assert");
const L=require("./latch.js"),M=require("./model.js"),{S}=L,{transform,intersection}=S;
const d=L.design(),hits=(a,b)=>S.area(intersection(a,b));
const at=(x,y,t)=>({latch:transform(d.latch,{dx:x}),button:transform(d.button,{dy:-y}),body:transform(d.body,{rotate:t})});

test("every mesh is closed", () => {
  for (const p of L.parts(d)) {
    const edges=new Map();
    for (const f of p.f) for (let i=0;i<f.length;i++) { const k=f[i]+","+f[(i+1)%f.length]; edges.set(k,(edges.get(k)||0)+1); }
    for (const [k,n] of edges) { const [a,b]=k.split(","); assert.equal(n,edges.get(b+","+a)||0,p.name+" is open at "+k); }
  }
});
test("the latch goes in with the button out, and the pawl falls behind the tooth", () => {
  let highest=0;
  for (let x=0;x<=d.stroke+1e-9;x+=.1) {
    const t=d.turn(x),p=at(x,0,t); highest=Math.max(highest,t);
    assert(hits(p.latch,p.body)<1e-3,"overlap at "+x.toFixed(1));
  }
  assert(d.rise(highest)>d.tooth-.5,"the tooth lifts the tip");
  assert.equal(d.turn(d.stroke),0);
});
test("the latch does not come back while the button is out", () => {
  // The pawl is down. The first overlap on the way back is the stop.
  let stop=null;
  for (let x=d.stroke;x>=0 && stop===null;x-=.05) { const p=at(x,0,0); if (hits(p.latch,p.body)>.02) stop=x; }
  assert(stop!==null,"nothing stops it"); 
  assert(d.stroke-stop<d.stroke/2,"backlash "+(d.stroke-stop).toFixed(2)+" mm");
  console.log("backlash "+(d.stroke-stop).toFixed(2)+" mm of "+d.stroke+" mm");
});
test("the latch comes back while the button is in", () => {
  for (let x=d.stroke;x>=0;x-=.1) {
    const t=d.turn(x,d.press,d.open),p=at(x,d.press,t);
    assert(hits(p.latch,p.body)<1e-3 && hits(p.button,p.body)<1e-3,"overlap at "+x.toFixed(1));
  }
});
test("spring and forces", () => {
  const t=d.turn(d.arm-1.6-d.rear-d.land-.05);
  for (const [name,[low,high]] of Object.entries(L.stiff)) {
    const s=L.spring(d,Math.max(t,d.open),high),f=[L.click(d,low,.1),L.click(d,high,.5)];
    console.log(name+": strain "+(100*s.strain).toFixed(2)+" %, push to click "+f.map(q=>q.toFixed(1)).join(" to ")+" N");
    assert(s.strain<.02); assert(f[0]>0 && f[1]<40);
  }
});
