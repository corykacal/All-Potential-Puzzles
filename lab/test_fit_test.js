// The gauge must have the gaps its numbers promise, and every part must print.
//   node --test lab/test_fit_test.js
"use strict";
const test=require("node:test"),assert=require("node:assert/strict");
const {fitTest,gaps}=require("./fit_test.js");
const {faults}=require("./engine/print.js"),{straight}=require("./engine/sweep.js");
const {parts:[gauge,tile,peg],at,size}=fitTest();

// Move a part so that the centre of its footprint is at the origin, base at z.
function centred(p,z,flip=false) {
  const a=p.v.map(q=>[...q]),lo=[0,1,2].map(i=>Math.min(...a.map(q=>q[i]))),hi=[0,1,2].map(i=>Math.max(...a.map(q=>q[i])));
  const v=a.map(([x,y,w])=>[x-(lo[0]+hi[0])/2,(y-(lo[1]+hi[1])/2)*(flip?-1:1),flip?hi[2]-w+z:w-lo[2]+z]);
  return {...p,v,f:p.f};
}
const own=({v,f,origin})=>({v:v.map(q=>q.map((x,i)=>x-origin[i])),f});
const body=own(gauge);

test("each window and hole has the printed gap on every side",()=>{
  assert.deepEqual(at.map(a=>a.gap),gaps);
  for (const [part,row] of [[centred(tile,-1),"tile"],[centred(peg,-3,true),"peg"]]) for (const a of at) {
    const placed={v:part.v.map(([x,y,z])=>[x+a.x,y+a[row],z]),f:part.f};
    for (const by of [[2,0,0],[-2,0,0],[0,2,0],[0,-2,0]]) {
      const free=straight(placed,body,by,{grid:.05}).at;
      assert.ok(Math.abs(free-a.gap)<.02,row+" at "+a.gap+" moves "+free);
    }
  }
});
test("all three parts print without supports",()=>{
  for (const p of [gauge,tile,peg]) assert.deepEqual(faults(p,{wall:1.2}).faults,[],p.name);
});
test("the plate fits a small printer",()=>{
  const all=[gauge,tile,peg].flatMap(p=>p.v);
  for (const i of [0,1]) assert.ok(Math.max(...all.map(q=>q[i]))<=180);
  assert.ok(size.wall>=1.2);
});
