"use strict";
const assert = require("node:assert/strict");
for (const script of ["docs/geometry","docs/core","docs/dials","maker/cards","maker/aspect","maker/ghost","maker/channel","maker/facets","maker/session"]) require("../"+script);
const K=KitSession;
for (const id of K.families) {
  const input=K.initial(id);
  const result=K.make(input);
  const text=K.serialize(result,220);
  const copy=K.restore(text);
  assert.equal(copy.bed,220);
  assert.equal(K.serialize(copy.result,copy.bed), text);
  assert.deepEqual(copy.result.plate,result.plate);
  assert.equal(typeof K.guide(result,[result.plate],220),"string");
  const bad=JSON.parse(text);
  bad.design.layout={};
  assert.throws(()=>K.restore(JSON.stringify(bad)),/differs/);
  assert.throws(()=>K.make({...input,params:{...input.params,noSuch:2}}));
  assert.throws(()=>K.make({...input,seed:0.5}));
}
const graph={vertices:["A","B","C"],start:"A",goal:"C",
  edges:[["A","B","in","out"],["B","B"],["A","B"],["B","C"]]};
const user={...K.initial("channel"),params:{ball:"6",objective:"Every row"},graph};
const channel=K.make(user);
assert.equal(channel.metric[0],5);
assert.equal(K.serialize(K.restore(K.serialize(channel,220)).result,220),K.serialize(channel,220));
assert.match(K.guide(channel,[channel.plate],220),/ROW LEGEND/);
for(const patch of [{vertices:[1,"1"]},{edges:[]},{edges:[["A","D"]]},
  {edges:[["A","C","turn","back","oops"]]},{directed:true},{start:"D"},
  {edges:[["A","C","bad\nlabel"]]}])assert.throws(()=>K.make({...user,graph:{...graph,...patch}}));
for (const id of ["__proto__", "prototype", "constructor", "toString", null]) {
  assert.throws(()=>K.initial(id));
}
for(const s of ["null","malformed","{}", " ".repeat(1048577)]) assert.throws(()=>K.restore(s));
for (const profile of ["Research 57", "Generated", "Nested"]) {
  const a=K.initial("dials");
  a.params.profile=profile;
  if (profile==="Nested") a.params.levels=7;
  const dials=K.make(a), cards=K.recast(dials,"cards");
  assert.deepEqual(dials.path,cards.path);
  assert.deepEqual(K.recast(cards,"dials").recipe,dials.recipe);
  if(profile==="Research 57") assert.equal(cards.metric[0],57);
}
for (let width=10;width<=28;width+=0.5) {
  const spec=K.initial("aspect");
  Object.assign(spec.params,{width,height:12});
  const r=K.make(spec);
  assert.equal(r.metric[0],Math.min(11*width+15*12,13*width+11*12,15*width+9*12));
}
console.log("Recipe replay, track equivalence, rejection and 37 aspect ratios passed.");
