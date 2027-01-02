"use strict";
// node classics/gears/check.js [seed] [level]     the website's checks on one maze
// node classics/gears/check.js many [count]       solution and a short walk on many
//
// The same checks as lab/engine/check.js with wider steps. All gears turn at
// once, so every mesh is stepped, and 0.4 mm steps take hours. test.js covers
// what lies between the steps: each mesh at 72 places per tooth.
const {load,rigOf}=require("../../lab/engine/load.js"), {play}=require("../../lab/engine/fit.js");
const {report,text,contract}=require("../../lab/engine/check.js"), {faults}=require("../../lab/engine/print.js");
const [a="42",b="1"]=process.argv.slice(2);
if (a!=="many") {
  const r=report(__dirname,{seed:+a,level:+b,size:1,set:{},play:{walks:3,length:10,limit:90,step:1.5}});
  console.log(text(r)); process.exitCode=r.ok?0:1;
} else for (let level=0;level<4;level++) for (let n=0;n<+b;n++) {
  const seed=(7919*(n*4+level)+13)%1000000, t=Date.now();
  try {
    const {engine,result}=load(__dirname,{seed,level}), ms=Date.now()-t, bad=contract(engine,result);
    // A flaw seen on one grid only is a scan line that ran along an edge.
    for (const p of result.parts) { const one=faults(p).faults, two=one.length?faults(p,{grid:.19}).faults:[];
      for (const f of one) if (two.some(q=>q.kind===f.kind)) bad.push(p.name+": "+f.kind+" "+f.size); }
    const q=play(result.parts,rigOf(result),{walks:1,length:6,limit:30,step:3}); bad.push(...q.faults.map(f=>f.text));
    console.log((bad.length?"NO ":"yes")+" level "+level+" seed "+seed+": "+result.metric.join(" ")+", made in "+ms+" ms, "+q.legal+" legal, "+q.stopped+" of "+q.blocked+" stopped",...bad);
    if (bad.length) process.exitCode=1;
  } catch (e) { process.exitCode=1; console.log("NO  level "+level+" seed "+seed+": "+e.message); }
}
