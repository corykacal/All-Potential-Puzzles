// Same answers, fewer sums. The checker measures every pair of parts again at every
// stop, also pairs that never move against each other. Two parts that slide without
// turning only need one look for each way they stand to each other. Load it first:
//   node -r ./lab/engine/giveway/fast.js lab/engine/check.js lab/engine/giveway --many 5
"use strict";
const sweep=require("../sweep.js"),{straight,resting}=sweep,ids=new WeakMap(),memo=new Map(); let n=0;
const id=p=>{ if (!ids.has(p)) ids.set(p,++n); return ids.get(p); },slides=p=>!p || !p.matrix && !p.rotate;
const between=(a,b)=>["dx","dy","dz"].map(k=>Math.round(1e4*((a?.[k]||0)-(b?.[k]||0)))).join();
const once=(key,work)=>{ if (!memo.has(key)) memo.set(key,work()); return memo.get(key); };
const name=(kind,A,B,o)=>[kind,id(A),id(B),between(o.poseA,o.poseB),o.grid,o.tol].join("|");
sweep.resting=(A,B,o={})=>slides(o.poseA) && slides(o.poseB)?once(name("rest",A,B,o),()=>resting(A,B,o)):resting(A,B,o);
sweep.straight=(A,B,by,o={})=>slides(o.poseA) && slides(o.poseB)?once(name("push",A,B,o)+"|"+by.map(x=>x.toFixed(4)),()=>straight(A,B,by,o)):straight(A,B,by,o);
