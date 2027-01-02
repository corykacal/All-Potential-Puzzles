// One command that says whether a puzzle is ready to print.
//
//   node lab/engine/check.js FOLDER [seed] [--level N] [--size N] [--set k=v]
//     --quick 1     skip the loose and tight builds
//     --many 5      instead: 5 seeds at every level, generated and replayed
//     --json FILE   also write the full report
//
// Five questions, in order. Any "no" gives exit code 1.
//   0. Does the engine give the page everything it shows?
//   1. Does every part print without supports on a 220 mm plate?
//   2. Can the finished object be built with straight pushes (and a listed twist)?
//   3. Do legal moves run free, and does plastic stop every blocked move?
//   4. Does 3 still hold with parts 0.15 mm fatter and 0.2 mm thinner per side?
"use strict";
const fs=require("node:fs");
const {load,rigOf,arguments:args}=require("./load.js"),{faults}=require("./print.js"),{assembly,play}=require("./fit.js");

// What the page and the printed sheet need from one result.
function contract(engine,r) {
  const bad=[],need=(ok,text)=>{ if (!ok) bad.push(text); },text=x=>typeof x==="string" && x.length>0,p=engine.page||{};
  need(text(engine.title) && engine.title.length<=11,"engine.title must be a name of at most 11 letters");
  need(text(engine.subtitle) && engine.subtitle.length<=24,"engine.subtitle must be the goal in at most 24 letters");
  for (const k of ["startText","winText","setupText","rules","print","solution"]) need(text(r[k]),"result."+k+" is missing");
  need(Array.isArray(r.metric) && r.metric.length===2,"result.metric must be [number, unit]");
  need(Array.isArray(r.secondary) && r.secondary.length===2,"result.secondary must be [number, text]");
  need(r.difficulty && Number.isFinite(r.difficulty.value) && text(r.difficulty.unit),"result.difficulty must be {metric,value,unit}");
  need(Array.isArray(r.walkthrough) && r.walkthrough.length>1,"result.walkthrough needs a start and at least one step");
  (r.walkthrough||[]).forEach((s,i)=>{ need(s.parts?.length===r.parts.length,"walkthrough step "+i+" must list every part in order"); need(text(s.caption),"walkthrough step "+i+" has no caption"); });
  need(text(p.note),"engine.page.note is missing");
  for (const k of ["steps","info","kit"]) need(typeof p[k]==="function","engine.page."+k+"(result) is missing");
  if (typeof p.steps==="function") { const l=p.steps(r); need(l.length>=3 && l.length<=5,"page.steps must give 3 to 5 lines"); l.forEach((x,i)=>need(x.length<=170,"page.steps line "+(i+1)+" is longer than 170 letters")); }
  need((engine.printFields||[]).some(f=>f[0]==="clearance"),"printFields needs a clearance entry (gap per side)");
  return [...new Set(bad)];
}
function many(folder,o,count,print=()=>{}) {
  const say=line=>{ lines.push(line); print(line); };
  const lines=[],rows=[]; let ok=true;
  for (let level=0;level<4;level++) {
    const seen=new Set(),values=[],times=[]; let bad=0;
    for (let i=0;i<count;i++) {
      const seed=i<2?[42,0][i]:(7919*(i*4+level)+13)%1000000,t=Date.now();
      try {
        const {engine,result}=load(folder,{...o,seed,level}),rig=rigOf(result); times.push(Date.now()-t);
        if (rig) {
          let s=rig.start; for (const id of rig.solution) { const m=rig.moves(s).find(m=>m.id===id); if (!m) throw Error("step "+id+" is not legal"); s=m.to; }
          if (!rig.won(s)) throw Error("the solution does not win");
          if (rig.won(rig.start)) throw Error("the start is already won");
        }
        const c=contract(engine,result); if (c.length) throw Error(c[0]);
        for (const p of result.parts) { const f=faults(p).faults; if (f.length) throw Error(p.name+": "+f[0].kind+" "+f[0].size+" "+f[0].note); }
        const q=!rig?{ok:true}:play(result.parts,rig,{walks:2,length:8,limit:40,seed:seed+1}); if (!q.ok) throw Error(q.faults[0].kind+": "+q.faults[0].text);
        seen.add(JSON.stringify(result.layout)); values.push(result.difficulty.value);
      } catch (e) { bad++; ok=false; rows.push("       level "+level+" seed "+seed+": "+e.message); }
    }
    say((bad?"NO ":"yes")+"  level "+level+": "+(count-bad)+" of "+count+" good, "+seen.size+" different, difficulty "+(values.length?Math.min(...values)+" to "+Math.max(...values):"none")+", slowest "+Math.max(0,...times)+" ms");
  }
  return {ok,rows,text:[...lines,...rows].join("\n")};
}
function report(folder,o) {
  const {id,engine,result}=load(folder,o),rig=rigOf(result),out={id,title:engine.title,seed:o.seed,level:o.level,size:o.size};
  // Parts that only differ in place print the same way.
  const shapes=new Map(); for (const p of result.parts) { const k=p.size.map(x=>x.toFixed(3))+":"+p.f.length+":"+(p.shape||p.name.replace(/[\s\d]+$/,"")); if (!shapes.has(k)) shapes.set(k,{p,names:[]}); shapes.get(k).names.push(p.name); }
  out.print=[...shapes.values()].map(({p,names})=>({...faults(p),names}));
  out.plates=result.extent.map(x=>+x.toFixed(0));
  const options=Object.fromEntries(["press","directions","together","twist"].filter(k=>rig?.[k]).map(k=>[k,rig[k]]));
  out.assembly=rig?.assembly===false?{ok:null,note:rig.assemblyNote||"checked by the puzzle's own test"}:assembly(rig?.built?rig.built():result.parts,options);
  if (rig) {
    out.play=play(result.parts,rig,o.play);
    const fit=(engine.printFields||[]).find(f=>f[0]==="clearance");
    if (!o.quick && fit) {
      const c=result.recipe.params.clearance,step=fit[4]||.05,turn=(name,to)=>{
        const v=Math.min(fit[3],Math.max(fit[2],+(Math.round(to/step)*step).toFixed(4)));
        try { const r=load(folder,{...o,set:{...o.set,clearance:v}}).result; return {clearance:v,...play(r.parts,rigOf(r),{walks:3,length:12,limit:160,...o.play})}; }
        catch (e) { return {clearance:v,ok:false,faults:[{kind:"build",text:e.message}]}; }
      };
      // `clearance` is the gap per side, so fatter parts mean a smaller gap.
      out.tight=turn("tight",c-.15); out.loose=turn("loose",c+.2);
    }
  }
  out.page=contract(engine,result);
  out.ok=!out.page.length && out.print.every(p=>!p.faults.length) && out.assembly.ok!==false && (!out.play || out.play.ok) && (!out.tight || out.tight.ok) && (!out.loose || out.loose.ok);
  return out;
}
function text(r) {
  const yes=x=>x?"yes":"NO ",lines=[r.title+"  seed "+r.seed+"  level "+r.level+"  size "+r.size];
  const bad=r.print.filter(p=>p.faults.length);
  lines.push(yes(!r.page.length)+"  gives the page everything it shows"); for (const t of r.page) lines.push("       "+t);
  lines.push(yes(!bad.length)+"  prints without supports: "+r.print.length+" shapes, longest ceiling "+Math.max(0,...r.print.map(p=>p.bridge))+" mm, one layout "+r.plates.slice(0,2).join(" x ")+" mm");
  for (const p of bad) for (const f of p.faults.slice(0,6)) lines.push("       "+p.names[0]+": "+f.kind+" "+f.size+" "+f.note+" at "+f.at.join(", "));
  if (r.assembly.ok===null) lines.push("--   assembly: "+r.assembly.note);
  else {
    lines.push(yes(r.assembly.ok)+"  goes together: "+(r.assembly.ok?[r.assembly.base,...r.assembly.steps.map(s=>s.part+" from "+s.from+(s.twist?" with a "+s.twist+" degree twist":""))].join(", "):"stuck with "+r.assembly.stuck.join(", ")));
    if (!r.assembly.ok) for (const [n,w] of Object.entries(r.assembly.why||{}).slice(0,6)) lines.push("       "+n+": "+Object.entries(w).map(([d,t])=>d+" hits "+t).join("; "));
  }
  for (const [k,name] of [["play","moves as designed"],["tight","fatter parts"],["loose","thinner parts"]]) if (r[k]) {
    const p=r[k];
    lines.push(yes(p.ok)+"  "+name+(p.clearance!==undefined?" (gap "+p.clearance+")":"")+": "+(p.legal===undefined?"":p.legal+" legal moves free, "+p.stopped+" of "+p.blocked+" blocked moves stopped"+(p.weakest?", weakest stop "+p.weakest.width+" mm ("+p.weakest.move+")":"")+(k==="play"?", solution of "+p.solution+" moves "+(p.won?"wins":"does not win"):"")));
    for (const f of p.faults) lines.push("       "+f.kind+": "+f.text);
  }
  if (!r.play) lines.push("--   no rig, so moves were not checked");
  return lines.join("\n");
}
module.exports={report,text,many,contract};
if (require.main===module) {
  const a=args(process.argv.slice(2));
  if (a.opt.many) { const r=many(a.folder,a,+a.opt.many,x=>console.log(x)); for (const x of r.rows) console.log(x); process.exit(r.ok?0:1); }
  const r=report(a.folder,{...a,quick:!!+(a.opt.quick||0)});
  console.log(text(r)); if (a.opt.json) fs.writeFileSync(a.opt.json,JSON.stringify(r,null,1));
  process.exitCode=r.ok?0:1;
}
