// Punchcard. A list of rules becomes a tray of sliders, one bar and a card.
//
// A rule is a dock: "slider `free` may move between two neighbouring places
// while every other slider stands at one of the places in `need`". Each dock is
// one place along the tray where the bar can drop. Dropped, its prongs hold
// every slider but one. Raised, they hold them all. The card has a hole at every
// dock that is in use, so the card picks the rules and the tray stays the same.
//
//   spec = {places:[2,2,2], docks:[{free,from,to,need:[null,[0],[1]]}, ...]}
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.PunchcardMesh) require("./punchcard-mesh.js");
  const {engines,random}=PuzzleLab,M=()=>PunchcardMesh;

  // Every single step of n sliders with two places each. Docks that free the
  // same slider never stand side by side.
  function cube(n) {
    const lists=Array.from({length:n},(_,free)=>Array.from({length:2**(n-1)},(_,w)=>{ let b=0; return {free,from:0,to:1,need:Array.from({length:n},(_,i)=>i===free?null:[w>>b++&1])}; }));
    return {places:Array(n).fill(2),docks:Array.from({length:n*2**(n-1)},(_,e)=>lists[e%n][Math.floor(e/n)])};
  }
  // The Chinese rings as rules: slider i moves while slider i-1 is far and all before it are near.
  const chain=n=>({places:Array(n).fill(2),docks:Array.from({length:n},(_,i)=>({free:i,from:0,to:1,need:Array.from({length:n},(_,j)=>j===i?null:j===i-1?[1]:j<i-1?[0]:[0,1])}))});
  const code=(spec,t)=>t.reduce((a,k,i)=>a*spec.places[i]+k,0);
  function decode(spec,u) { const t=[]; for (let i=spec.places.length-1;i>=0;i--) { t[i]=u%spec.places[i]; u=Math.floor(u/spec.places[i]); } return t; }
  const fits=(d,t)=>t.every((k,i)=>i===d.free?k===d.from||k===d.to:d.need[i].includes(k));
  // Pushes from one position: [dock, new position].
  function pushes(spec,open,u) {
    const t=decode(spec,u),out=[];
    spec.docks.forEach((d,e)=>{ if (open[e] && fits(d,t)) { const v=[...t]; v[d.free]=t[d.free]===d.from?d.to:d.from; out.push([e,code(spec,v)]); } });
    return out;
  }
  function solve(spec,open) {
    const goal=code(spec,spec.places.map(m=>m-1)),from=new Map([[0,null]]),queue=[0];
    for (const u of queue) for (const [e,v] of pushes(spec,open,u)) if (!from.has(v)) { from.set(v,[u,e]); queue.push(v); }
    if (!from.has(goal)) return {reach:queue.length};
    const path=[]; for (let u=goal;from.get(u);u=from.get(u)[0]) path.unshift({dock:from.get(u)[1],to:u});
    return {path,length:path.length,reach:queue.length};
  }
  // Mean number of pushes when every push is picked blindly, from the linear equations.
  function wander(spec,open) {
    const goal=code(spec,spec.places.map(m=>m-1)),seen=[0],at=new Map([[0,0]]);
    for (const u of seen) for (const [,v] of pushes(spec,open,u)) if (!at.has(v)) { at.set(v,seen.length); seen.push(v); }
    if (!at.has(goal)) return Infinity;
    const n=seen.length,A=seen.map((u,i)=>{ const r=Array(n+1).fill(0); r[i]=1; if (u===goal) return r; const p=pushes(spec,open,u); r[n]=1; for (const [,v] of p) r[at.get(v)]-=1/p.length; return r; });
    for (let i=0;i<n;i++) { let k=i; for (let j=i;j<n;j++) if (Math.abs(A[j][i])>Math.abs(A[k][i])) k=j; [A[i],A[k]]=[A[k],A[i]];
      for (let j=0;j<n;j++) if (j!==i && A[j][i]) { const f=A[j][i]/A[i][i]; for (let q=i;q<=n;q++) A[j][q]-=f*A[i][q]; } }
    return A[0][n]/A[0][0];
  }
  // Cards with one way through and no loops: the holes join all positions into a tree.
  function mazes(n,length) {
    const spec=cube(n),E=spec.docks.length,all=2**n,list=[];
    for (let s=0;s<2**E;s++) {
      let k=0; for (let b=s;b;b&=b-1) k++; if (k!==all-1) continue;
      const open=Array.from({length:E},(_,e)=>s>>e&1),r=solve(spec,open);
      if (r.reach===all && r.length===length) list.push({open,length,wander:wander(spec,open)});
    }
    return list.sort((a,b)=>b.wander-a.wander);
  }

  // Positions of the whole object. at: the bar's dock, "off" once it is free.
  const show=s=>JSON.stringify(s),open=s=>JSON.parse(s);
  function rigFor(spec,holes,p) {
    const mesh=M(),{DROP}=mesh,sliders=spec.places.map((_,i)=>"Slider "+(i+1)),last=p.X.length-1,name=e=>"hole "+(holes.slice(0,e+1).filter(Boolean).length);
    const where=s=>s.at==="off"?p.right+6:p.X[s.at],full=s=>({Bar:mesh.stand(p,where(s),s.down?DROP:0),...Object.fromEntries(sliders.map((n,i)=>[n,{dy:s.t[i]*p.step}]))});
    const pose=u=>full(open(u)),bar=(s,x,d)=>({...full(s),Bar:mesh.stand(p,x,d)}),won=u=>open(u).at==="off",ends=spec.places.map(m=>m-1);
    function moves(u) {
      const s=open(u),out=[]; if (s.at==="off") return out;
      const lift=s.down?[bar(s,p.X[s.at],DROP)]:[],x=p.X[s.at];
      spec.docks.forEach((d,e)=>{ if (holes[e] && fits(d,s.t) && !(s.down && s.at===e)) out.push({id:"to "+e,to:show({...s,at:e,down:1}),say:"Drop the bar into "+name(e)+".",path:[...lift,bar(s,x,0),bar(s,p.X[e],0),bar(s,p.X[e],DROP)]}); });
      if (s.down) { const d=spec.docks[s.at],t=[...s.t]; t[d.free]=t[d.free]===d.from?d.to:d.from; const to={...s,t};
        out.push({id:"push "+d.free,to:show(to),say:"Slide slider "+(d.free+1)+(t[d.free]>s.t[d.free]?" away from you.":" towards you."),path:[full(s),full(to)]}); }
      if (s.t.every((k,i)=>k===ends[i])) out.push({id:"off",to:show({...s,at:"off",down:0}),say:"Lift the bar and slide it off the right end.",path:[...lift,bar(s,x,0),bar(s,p.right+6,0)]});
      return out;
    }
    function blocked(u) {
      const s=open(u),out=[]; if (s.at==="off") return out; const x=p.X[s.at];
      if (!s.down) {
        out.push({id:"left!",path:[full(s),bar(s,p.left-30,0)]},{id:"up!",path:[full(s),bar(s,x,-25)]});
        spec.docks.forEach((d,e)=>{ if (!holes[e] || !fits(d,s.t)) out.push({id:"drop "+e+"!",path:[bar(s,p.X[e],0),bar(s,p.X[e],DROP)]}); });
        if (!s.t.every((k,i)=>k===ends[i])) out.push({id:"off!",path:[full(s),bar(s,p.right+6,0)]});
      } else out.push({id:"along!",path:[full(s),bar(s,x+mesh.PITCH,DROP)]},{id:"back!",path:[full(s),bar(s,x-mesh.PITCH,DROP)]});
      s.t.forEach((k,i)=>{ for (const q of [k-1,k+1]) { if (q<0||q>ends[i]) continue; const d=spec.docks[s.at]; if (s.down && d.free===i && [d.from,d.to].includes(q)) continue;
        out.push({id:"slider "+(i+1)+" to "+q+"!",path:[full(s),full({...s,t:s.t.map((v,j)=>j===i?q:v)})]}); } });
      return out;
    }
    const start=show({at:0,down:0,t:spec.places.map(()=>0)}),solution=[]; let u=start;
    for (const step of solve(spec,holes).path||[]) for (const id of ["to "+step.dock,"push "+spec.docks[step.dock].free]) { const m=moves(u).find(m=>m.id===id); if (m) { solution.push(id); u=m.to; } }
    solution.push("off");
    return {start,solution,won,pose,moves,blocked,show:{start:pose(start),win:{...pose(show({at:"off",down:0,t:ends}))}},press:{"Card|Floor":.55,"Tray|Floor":.1}};
  }

  const lengths=[3,5,7],memo=new Map();
  engines.punchcard={
    title:"Punchcard",subtitle:"Get the bar off",
    fields:[["length","Pushes needed",3,7,2]],
    printFields:[["clearance","Gap per side (mm)",.2,.4,.05]],
    defaults:level=>({length:lengths[Math.min(level,2)],clearance:.3}),
    build(params,level,seed) {
      const n=3,length=params.length; if (!memo.has(length)) memo.set(length,mazes(n,length));
      const list=memo.get(length),pick=list[random(seed)(Math.max(1,Math.ceil(list.length/6)))],spec=cube(n),p=M().plan(spec,params.clearance);
      const parts=M().parts(p,pick.open),rig=rigFor(spec,pick.open,p),startText="The bar is stuck on the tray.",winText="The bar is off.";
      return {layout:{open:pick.open.join("")},spec,plan:p,open:pick.open,parts,rig,walkthrough:PuzzleRig.walkthrough(parts,rig,{start:startText,end:winText}),path:rig.solution,startText,winText,
        setupText:"Turn the tray over and push the card out. Pull all three sliders towards you, slide the bar on from the left and push the card back in from below.",
        metric:[length,"pushes"],secondary:[pick.open.filter(Boolean).length,"holes"],difficulty:{metric:"pushes",value:length,unit:"pushes"},
        difficultyNote:"The fewest pushes from a complete search. A player who picks blindly needs about "+Math.round(pick.wander)+".",
        rules:"Lift the bar, slide it along and let it drop where there is a hole and all three sliders fit. Dropped, it lets go of exactly one slider. The bar comes off at the right end when all three sliders are pushed away from you.",
        print:"The tray upside down, the sliders, the floor and the card flat, the bar on its side. No supports.",
        solution:rig.solution.join(", "),reusable:true};
    },
    page:{
      note:"One tray, one bar and a card full of holes. A new card makes a new puzzle out of the same parts.",
      steps:()=>["Lift the bar a little and slide it along the tray.","Over a hole it drops, if all three sliders let it in. Dropped, it frees one slider. Push that one.","Get all three sliders to the far side and the bar slides off at the right."],
      info:r=>r.metric[0]+" pushes · "+r.secondary[0]+" holes",
      kit:()=>"For another puzzle print only a new card. It is pushed in from below."
    }
  };
  globalThis.Punchcard={cube,chain,code,decode,fits,pushes,solve,wander,mazes,rigFor};
})();
