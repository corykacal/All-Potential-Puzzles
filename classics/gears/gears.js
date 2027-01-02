// Gear maze. One puck rides in pockets on meshed gears. Integer model.
// Time s counts teeth passed by every gear, in units of 1/360 tooth.
// Angles are whole degrees, so a pocket on a gear with t teeth stands at
// U = t * angle, also a whole number of 1/360 teeth.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab, unit=360;
  const mod=(a,n)=>((a%n)+n)%n;
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const M=3;                       // module, mm
  const channel=6;                 // pocket and channel reach past the pitch circle
  const radius=t=>M*t/2;
  const rad=a=>a*Math.PI/180;
  const xy=(g,a,r)=>[g.x+r*Math.cos(rad(a)),g.y+r*Math.sin(rad(a))];
  const period=gears=>gears.reduce((l,g)=>l/gcd(l,g.t)*g.t,1);

  // Tooth sets with small common periods. All counts in a set differ, so a
  // gear only fits its own place.
  const sets={3:[[12,15,20],[12,16,24],[12,18,24],[15,20,24]],
    4:[[12,15,20,24],[12,16,18,24]],5:[[12,15,16,20,24]]};

  // ---- exact solver ------------------------------------------------------
  // layout.gears: {t,x,y,dir,grid,pockets:[U at home]}
  // layout.links: {a,b,angle}, angle measured at a. enter and door: {g,angle}
  // The puck starts outside, and can always be drawn back out and put in again
  // later. So every turn that brings a notch to the way in is a start.
  function graph(layout) {
    const {gears,links,door,enter}=layout, L=unit*period(gears);
    const events=gears.map((g,k)=>{
      const n=unit*g.t, list=[];
      for (const e of links) for (const [me,to,angle] of [[e.a,e.b,e.angle],[e.b,e.a,e.angle+180]])
        if (me===k) list.push({kind:"link",to,U:mod(g.t*angle,n),V:mod(gears[to].t*(angle+180),unit*gears[to].t)});
      if (door.g===k) list.push({kind:"door",U:mod(g.t*door.angle,n)});
      return list;
    });
    const at=(k,i,s)=>mod(gears[k].pockets[i]+gears[k].dir*s,unit*gears[k].t);
    const facing=(k,V,s)=>gears[k].pockets.findIndex((_,i)=>at(k,i,s)===V);
    // Ride one way until something blocks. Report each opening passed.
    function ride(k,i,s,way) {
      const n=unit*gears[k].t, U=at(k,i,s), turn=way*gears[k].dir, passed=[];
      const order=events[k].map(e=>({e,d:mod(turn*(e.U-U),n)||n})).sort((a,b)=>a.d-b.d);
      // The same pocket faces the same neighbour pocket again after L.
      for (let lap=0;lap<L;lap+=n) for (const {e,d} of order) {
        const when=s+way*(lap+d);
        if (e.kind==="door") { passed.push({door:true,s:when}); continue; }
        const j=facing(e.to,e.V,when);
        if (j<0) return {passed,end:when,stop:"gear",by:e.to};
        passed.push({g:e.to,i:j,s:when});
      }
      return {passed,end:way*Infinity,stop:"none"};
    }
    // An arc is everything the puck can reach without changing gear.
    const arcs=[], ids=new Map();
    function arc(k,i,s) {
      const fwd=ride(k,i,s,1), key=k+","+i+","+(fwd.stop==="none"?"free":mod(fwd.end,L));
      if (ids.has(key)) return arcs[ids.get(key)];
      const back=ride(k,i,s,-1), list=[...back.passed,...fwd.passed];
      if (fwd.stop!=="none") for (const e of events[k]) if (e.U===at(k,i,s)) {
        if (e.kind==="link") { const j=facing(e.to,e.V,s); if (j>=0) list.push({g:e.to,i:j,s}); }
        if (e.kind==="door") list.push({door:true,s});
      }
      const a={id:arcs.length,g:k,i,lo:back.end,hi:fwd.end,stops:[back.stop,fwd.stop],
        doors:list.filter(p=>p.door).map(p=>p.s),
        openings:list.filter(p=>!p.door).sort((a,b)=>a.s-b.s)};
      ids.set(key,a.id); arcs.push(a);
      return a;
    }
    const n=unit*gears[enter.g].t, face=mod(gears[enter.g].t*enter.angle,n), starts=[];
    for (const [i,U] of gears[enter.g].pockets.entries())
      for (let s=mod(gears[enter.g].dir*(face-U),n);s<L;s+=n) starts.push({i,s,arc:arc(enter.g,i,s).id});
    for (const a of arcs) for (const o of a.openings) o.arc=arc(o.g,o.i,o.s).id;
    const dist=new Map(starts.map(e=>[e.arc,0])), queue=[...dist.keys()].map(i=>arcs[i]);
    for (const a of queue) for (const o of a.openings) if (!dist.has(o.arc)) {
      dist.set(o.arc,dist.get(a.id)+1); queue.push(arcs[o.arc]);
    }
    return {L,arcs,starts,dist,at,facing,ride};
  }

  // Fewest changes of gear, then least turning. Times run on without wrap.
  function solve(layout,model=graph(layout)) {
    const {arcs,starts,dist,L}=model, ends=arcs.filter(a=>a.doors.length);
    if (!ends.length) return null;
    const hops=Math.min(...ends.map(a=>dist.get(a.id)));
    // An arc keeps one copy of each time. Move it to the whole period nearest s.
    // A ring has no ends, so there every opening moves on its own.
    const ring=a=>!Number.isFinite(a.lo), snap=(d,s)=>L*Math.round((s-d)/L);
    const shift=(a,s)=>ring(a)?0:snap((a.lo+a.hi)/2,s), when=(n,s)=>s+(ring(n.a)?snap(s,n.s):n.shift);
    let front=new Map(starts.map(({i,s,arc},k)=>[k,{a:arcs[arc],s,shift:shift(arcs[arc],s),total:0,start:{i,s},path:[]}]));
    for (let h=0;h<hops;h++) {
      const next=new Map();
      for (const n of front.values()) for (const o of n.a.openings) {
        if (dist.get(o.arc)!==h+1) continue;
        const s=when(n,o.s), total=n.total+Math.abs(s-n.s), to=arcs[o.arc];
        const key=o.arc+","+mod(s,L), old=next.get(key);
        if (!old || total<old.total) next.set(key,{a:to,s,shift:shift(to,s),total,start:n.start,
          path:[...n.path,{s,from:n.a.g,pocket:n.a.i,to:o.g,into:o.i}]});
      }
      front=next;
    }
    let best;
    for (const n of front.values()) for (const d of n.a.doors) {
      const s=when(n,d), total=n.total+Math.abs(s-n.s);
      if (!best || total<best.total) best={total,start:n.start,path:[...n.path,{s,from:n.a.g,pocket:n.a.i,to:"door"}]};
    }
    return {hops,teeth:best.total/unit,start:best.start,path:best.path};
  }

  // ---- quality -----------------------------------------------------------
  // A careless player puts the puck in at any notch, rides one way, changes
  // gear at an opening half the time, and turns back when stuck. After 30 moves
  // they draw it out and start again. Count entries, changes and reversals.
  function wander(layout,model,rand,cap=5000) {
    let k,i,s,way;
    for (let moves=1;moves<=cap;moves++) {
      if (moves%30===1) { ({i,s}=model.starts[rand(model.starts.length)]); k=layout.enter.g; way=rand(2)?1:-1; }
      const r=model.ride(k,i,s,way);
      let p;
      for (const q of r.passed) if (q.door || rand(2)) { p=q; break; }
      if (p?.door) return moves;
      if (p) { k=p.g; i=p.i; s=mod(p.s,model.L); way=rand(2)?1:-1; }
      else if (Number.isFinite(r.end)) { s=mod(r.end-way,model.L); way=-way; }
    }
    return cap;
  }
  // Side openings along the solution.
  const ways=a=>new Set(a.openings.map(o=>o.arc)).size;
  function stray({arcs,starts,L},sol) {
    const route=[arcs[starts.find(e=>e.i===sol.start.i && e.s===sol.start.s).arc]];
    for (const p of sol.path.slice(0,-1)) route.push(arcs[route.at(-1).openings.find(o=>
      o.g===p.to && o.i===p.into && mod(o.s-p.s,L)===0).arc]);
    return route.reduce((n,a,i)=>n+ways(a)-(i?1:0)-(i<route.length-1?1:0),0);
  }
  function measure(layout,model=graph(layout),trials=200) {
    const sol=solve(layout,model), rand=random(12345), {arcs,starts,dist,L}=model;
    const degree=arcs.map(ways);
    const runs=Array.from({length:trials},()=>wander(layout,model,rand)).sort((x,y)=>x-y);
    return {arcs:arcs.length,hops:sol?.hops,teeth:sol?.teeth,
      deadEnds:degree.filter(d=>d<=1).length,meanChoices:+(degree.reduce((x,y)=>x+y,0)/arcs.length).toFixed(2),
      wrongTurnings:sol?stray(model,sol):0,
      deepest:Math.max(...dist.values()),randomMedian:runs[trials>>1],randomTenth:runs[Math.floor(trials/10)]};
  }

  // ---- generator ---------------------------------------------------------
  const arcGap=(t,a,b)=>{ const d=mod(a-b,360); return rad(Math.min(d,360-d))*radius(t); };
  const need={door:18,ways:40};   // mm of arc between features
  function place(rand,set) {
    const order=set.slice();
    for (let i=order.length-1;i>0;i--) { const j=rand(i+1); [order[i],order[j]]=[order[j],order[i]]; }
    const gears=[{t:order[0],x:0,y:0,dir:1}], links=[];
    for (const t of order.slice(1)) {
      let done=false;
      for (let tries=0;tries<60 && !done;tries++) {
        const a=rand(gears.length), angle=5*rand(72), A=gears[a];
        const [x,y]=xy(A,angle,radius(A.t)+radius(t));
        if (gears.every((g,k)=>k===a || Math.hypot(g.x-x,g.y-y)>=radius(g.t)+radius(t)+2*channel+1.6)) {
          links.push({a,b:gears.length,angle}); gears.push({t,x,y,dir:-A.dir}); done=true;
        }
      }
      if (!done) return null;
    }
    for (const c of ["x","y"]) {
      const lo=Math.min(...gears.map(g=>g[c]-radius(g.t))), hi=Math.max(...gears.map(g=>g[c]+radius(g.t)));
      if (hi-lo+2*(channel+5)>212) return null;
      for (const g of gears) g[c]-=(lo+hi)/2;
    }
    const faces=k=>links.flatMap(e=>e.a===k?[e.angle]:e.b===k?[mod(e.angle+180,360)]:[]);
    // Timing lines must not line up again with the wheel turned.
    if (gears.some((g,k)=>PuzzleGeometry.range(g.t-1).some(j=>faces(k).every(a=>
      faces(k).some(b=>arcGap(g.t,a+360*(j+1)/g.t,b)<7))))) return null;
    const doors=[];
    for (const [k,g] of gears.entries()) for (let a=0;a<360;a+=5) {
      if (!faces(k).every(b=>arcGap(g.t,a,b)>=need.door)) continue;
      const u=[Math.cos(rad(a)),Math.sin(rad(a))];
      // The exit lane must run clear to a nearby edge.
      if (gears.every((h,j)=>{
        const dx=h.x-g.x,dy=h.y-g.y,f=dx*u[0]+dy*u[1],side=Math.abs(dx*u[1]-dy*u[0]);
        return j===k || (f+radius(h.t)<=radius(g.t)+12 && (f<0 || side>=radius(h.t)+2*channel+2));
      })) doors.push({g:k,angle:a});
    }
    if (!doors.length) return null;
    const door=doors[rand(doors.length)], lip=d=>xy(gears[d.g],d.angle,radius(gears[d.g].t)+channel);
    const far=doors.filter(d=>Math.hypot(...lip(d).map((v,i)=>v-lip(door)[i]))>=need.ways);
    return far.length?{gears,links,door,enter:far[rand(far.length)]}:null;
  }
  // Pockets sit on one tooth grid per gear. The grid of a child is set so
  // that its pockets and its parent's reach their contact at the same time.
  function pockets(rand,{gears,links},fill=68) {
    gears.forEach((g,k)=>{
      const e=links.find(e=>e.b===k);
      if (!e) g.grid=rand(unit);
      else {
        const A=gears[e.a], s=mod(A.dir*(A.t*e.angle-A.grid),unit);
        g.grid=mod(g.t*(e.angle+180)-g.dir*s,unit);
      }
      const n=Math.max(3,Math.round(g.t/2*(fill+rand(25))/100)), used=[];
      for (let tries=0;tries<200 && used.length<n;tries++) {
        const j=rand(g.t);
        if (used.every(u=>Math.min(mod(u-j,g.t),mod(j-u,g.t))>=2)) used.push(j);
      }
      g.pockets=used.sort((a,b)=>a-b).map(j=>unit*j+g.grid);
    });
  }
  // One gear dropped in j teeth off. Everything beyond it is unaffected.
  function misplace(layout,k,j) {
    const wrong=structuredClone(layout), g=wrong.gears[k];
    g.pockets=g.pockets.map(U=>mod(U+unit*j,unit*g.t));
    return wrong;
  }
  // Easiest to hardest: gears, fewest changes of gear to aim for.
  const levels=[[3,2],[4,3],[5,4],[5,6]];
  // Random notches are nearly always easy. Move one notch at a time and keep
  // what lengthens the shortest route, then what adds wrong turnings to it.
  function search(count,aim,seed,limit=400000) {
    const rand=random(seed), pick=sets[count]; let best;
    const worth=layout=>{
      const model=graph(layout), ends=model.arcs.filter(a=>a.doors.length && model.dist.has(a.id));
      if (!ends.length) return -1;
      const hops=Math.min(...ends.map(a=>model.dist.get(a.id)));
      if (hops<aim) return 100*hops;
      return hops>aim?-1:100*hops+Math.min(stray(model,solve(layout,model)),3*hops);
    };
    for (let n=0,good=0;n<limit && good<(aim>5?2:4);) {
      n++;
      let layout=place(rand,pick[rand(pick.length)]);
      if (!layout) continue;
      pockets(rand,layout,55);
      let now=worth(layout);
      for (let still=0;still<300;still++) {
        const next=structuredClone(layout), g=next.gears[rand(count)], what=rand(3), L=unit*g.t; n++;
        if (what && g.pockets.length>3) g.pockets.splice(rand(g.pockets.length),1);
        if (what<2) {
          const U=mod(unit*rand(g.t)+g.grid,L);
          if (g.pockets.every(p=>Math.min(mod(p-U,L),mod(U-p,L))>=2*unit)) g.pockets.push(U);
        }
        const score=worth(next);
        if (score<now) continue;
        if (score>now) still=0;
        layout=next; now=score;
      }
      if (now<100*aim) continue;
      good++;
      if (!best || now>best.now) best={now,layout};
    }
    if (!best) throw Error("No gear maze found. Try another seed or fewer changes.");
    for (const g of best.layout.gears) g.pockets.sort((a,b)=>a-b);
    return best.layout;
  }
  // The rig needs GearMaze, so it is loaded when a maze is first built.
  const rigFor=(layout,solution)=>{
    if (!globalThis.GearRig && typeof require==="function") require("./gears-rig.js");
    return GearRig.of(layout,solution);
  };
  engines.gears={
    name:"Gear Maze",title:"Gear Maze",subtitle:"Cross the gears",
    defaults:level=>({gears:levels[level][0],changes:levels[level][1],clearance:.8}),
    fields:[["gears","Gears",3,5],["changes","Changes of gear",1,6]],
    printFields:[["clearance","Gap around the puck (mm)",.6,1,.05]],
    build(p,level,seed) {
      const layout=search(p.gears,p.changes,seed), solution=solve(layout), quality=measure(layout);
      const parts=globalThis.GearMesh?GearMesh.parts(layout,p):[];
      const result={layout,route:solution,quality,parts,metric:[solution.hops,solution.hops===1?"change of gear":"changes of gear"],
        secondary:[layout.gears.length,"gears"],difficulty:{metric:"changes",value:solution.hops,unit:"changes of gear"},
        difficultyNote:"This is the fewest changes of gear from one doorway to the other. The solver tried every position.",
        startText:"The yellow puck waits in one doorway.",winText:"The puck comes out of the other doorway.",
        setupText:"Put the puck in either doorway. The gears may stand anywhere.",
        rules:"Turning one gear turns them all. The puck rides in a notch. It changes gear only where two notches meet. A closed rim stops it.",
        print:"Print every part as it lies, without supports. Drop in the wheels with their lines joined. Press each disc onto the wheel it fits. Drop in each pin and give it a quarter turn with a coin.",
        solution:"",reusable:false};
      if (!parts.length || !globalThis.PuzzleRig) return result;
      const rig=rigFor(layout,solution);
      result.rig=rig;
      result.walkthrough=PuzzleRig.walkthrough(parts,rig,{start:"The puck waits in a doorway. Turn the gears to match this picture.",end:"You win."});
      result.solution=result.walkthrough.slice(1).map((x,i)=>i+1+". "+x.caption).join("\n");
      return result;
    },
    page:{
      note:"Gears with different tooth counts bring different notches together. More gears and more changes make a longer maze.",
      steps:()=>["Put the yellow puck in a doorway. Turn the gears until a notch faces it, then push it in.",
        "Push the puck or turn any gear. All the gears move together.",
        "Where two notches meet, the puck can change gear. A closed rim stops everything.",
        "Bring the puck out of the other doorway to win."],
      info:r=>r.layout.gears.length+" gears · "+r.metric.join(" "),
      kit:()=>"Each new maze is a new print. To play again, take the puck back the other way."
    }
  };
  globalThis.GearMaze={unit,M,channel,radius,mod,gcd,rad,xy,period,sets,graph,solve,measure,wander,place,pockets,misplace,levels,search};
})();
