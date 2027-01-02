// The moving model of a gear maze, for the page, the pictures and the checker.
// A state is {s,k,i}: the train has passed s/360 teeth and the puck sits in
// pocket i of gear k. Without k the puck waits in the way in, or is out (won).
// Where two notches meet the puck belongs to both. The lower gear number is kept.
(() => {
  "use strict";
  const {unit,M,mod,rad,xy,period}=GearMaze;
  function make(layout) {
    const {gears,links,enter,door}=layout, L=unit*period(gears);
    const R=g=>M*g.t/2, home=xy(gears[enter.g],enter.angle,R(gears[enter.g])+GearMesh.wait);
    const face=(k,a)=>mod(gears[k].t*a,unit*gears[k].t);
    // Where each gear meets a neighbour or a doorway.
    const gates=gears.map((g,k)=>[
      ...links.flatMap(e=>e.a===k?[{U:face(k,e.angle),to:e.b,V:face(e.b,e.angle+180)}]:e.b===k?[{U:face(k,e.angle+180),to:e.a,V:face(e.a,e.angle)}]:[]),
      ...[["in",enter],["out",door]].filter(([,d])=>d.g===k).map(([way,d])=>({U:face(k,d.angle),way}))]);
    const at=(k,i,s)=>mod(gears[k].pockets[i]+gears[k].dir*s,unit*gears[k].t);
    const meets=(k,V,s)=>gears[k].pockets.findIndex((_,i)=>at(k,i,s)===V);
    const turned=(g,s)=>({rotate:g.dir*rad(s/g.t),pivot:[g.x,g.y,0]});
    const wheels=s=>Object.fromEntries(gears.flatMap(g=>["Wheel ","Disc "].map(n=>[n+g.t,turned(g,s)])));
    const shift=([x,y])=>({dx:x-home[0],dy:y-home[1]});
    const spot=(k,i,s)=>xy(gears[k],at(k,i,s)/gears[k].t,R(gears[k]));
    const outside=(d,far)=>xy(gears[d.g],d.angle,R(gears[d.g])+far);
    const clock=(g,ds)=>g.dir*ds>0?"counterclockwise":"clockwise";
    const teeth=n=>{ const t=+(Math.abs(n)/unit).toFixed(1); return t+(t===1?" tooth":" teeth"); };
    const pose=x=>({...wheels(x.s),Puck:x.out?shift(outside(door,GearMesh.wait)):x.k===undefined?{dx:0,dy:0}:shift(spot(x.k,x.i,x.s))});
    // The puck in a notch turns about that gear's axle.
    const carried=(k,i,s,ds)=>{ const p=shift(spot(k,i,s)), g=gears[k];
      return {...p,rotate:g.dir*rad(ds/g.t),pivot:[g.x-p.dx,g.y-p.dy,0]}; };
    // The gears that hold the puck, and what stands in its way on each.
    function holders({k,i,s}) {
      const list=[{k,i}];
      for (const g of gates[k]) if (g.to!==undefined && g.U===at(k,i,s)) { const j=meets(g.to,g.V,s); if (j>=0) list.push({k:g.to,i:j}); }
      return list;
    }
    function next(k,i,s,way) {
      const n=unit*gears[k].t, turn=way*gears[k].dir, U=at(k,i,s);
      return gates[k].map(g=>({g,d:mod(turn*(g.U-U),n)||n})).sort((a,b)=>a.d-b.d)[0];
    }
    const settle=(k,i,s)=>{ s=mod(s,L); const h=holders({k,i,s}).sort((a,b)=>a.k-b.k)[0]; return {s,k:h.k,i:h.i}; };
    // Waiting outside, the train turns freely from one notch to the next.
    function facing(s,way) {
      const g=gears[enter.g], V=face(enter.g,enter.angle), n=unit*g.t;
      return Math.min(...g.pockets.map((_,i)=>mod(way*g.dir*(V-at(enter.g,i,s)),n)||n));
    }
    function moves(x) {
      const out=[], {s}=x;
      if (x.out) return out;
      if (x.k===undefined) {
        const g=gears[enter.g], i=meets(enter.g,face(enter.g,enter.angle),s);
        if (i>=0) out.push({id:"in",to:settle(enter.g,i,s),say:"Push the puck into the notch.",path:[{},{Puck:shift(spot(enter.g,i,s))}]});
        for (const way of [1,-1]) { const d=way*facing(s,way);
          out.push({id:"gears"+(way>0?"+":"-"),to:{s:mod(s+d,L)},say:"Turn the "+g.t+"-tooth gear "+clock(g,d)+" until a notch faces the puck.",path:[{},wheels(s+d)]}); }
        return out;
      }
      for (const {k,i} of holders(x)) {
        const g=gears[k];
        for (const e of gates[k]) if (e.way && e.U===at(k,i,s)) {
          if (e.way==="in") out.push({id:"back",to:{s},say:"Pull the puck back out.",path:[{},{Puck:{dx:0,dy:0}}]});
          else out.push({id:"out",to:{s,out:true},say:"Pull the puck out of the other doorway.",path:[{},{Puck:shift(outside(door,GearMesh.wait))}]});
        }
        for (const way of [1,-1]) {
          const {g:e,d}=next(k,i,s,way), ds=way*d;
          if (e.to!==undefined && meets(e.to,e.V,s+ds)<0) continue;
          const where=e.to!==undefined?"until it meets a notch of the "+gears[e.to].t+"-tooth gear":"to the "+(e.way==="in"?"way in":"way out");
          out.push({id:g.t+(way>0?"+":"-"),to:settle(k,i,s+ds),
            say:"Keep the puck in the "+g.t+"-tooth gear. Turn it "+clock(g,ds)+" "+teeth(ds)+", "+where+".",
            path:[{Puck:carried(k,i,s,0)},{...wheels(s+ds),Puck:carried(k,i,s,ds)}]});
        }
      }
      return out;
    }
    // Closed rims, and everything a player may try to lift out.
    // A closed meeting is tested where the notch would have met the rim head on.
    function blocked(x) {
      const out=[], {s}=x, p=pose(x).Puck, lift=(name,from={})=>out.push({id:"lift "+name,path:[{},{[name]:{...from,dz:3}}]});
      if (x.out) return out;
      lift("Puck",p);
      for (const g of gears) { lift("Pin "+g.t); lift("Disc "+g.t,turned(g,s)); }
      if (x.k===undefined) {
        const g=gears[enter.g], V=face(enter.g,enter.angle);
        // Half a tooth or more off, the rim keeps the puck out.
        if (g.pockets.every((_,i)=>{ const d=mod(at(enter.g,i,s)-V,unit*g.t); return Math.min(d,unit*g.t-d)>=unit/2; }))
          out.push({id:"push in",path:[{},{Puck:shift(outside(enter,0))}]});
        return out;
      }
      for (const {k,i} of holders(x)) for (const way of [1,-1]) {
        const {g:e,d}=next(k,i,s,way);
        if (e.to!==undefined && meets(e.to,e.V,s+way*d)<0) out.push({dense:true,id:"closed "+gears[k].t+(way>0?"+":"-"),
          path:[{Puck:carried(k,i,s,0)},{...wheels(s+way*d),Puck:carried(k,i,s,way*d)}]});
      }
      return out;
    }
    // The solver's route, one meeting at a time.
    function route(solution) {
      const ids=[], ride=(k,i,from,to)=>{ for (let s=from,n=0;s!==to;) { if (n++>999) throw Error("Route lost");
        const way=Math.sign(to-s); ids.push(gears[k].t+(way>0?"+":"-")); s+=way*next(k,i,s,way).d; } };
      let k=enter.g, {i,s}=solution.start;
      const before=mod(s-facing(s,-1),L);
      ids.push("gears+","in");
      for (const p of solution.path) { ride(k,i,s,p.s); s=p.s; if (p.to!=="door") { k=p.to; i=p.into; } }
      return {start:{s:before},ids:[...ids,"out"]};
    }
    const a=rad(enter.angle);
    return {moves,blocked,pose,won:x=>!!x.out,route,
      directions:["+z","-z",[Math.cos(a),Math.sin(a),0]],
      twist:Object.fromEntries(gears.map(g=>["Pin "+g.t,{rotate:Math.PI/2,axis:[0,0,1],pivot:[g.x,g.y,0]}]))};
  }
  globalThis.GearRig={make,of(layout,solution) { const rig=make(layout), {start,ids}=rig.route(solution); return {...rig,start,solution:ids}; }};
})();
