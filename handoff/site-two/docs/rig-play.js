// Everything the page needs to show and play any puzzle that has a rig and engine.page.
// A move may also carry
//   part    the part a player takes hold of. Default: whichever parts it moves
//   label   the words on its button, when say would give the outcome away
// A blocked move with a label is listed beside the legal ones. why says what stopped it.
(() => {
  "use strict";
  const G=PuzzleGeometry, $=id=>document.getElementById(id), ready=new WeakMap();
  const still=()=>globalThis.matchMedia?.("(prefers-reduced-motion: reduce)").matches;
  const pageOf=r=>PuzzleLab.engines[r.recipe.family]?.page;
  const handles=r=>!!(r.rig && pageOf(r)) && r.recipe.family!=="snake";    // The Snake has its own controls.
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const moving=move=>[...new Set(move.path.flatMap(p=>Object.keys(p)))];
  const movers=move=>move.part?[move.part]:moving(move);
  const words=move=>move.label||move.say||"";

  // One camera frame for the whole solution, and the part to light up in each step.
  function prepare(result) {
    if (!ready.has(result.rig)) {
      const rig=PuzzleRig.rigOf(result), steps=result.walkthrough, every=Math.ceil(steps.length/12);
      for (const s of steps) if (s.move!==undefined) s.lead=movers(rig.moves(s.from).find(m=>m.id===s.move));
      // A part that stands still is the same object in every frame. Measure it once.
      const shown=new Set(steps.filter((s,i)=>i%every===0 || i===steps.length-1).flatMap(s=>s.parts));
      ready.set(result.rig,{rig,frame:PuzzleViewer.measure([...shown].flatMap(p=>G.assemble(p).v))});
    }
    return ready.get(result.rig);
  }
  // Lift the parts apart in the order they stand, each layer clear of the one below.
  function explode(result,part,span) {
    const layer=p=>Math.round(p.center[2]*2), at=new Map();
    for (const p of result.parts) at.set(layer(p),Math.max(at.get(layer(p))||0,p.size[2]/2));
    const keys=[...at.keys()].sort((a,b)=>a-b); let top=-Infinity, lift=0;
    for (const k of keys) {
      const half=at.get(k); lift=Math.max(lift,top-(k/2-half)); top=k/2+lift+half+span*.07;
      if (k===layer(part)) break;
    }
    return [0,0,lift];
  }

  // Shortest way to a win, or null when none turns up within the cap.
  function search(rig,from,{states=40000,ms=700}={}) {
    const seen=new Map([[JSON.stringify(from),null]]), queue=[from], end=Date.now()+ms;
    for (const state of queue) {
      if (rig.won(state)) {
        const route=[];
        for (let e=seen.get(JSON.stringify(state));e;e=seen.get(JSON.stringify(e.state))) route.unshift(e);
        return route;
      }
      if (seen.size>states || Date.now()>end) return null;
      for (const m of rig.moves(state)) {
        const k=JSON.stringify(m.to);
        if (!seen.has(k)) { seen.set(k,{state,id:m.id}); queue.push(m.to); }
      }
    }
    return null;
  }
  const turned=(a={},b={},t)=>{
    const o={...a,...b};
    for (const k of ["rotate","dx","dy","dz"]) if (a[k] || b[k]) o[k]=(a[k]||0)+((b[k]||0)-(a[k]||0))*t;
    return o;
  };
  // A blocked move runs up to its last leg, leans on the stop and comes back.
  function nudge(rig,state,move) {
    const now=rig.pose(state)||{}, path=move.path.map(p=>({...p})), last=path.pop(), before={...now,...Object.assign({},...path)}, lean={};
    let free=true;
    for (const [name,p] of Object.entries(last)) {
      const a=before[name]||{}, b=p||{};
      if (a.matrix || b.matrix) { free=false; continue; }
      const far=Math.hypot(...["dx","dy","dz"].map(k=>(b[k]||0)-(a[k]||0)))+25*Math.abs((b.rotate||0)-(a.rotate||0));
      lean[name]=turned(a,b,Math.min(1,1.6/(far||1)));
    }
    const out=free?[...path,lean]:path, back=out.slice(0,-1).reverse();
    // Every part that moved must be named on the way home too.
    const home=Object.fromEntries(Object.keys(Object.assign({},...out)).map(n=>[n,out[0][n]||now[n]||{}]));
    return {...move,to:state,path:[{...home,...out[0]},...out.slice(1),...back.slice(0,-1),home]};
  }

  class RigPlay {
    constructor(player,viewer) {
      this.player=player; this.viewer=viewer;
      const box=this.box=document.createElement("div");
      box.id="rigMoves"; box.hidden=true;
      box.setAttribute("role","group"); box.setAttribute("aria-label","Moves");
      $("turnPanel").after(box);
      for (const [id,act] of [["turnUndo",()=>this.undo()],["turnHint",()=>this.hint()],["turnRestart",()=>this.reset()]]) {
        const other=$(id).onclick;
        $(id).onclick=e=>this.active?act():other?.(e);
      }
      const canvas=viewer.canvas; let down;
      canvas.addEventListener("pointerdown",e=>{ down=e.isPrimary?[e.clientX,e.clientY]:null; });
      canvas.addEventListener("pointerup",e=>{
        if (!this.active || !down || Math.hypot(e.clientX-down[0],e.clientY-down[1])>6) return;
        const b=canvas.getBoundingClientRect(); this.tap(this.pick(e.clientX-b.left,e.clientY-b.top));
      });
    }
    render(r,name) {
      const mine=handles(r);
      this.active=mine && name==="try";
      this.box.hidden=!this.active;
      if (!mine) { this.game=null; return false; }
      const old=this.game;
      this.game=r; this.rig=prepare(r).rig;
      if (!old || old.recipe.family!==r.recipe.family || !same(old.layout,r.layout)) { this.history=[]; this.state=this.rig.start; this.route=null; }
      if (!this.active) return false;
      $("turnPanel").hidden=false;
      this.show();
      return true;
    }
    reset() { this.history=[]; this.state=this.rig.start; this.route=null; this.show(); }
    parts() { return PuzzleRig.frame(this.game.parts,this.rig,this.state); }
    choices() {
      const legal=this.rig.moves(this.state), stops=(this.rig.blocked?.(this.state)||[]).map(m=>({...m,stop:true}));
      // In one fixed order, so the list never shows which moves are stopped.
      return [...legal,...stops].sort((a,b)=>String(a.part||"").localeCompare(String(b.part||""),"en",{numeric:true}) || String(a.id).localeCompare(String(b.id),"en",{numeric:true}));
    }
    status(caption) {
      const n=this.history.length, won=this.rig.won(this.state), best=this.rig.solution.length;
      $("turnCount").textContent=n+(n===1?" move":" moves");
      $("turnUndo").disabled=!n; $("turnHint").disabled=won;
      this.list(null,won);
      return won?"Solved in "+n+" moves. You win!"+(n>best?" How to solve takes "+best+".":""):caption||"Tap a part, or pick a move.";
    }
    list(only,won=this.rig.won(this.state)) {
      const all=this.choices().filter(words), some=only||all;
      const count={}, seen={};
      for (const m of all) count[words(m)]=(count[words(m)]||0)+1;
      this.buttons=new Map();
      this.box.replaceChildren(...(won?[]:some).map(m=>{
        const b=document.createElement("button");
        // Ways that read alike get a number.
        const text=words(m); seen[text]=(seen[text]||0)+1;
        b.textContent=text+(count[text]>1?" Way "+seen[text]+" of "+count[text]+".":""); b.onclick=()=>this.play(m);
        b.onpointerenter=b.onfocus=()=>this.light(movers(m)); b.onpointerleave=b.onblur=()=>this.light();
        this.buttons.set(m.id,b);
        return b;
      }));
      if (only && some.length<all.length) {
        const b=document.createElement("button");
        b.className="text"; b.textContent="All moves"; b.onclick=()=>{ this.list(); this.light(); };
        this.box.append(b);
      }
    }
    // Light the parts a move takes hold of, without disturbing a move in progress.
    light(names=[]) {
      if (!this.active || this.player.running) return;
      const frame=this.player.steps.at(Math.ceil(this.player.cursor));
      const said=$("instruction").textContent;
      frame.lit=names; this.player.draw(); $("instruction").textContent=said;
    }
    start(steps,rig=this.rig) {
      this.player.start({recipe:this.game.recipe,parts:this.game.parts,rig,frame:prepare(this.game).frame,walkthrough:steps});
    }
    show(caption) { this.start([{parts:this.parts(),state:this.state,caption:this.status(caption)}]); }
    // Run one move forwards, or backwards for Undo.
    run(move,from,before,after,back=false) {
      const {length}=PuzzleRig.legs(this.game.parts,this.rig,from,move);
      const steps=[before,{...after,from,move:move.id,lead:movers(move),duration:Math.round(Math.min(2200,360+9*length.reduce((a,b)=>a+b,0)))}];
      this.start(steps,{...this.rig,moves:()=>[move]});
      const goal=back?0:1;
      if (back) this.player.seek(1);
      if (still()) this.player.seek(goal); else this.player.run(goal,false);
    }
    play(m) {
      if (m.stop) {
        const say=m.why||"Something stops that move.", parts=this.parts();
        this.status(); this.run(nudge(this.rig,this.state,m),this.state,{parts,caption:say},{parts,caption:say});
        return;
      }
      const from=this.state, parts=this.parts();
      this.history.push({from,m}); this.state=m.to;
      if (this.route?.[0]?.id===m.id && same(this.route[0].state,from)) this.route.shift(); else this.route=null;
      const caption=this.status(m.say);
      this.run(m,from,{parts,caption},{parts:this.parts(),caption});
    }
    undo() {
      const last=this.history.pop(); if (!last) return;
      const parts=this.parts(); this.state=last.from; this.route=null;
      const caption=this.status("Move undone. Pick another.");
      this.run(last.m,last.from,{parts:this.parts(),caption},{parts,caption},true);
    }
    // Follow the stored solution while on it. Otherwise look for a short way.
    plan() {
      if (this.route?.length) return this.route;
      let state=this.rig.start; const route=[];
      for (const id of this.rig.solution) { const m=this.rig.moves(state).find(m=>m.id===id); route.push({state,id}); state=m.to; }
      const at=route.findIndex(e=>same(e.state,this.state));
      return this.route=at>=0?route.slice(at):search(this.rig,this.state);
    }
    hint() {
      this.player.seek(this.player.last);
      const next=this.plan()?.[0];
      if (!next) { $("instruction").textContent="No short way found from here. Undo a few moves, or restart."; return; }
      this.list();
      const move=this.rig.moves(this.state).find(m=>m.id===next.id), b=this.buttons.get(next.id);
      this.light(movers(move));
      b?.classList.add("suggested"); b?.scrollIntoView({block:"nearest"});
      $("instruction").textContent="Try this. "+(b?.textContent||words(move));
    }
    tap(name) {
      if (!name || this.rig.won(this.state)) return;
      if (this.player.running) this.player.seek(this.player.last);
      const all=this.choices(), held=all.filter(m=>m.part===name), list=held.length?held:all.filter(m=>moving(m).includes(name));
      const named=list.filter(words);
      if (!list.length) { $("instruction").textContent=name+" does not move here. Try another part."; return; }
      if (named.length>1) { this.list(named); this.light([name]); $("instruction").textContent="Pick a move for this part."; return; }
      this.play(named[0]||list[0]);
    }
    // The part under a point of the canvas, seen through the viewer's own camera.
    pick(x,y) {
      const {viewer,game}=this, {canvas,model}=viewer, w=canvas.clientWidth, h=canvas.clientHeight;
      const c=Math.cos(viewer.yaw), s=Math.sin(viewer.yaw), a=Math.cos(viewer.pitch), b=Math.sin(viewer.pitch), scale=viewer.scale?viewer.scale*h/canvas.height:.92*viewer.factor*Math.min(w,h);
      const u=(x-w/2)/scale, v=(h/2-y)/scale; let best=-Infinity, name=null;
      model.meshes.forEach((mesh,i)=>{
        const p=mesh.v.map(([x,y,z])=>[c*x+s*y-u,-s*b*x+c*b*y+a*z-v,s*a*x-c*a*y+b*z]);
        for (const [i0,i1,i2] of mesh.f) {
          const A=p[i0],B=p[i1],C=p[i2], ab=A[0]*B[1]-A[1]*B[0], bc=B[0]*C[1]-B[1]*C[0], ca=C[0]*A[1]-C[1]*A[0];
          if (ab<0 || bc<0 || ca<0) continue;
          const sum=ab+bc+ca; if (sum<1e-12) continue;
          const z=(bc*A[2]+ca*B[2]+ab*C[2])/sum;
          if (z>best) { best=z; name=game.parts[i].name; }
        }
      });
      return name;
    }
  }
  // Some puzzles come in one size only.
  const sized=family=>{ const {defaults}=PuzzleLab.engines[family]; return !same(defaults(1,0),defaults(1,2)); };
  globalThis.RigPlay=RigPlay;
  globalThis.PuzzleRigPlay={handles,prepare,explode,search,nudge,movers,sized};
})();
