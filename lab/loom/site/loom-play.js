// Playing Loom on the website. Take hold of the fish or of a float and drag it. It stops where plastic
// meets plastic, and pressing on lights the one leg and the one wall that touch. An outline shows
// where the part will come to rest. Load after rig-play.js, player.js and the diagrams, before workshop.js.
// It hooks into the existing player and panel, so workshop.js needs no branch for Loom.
(() => {
  "use strict";
  const A=LoomArt, {P}=A, {Game,say,after,capital}=LoomPage, $=id=>document.getElementById(id), NS="http://www.w3.org/2000/svg";
  const mine=r=>r?.recipe?.family==="loom", still=()=>matchMedia("(prefers-reduced-motion: reduce)").matches;
  const el=(name,attrs={},inside="")=>{ const e=document.createElementNS(NS,name); for (const k in attrs) e.setAttribute(k,attrs[k]); e.innerHTML=inside; return e; };
  const away=3.7;                                          // steps a free fish swims on, clear of the last rail

  const view={active:false,name:"",pose:null,held:null,
    open(result,name,player) {
      this.player=player;
      if (!this.svg) this.build();
      if (this.result?.layout!==result.layout) {
        this.result=result; this.card=result.card; this.game=new Game(result.card); this.fill();
        address({...result.recipe,seed:result.layout.fish});
      }
      this.stop(); this.active=true; this.name=name; this.release();
      document.querySelector(".stage").classList.add("loom");
      $("turnPanel").hidden=name!=="start"; this.next.hidden=false; $("walkControls").hidden=name!=="solve";
      this.svg.classList.toggle("playing",name==="start");
      if (name==="solve") player.start(result);
      else if (name==="win") { this.place([...result.walkthrough.at(-1).at.map((v,i)=>i?v:v+away)],true); $("instruction").textContent=result.winText; }
      else { this.place(this.rest(),this.game.won); this.status(); }
    },
    close() {
      if (!this.svg) return;
      this.stop(); this.release(); this.active=false; this.next.hidden=true;
      document.querySelector(".stage").classList.remove("loom");
    },
    // ---- The stage
    build() {
      this.svg=el("svg",{id:"loomStage",role:"group","aria-label":"The fish in its frame. Drag the fish or a float. With the keyboard, pick one and use the arrow keys."});
      document.querySelector(".stage").append(this.svg);
      this.next=document.createElement("button"); this.next.id="loomNext"; this.next.textContent="Next fish";
      this.next.onclick=()=>this.nextFish(); $("turnPanel").append(this.next);
      // Shown while there are no finished parts to print. loom.css hides the download then.
      const note=document.createElement("small"); note.id="loomNote"; note.textContent="The files to print are not ready yet."; $("kitNote").after(note);
      for (const [id,act] of [["turnUndo","undo"],["turnHint","hint"],["turnRestart","restart"]]) {
        const other=$(id).onclick;
        $(id).onclick=e=>this.active?this[act]():other?.(e);
      }
      this.svg.addEventListener("pointerdown",e=>this.grab(e));
      this.svg.addEventListener("pointermove",e=>this.move(e));
      for (const t of ["pointerup","pointercancel","lostpointercapture"]) this.svg.addEventListener(t,()=>this.drop());
      this.svg.addEventListener("keydown",e=>this.key(e));
      addEventListener("resize",()=>this.active && this.look(this.camera(this.pose,this.pose[0]>this.game.last)));
    },
    fill() {
      const {card}=this, {rods}=card, piece=(i,shapes,hit)=>{
        const g=el("g",{class:"piece",tabindex:0,role:"slider","data-i":i,"aria-label":i?capital(this.game.names[i]):"Fish",
          "aria-orientation":i?"vertical":"horizontal"},A.svg(shapes)+hit);
        return g;
      };
      const layer=(...shapes)=>el("g",{"aria-hidden":"true"},A.svg(shapes.flat(Infinity)));
      this.pieces=[piece(0,A.fish(card),'<path class="grip" d="'+A.body+'"/>'),
        ...rods.map((r,k)=>{ const [x,y]=A.spot(r*P,0,A.centre); return piece(k+1,A.float(k+1,r*P,0),'<circle class="grip" cx="'+x+'" cy="'+y+'" r="9.4"/>'); })];
      this.ghost=el("g",{class:"ghost"}); this.lit=el("g",{class:"lit"}); this.litLeg=el("g",{class:"lit"});
      this.svg.replaceChildren(layer(A.water(rods)),this.pieces[0],layer(A.shore(rods,1),A.shore(rods,-1),A.latch(1),A.latch(-1)),this.lit,
        layer(rods.map(r=>[A.post(r*P,1),A.bar(r*P)])),this.ghost,...this.pieces.slice(1),layer(rods.map(r=>A.post(r*P,-1))),this.litLeg);
    },
    // The window in mm: the whole frame always, and as much of the fish as fits. After a win, all of the fish.
    camera(pose,won) {
      const s=this.svg.getBoundingClientRect(), shape=(s.width||4)/(s.height||3);
      const left=A.back-4, right=won?A.along(pose[0])+LoomFish.nose+5:0, w=won?right-left:Math.max(133,Math.min(178,92*shape));
      const t=Math.max(0,Math.min(1,(pose[0]-5)/8)), x=won?left:-71+(71+left)*t;
      return [x,-5-w/shape/2,w,w/shape];
    },
    look(c) { this.window=c; this.svg.setAttribute("viewBox",c.map(v=>v.toFixed(2)).join(" ")); },
    draw(pose) {
      this.pose=pose;
      this.pieces[0].setAttribute("transform","translate("+A.along(pose[0]).toFixed(2)+" 0)");
      pose.slice(1).forEach((r,k)=>this.pieces[k+1].setAttribute("transform","translate(0 "+(-A.Y(r)).toFixed(2)+")"));
    },
    place(pose,won=false) { this.draw(pose); this.look(this.camera(pose,won)); this.values(); },
    values() {
      const at=this.game.at;
      this.pieces.forEach((g,i)=>{
        g.setAttribute("aria-valuemin",i?1:0); g.setAttribute("aria-valuemax",i?LoomFish.rows:this.game.last); g.setAttribute("aria-valuenow",at[i]+(i?1:0));
        g.setAttribute("aria-valuetext",i?"lane "+(at[i]+1)+" of "+LoomFish.rows:at[0]===this.game.last?"free":at[0]-this.card.lock+" steps out of "+(this.game.last-this.card.lock));
      });
    },
    rest() { const at=this.game.at.slice(); if (this.game.won) at[0]+=away; return at; },
    stop() { cancelAnimationFrame(this.frame); this.frame=0; },
    glide(to,won=false,ms=150) {
      this.stop(); this.values();
      const from=this.pose.slice(), cam=this.window, end=this.camera(to,won), t0=performance.now();
      if (still()) { this.draw(to); this.look(end); return; }
      const tick=now=>{
        const t=Math.max(0,Math.min(1,(now-t0)/ms)), e=t*(2-t), mix=(a,b)=>a.map((v,i)=>t===1?b[i]:v+(b[i]-v)*e);
        this.draw(mix(from,to)); this.look(mix(cam,end));
        if (t<1) this.frame=requestAnimationFrame(tick);
      };
      this.frame=requestAnimationFrame(tick);
    },
    // ---- What touches
    light(hit,slack=0) {
      if (!hit) { this.lit.innerHTML=this.litLeg.innerHTML=""; this.last=null; return; }
      const k=hit.float; this.last=hit;
      this.lit.innerHTML=A.svg(A.wall(hit,A.along(this.pose[0])));
      this.litLeg.innerHTML=k?A.svg(A.leg(this.card.rods[k-1]*P,A.Y(this.pose[k]))):"";
      $("instruction").textContent=hit.latch?"The latches are in the way.":
        hit.slider?"A wall of the fish stops the "+this.game.names[k]+".":"The leg of the "+this.game.names[k]+" stops the fish.";
    },
    release() {
      clearTimeout(this.fade); this.held=null;
      if (this.svg) { this.light(null); this.ghost.innerHTML=""; this.svg.classList.remove("holding"); for (const g of this.pieces) g.classList.remove("held","suggested"); }
    },
    // ---- Hands
    point(e) { const m=this.svg.getScreenCTM().inverse(); return [e.clientX*m.a+m.e,e.clientY*m.d+m.f]; },
    grab(e) {
      const g=e.target.closest?.(".piece");
      if (!g || this.name!=="start" || this.game.won || this.held || e.button>0) return;
      e.preventDefault(); this.stop(); this.release(); this.draw(this.rest());
      const i=+g.dataset.i, [x,y]=this.point(e);
      g.focus({preventScroll:true}); g.classList.add("held"); this.svg.classList.add("holding");
      this.svg.setPointerCapture(e.pointerId);
      this.held={i,id:e.pointerId,from:i?-y:x,start:this.game.at[i]};
    },
    move(e) {
      const h=this.held;
      if (!h || e.pointerId!==h.id) return;
      const [x,y]=this.point(e); this.pull(h.start+((h.i?-y:x)-h.from)/P);
    },
    /** Hold the part at a wanted stop. */
    pull(want) {
      const h=this.held, {i}=h, d=this.game.drag(i,want,A.slack/P), pose=this.rest();
      // Beside the fish a float touches nothing. It gives a little and comes back.
      pose[i]=d.beside?Math.max(0,Math.min(LoomFish.rows-1,d.to+Math.max(-.5,Math.min(.5,want-d.to)))):d.to;
      this.draw(pose); h.land=d.land;
      if (this.last?.float!==d.hit?.float || !this.last!==!d.hit || d.hit) this.light(d.hit);
      if (h.shown!==d.land) {
        h.shown=d.land;
        this.ghost.innerHTML=d.land===h.start?"":A.svg(i?A.ghostFloat(this.card.rods[i-1]*P,A.Y(d.land)):
          A.ghostFish().map(s=>({...s,move:[A.along(d.land),0]})));
      }
      if (d.beside && Math.abs(want-d.to)>.3) $("instruction").textContent="The "+this.game.names[i]+" is clear of the fish.";
      else if (!d.hit) $("instruction").textContent="";
    },
    drop() {
      const h=this.held;
      if (!h) return;
      const hit=this.last;
      this.held=null; this.svg.classList.remove("holding"); this.pieces[h.i].classList.remove("held"); this.ghost.innerHTML="";
      this.finish(h.i,h.land??h.start,hit);
    },
    finish(i,to,hit) {
      this.game.settle(i,to);
      const won=this.game.won;
      if (!hit) this.light(null);
      else this.fade=setTimeout(()=>{ if (!this.held) { this.light(null); this.status(); } },1100);
      const words=$("instruction").textContent;
      this.glide(this.rest(),won,won?900:150); this.status(hit?words:undefined);
      if (won) this.next.focus({preventScroll:true});
    },
    key(e) {
      const g=e.target.closest?.(".piece");
      if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase()==="z") { e.preventDefault(); this.undo(); return; }
      if (!g || this.name!=="start" || this.game.won || this.held) return;
      const i=+g.dataset.i, step={ArrowRight:1,ArrowUp:1,ArrowLeft:-1,ArrowDown:-1}[e.key];
      if (!step) return;
      e.preventDefault(); this.stop(); this.release();
      const from=this.game.at[i], d=this.game.drag(i,from+step,A.slack/P), pose=this.rest();
      if (d.hit) { pose[i]=d.to; this.draw(pose); this.light(d.hit); }
      if (d.beside) $("instruction").textContent="The "+this.game.names[i]+" is clear of the fish.";
      else this.finish(i,d.land,d.hit);
    },
    // ---- Buttons
    status(words) {
      const n=this.game.list.length, won=this.game.won, best=this.result.path.length;
      $("turnCount").textContent=n+(n===1?" push":" pushes");
      $("turnUndo").disabled=!n; $("turnHint").disabled=won; this.next.classList.toggle("won",won);
      this.svg.classList.toggle("free",won);
      $("instruction").textContent=words??(won?"The fish is free! "+n+" pushes."+(n>best?" It can be done in "+best+".":" Nobody can do it in fewer."):n?"":"Get the fish out.");
    },
    undo() { if (this.name!=="start") return; this.release(); this.game.undo(); this.glide(this.rest()); this.status(); },
    restart() { this.release(); this.game.reset(); this.glide(this.rest(),false,350); this.status(); },
    hint() {
      const h=this.game.hint(); this.release();
      if (h) { this.status(say(this.game,h)); this.pieces[h[0]].classList.add("suggested"); }
    },
    nextFish() {
      const {seed,level}=after(this.result.layout), button=$("level").querySelector('[data-val="'+level+'"]');
      $("seed").value=seed;
      if (level!==this.result.recipe.level && button) button.click(); else $("seed").oninput?.();
    },
    // ---- The solution, driven by the buttons of the page
    follow(player) {
      const i=Math.ceil(player.cursor), t=player.cursor-i+1, steps=player.steps, last=player.last, list=steps.map(s=>s.at);
      const at=k=>k===last?list[k].map((v,j)=>j?v:v+away):list[k], a=at(Math.max(0,i-1)), b=at(i), e=t*t*(3-2*t);
      this.draw(a.map((v,k)=>v+(b[k]-v)*e));
      const ca=this.camera(a,false), cb=this.camera(b,i===last);
      this.look(ca.map((v,k)=>v+(cb[k]-v)*e));
      $("progress").textContent=i?"Step "+i+" / "+last:"Start · "+last+" steps";
      $("instruction").textContent=steps[i].caption; $("timeline").value=i; $("previous").disabled=!player.cursor;
      $("next").classList.toggle("restart",player.cursor===last); $("next").textContent=player.cursor===last?"Restart":"Next";
    }
  };
  // The fish on screen stays in the address, in the form that Copy link uses.
  function address({version,family,level,size,seed,params,mark,form}) {
    try { history.replaceState(null,"","#"+encodeURIComponent(JSON.stringify({version,family,level,size,seed,params,mark,form}))); } catch {}
  }

  // ---- Pictures for How to play ------------------------------------------------------
  /** What each step shows: shapes on the fish of this page, drawn from real positions and no step of the solution named. */
  function lessons(result) {
    const {card}=result, game=new Game(card), all=(at,extra=[],o)=>[...A.picture(card,at,o),...extra], start=game.at.slice();
    const first=game.drag(0,99,A.slack/P), hit=game.stop(0,game.reach(0).high,1), stuck=[...start]; stuck[0]=first.to;
    const touch=h=>h.latch?A.wall(h,0):[...A.wall(h,A.along(first.to)),...A.leg(card.rods[h.float-1]*P,A.Y(start[h.float]))];
    // A float that can move here or a little further out, with the outline of where it lands.
    const from=start.slice(); let slide=from;
    for (let c=from[0];c<=game.reach(0).high && slide===from;c++) {
      game.at=[c,...start.slice(1)];
      for (let i=1;i<start.length && slide===from;i++) {
        if (game.beside(i)) continue;
        const r=game.reach(i), to=r.high>game.at[i]?game.at[i]+1:r.low<game.at[i]?game.at[i]-1:null;
        if (to!==null) { from[0]=c; slide=[...from]; slide[i]=to; }
      }
    }
    const won=result.walkthrough.at(-1).at.slice(); won[0]+=away;
    return [all(stuck,touch(hit)),all(from,[],{ghost:slide}),all(start,A.wall({latch:true},0)),all(won)].map((shapes,i)=>({shapes,box:A.box(card,i===3?won[0]:start[0])}));
  }
  function guide(result,container) {
    const {card}=result, won=result.walkthrough.at(-1).at.slice(); won[0]+=away;
    const canvas=(w,h,cls,label,shapes,box)=>{
      const c=document.createElement("canvas"); c.width=w; c.height=h; c.className=cls;
      c.setAttribute("role","img"); c.setAttribute("aria-label",label); A.paint(c,shapes,box); return c;
    };
    container.replaceChildren(...[["Start","Every float stands in the middle lane. The latches are behind the fish.",result.walkthrough[0].at],["Win","The whole fish is out.",won]].map(([name,words,at])=>{
      const f=document.createElement("figure"), c=document.createElement("figcaption"); c.textContent=name+" · "+words;
      f.append(canvas(960,720,"playPicture",name+": "+words,A.picture(card,at),A.box(card,at[0])),c); return f;
    }));
    const items=[...$("rules").children], pictures=lessons(result);
    items.forEach((li,i)=>pictures[i] && li.append(canvas(480,300,"loomStep","",pictures[i].shapes,pictures[i].box)));
  }

  // ---- Hooks --------------------------------------------------------------------------
  const wrap=(object,name,make)=>{ object[name]=make(object[name]); };
  wrap(RigPlay.prototype,"render",render=>function(r,name) {
    const was=render.call(this,r,name);
    document.body.classList.toggle("loomDraft",Boolean(mine(r) && r.draft));
    if (!mine(r) || !["start","win","solve"].includes(name)) { view.close(); return was; }
    view.open(r,name,this.player); return true;
  });
  wrap(SolutionPlayer.prototype,"measure",measure=>function(r) { return mine(r)?null:measure.call(this,r); });
  wrap(SolutionPlayer.prototype,"draw",draw=>function() { return mine(this.result) && view.active?view.follow(this):draw.call(this); });
  wrap(globalThis,"PuzzleDiagrams",draw=>(r,container)=>mine(r)?guide(r,container):draw(r,container));
  globalThis.LoomPlay={view,lessons};
})();
