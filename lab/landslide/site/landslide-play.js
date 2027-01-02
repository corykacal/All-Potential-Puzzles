// Tip the Landslide tray by dragging it, with the arrow keys, with four buttons or by tilting a phone.
(() => {
  "use strict";
  const P=LandslidePage, G=PuzzleGeometry, $=id=>document.getElementById(id);
  const {down,LEAN,GO,THUD}=P, still=()=>matchMedia("(prefers-reduced-motion: reduce)").matches;
  const KEYS={ArrowLeft:0,ArrowRight:1,ArrowUp:2,ArrowDown:3}, REACH=90;   // Pixels of drag for a full lean.
  const link=({version,family,level,size,seed,params,mark,form})=>"#"+encodeURIComponent(JSON.stringify({version,family,level,size,seed,params,mark,form}));
  const tips=n=>n+(n===1?" tip":" tips");

  class LandslidePlay {
    constructor(player,viewer) {
      Object.assign(this,{player,viewer,game:null,state:null,count:0,active:false,lean:[0,0],aim:[0,0],want:null,next:null,run:null,held:null,script:null,ghosts:null,frame:0});
      const canvas=viewer.canvas, stage=canvas.parentElement;
      this.canvas=canvas; this.chip=stage.querySelector(".hint");
      this.words={chip:this.chip?.textContent,label:canvas.getAttribute("aria-label")};
      // Caught before the viewer sees it. With Shift, or a second finger, the drag turns the view as elsewhere.
      stage.addEventListener("pointerdown",e=>{
        if (!this.active || e.target!==canvas || e.button!==0 || e.shiftKey) return;
        e.stopPropagation();
        if (this.held) return;
        this.skip(); this.held={id:e.pointerId,x:e.clientX,y:e.clientY,done:null};
        canvas.setPointerCapture(e.pointerId);
      },true);
      stage.addEventListener("pointermove",e=>{
        const h=this.held;
        if (!h || e.pointerId!==h.id) return;
        e.stopPropagation();
        const x=(e.clientX-h.x)/REACH*LEAN, y=(e.clientY-h.y)/REACH*LEAN, c=Math.cos(viewer.yaw), s=Math.sin(viewer.yaw);
        this.hold(x*c+y*s,x*s-y*c);
      },true);
      for (const name of ["pointerup","pointercancel","lostpointercapture"]) stage.addEventListener(name,e=>{
        if (!this.held || e.pointerId!==this.held.id) return;
        this.held=null; this.level();
      },true);
      canvas.addEventListener("keydown",e=>this.key(e));
      const pad=$("landslidePad");
      pad.addEventListener("keydown",e=>this.key(e));
      this.pads=[...pad.querySelectorAll("[data-side]")];
      for (const b of this.pads) {
        const side="LRBF".indexOf(b.dataset.side);
        b.onclick=()=>this.tip(side);
        b.onpointerenter=b.onfocus=()=>{ if (this.free()) { this.ghosts=this.landing(side); this.draw(); } };
        b.onpointerleave=b.onblur=()=>{ if (this.ghosts && this.active) { this.ghosts=null; this.draw(); } };
      }
      $("landslideHint").onclick=()=>this.hint();
      $("landslideReset").onclick=()=>this.putBack();
      $("landslideNext").onclick=()=>this.nextBoard();
      $("landslidePhone").onclick=()=>this.phone();
      $("landslidePhone").hidden=!(globalThis.DeviceOrientationEvent && matchMedia("(pointer: coarse)").matches);
    }

    // ---- called by the Workshop on every change ----
    render(r,view) {
      const mine=r.recipe.family==="landslide", was=this.active, tab=$("views").querySelector('[data-val="start"]');
      this.active=mine && view==="start";
      $("landslidePanel").hidden=!this.active;
      if (mine) $("views").querySelector('[data-val="try"]').hidden=true;
      tab.textContent=mine?"Play":"Start state";
      if (this.chip) this.chip.textContent=this.active?"Drag to tip · Arrow keys":this.words.chip;
      this.canvas.setAttribute("aria-label",this.active?"A tray with bars and a coin. Drag it or use the arrow keys to tip it.":this.words.label);
      if (!this.active) { this.stop(); if (!mine) { this.game=null; this.sensor(false); } return false; }
      this.viewer.keys=false;
      const plain=location.hash==="#landslide", {recipe}=r;
      // The family's bare address opens on the first board.
      if (plain && (recipe.level || recipe.seed!==1)) { this.go(r,0,1); return true; }
      if (location.hash!==link(recipe)) history.replaceState(null,"",link(recipe));
      const fresh=!this.game || this.game.layout.rows.join()!==r.layout.rows.join();
      this.game=r; this.board=P.plan(r);
      if (fresh) { this.stop(); this.state=this.board.start; this.count=0; this.lean=[0,0]; }
      this.say(P.out(this.board,this.state)?this.won():r.startText); this.draw();
      if (!was && !this.greeted && !still()) { this.greeted=true; this.script={greet:true,t:0}; this.wake(); }
      return true;
    }
    go(r,level,seed) {
      const {tilts,...print}=r.recipe.params;
      location.hash=link({...r.recipe,level,seed,params:{...PuzzleLab.engines.landslide.defaults(level,1),...print}});
    }
    nextBoard() {
      const {level,seed}=this.game.recipe, n=P.LEVELS[level].length, at=(seed-1+n)%n;
      if (at<n-1) this.go(this.game,level,at+2); else this.go(this.game,(level+1)%4,1);
    }

    // ---- input ----
    free() { return this.active && !this.run && !this.script && !this.held; }
    key(e) {
      if (!this.active || !(e.key in KEYS) || e.altKey || e.ctrlKey || e.metaKey || e.shiftKey) return;
      e.preventDefault();
      if (!e.repeat) this.tip(KEYS[e.key]);
    }
    /** Any touch during a replay ends it at its last position. */
    skip() {
      const s=this.script;
      this.script=null; this.ghosts=null;
      if (s?.list) { this.run=null; this.state=this.board.start; this.count=0; this.lean=[0,0]; this.aim=[0,0]; this.say(this.game.startText); this.draw(); }
    }
    tip(side) {
      if (!this.active) return;
      this.skip();
      if (still()) { const s=P.slide(this.game,this.state,this.after(side),side); this.land(s); this.draw(); return; }
      if (this.run) { this.next=side; return; }
      this.want=side; this.aim=down[side].map(x=>x*LEAN); this.wake();
    }
    /** A lean asked for by a finger or a phone. The larger direction leads. */
    hold(u,v) {
      const flat=Math.abs(u)>=Math.abs(v), big=Math.max(-LEAN,Math.min(LEAN,flat?u:v)), small=Math.max(-.08,Math.min(.08,(flat?v:u)*.25));
      this.aim=flat?[big,small]:[small,big];
      const side=flat?(u<0?0:1):(v>0?2:3), a=Math.abs(big), h=this.held||this.tilted;
      if (a<GO*.6 || h.done!==side) h.done=null;
      this.want=a>=GO && h.done===null?side:null;
      this.ghosts=this.want===null && h.done===null && a>GO*.2 && !this.run?this.landing(side):null;
      this.wake();
    }
    level() { this.aim=[0,0]; this.want=null; this.ghosts=null; this.wake(); }
    after(side) { return P.out(this.board,this.state)?this.state:P.tip(this.board,this.state,side); }
    /** Outlines where the pieces will stop. */
    landing(side) {
      const s=P.slide(this.game,this.state,this.after(side),side);
      return Object.keys(s.far).filter(n=>s.far[n]>0).map(n=>[n,s.to[n]]);
    }
    phone() {
      if (this.tilted) { this.sensor(false); return; }
      const ask=DeviceOrientationEvent.requestPermission;
      (ask?ask.call(DeviceOrientationEvent):Promise.resolve("granted")).then(yes=>{
        if (yes==="granted") this.sensor(true); else this.say("The phone did not allow tilting. Drag the tray.");
      },()=>this.say("The phone did not allow tilting. Drag the tray."));
    }
    sensor(on) {
      if (!on && !this.tilted) return;
      if (this.listener) removeEventListener("deviceorientation",this.listener);
      this.listener=null; this.tilted=on?{done:null,zero:null}:null;
      $("landslidePhone").setAttribute("aria-pressed",String(on));
      if (!on) { this.level(); return; }
      // The way the phone is held at the first reading counts as level.
      this.listener=e=>{
        if (!this.active || this.held || this.script || e.beta===null) return;
        const turn=(screen.orientation?.angle||0)*Math.PI/180, c=Math.cos(turn), s=Math.sin(turn), rad=Math.PI/180;
        const x=(e.gamma*c+e.beta*s)*rad, y=(e.beta*c-e.gamma*s)*rad;
        if (!this.tilted.zero || this.tilted.turn!==turn) { this.tilted.zero=[x,y]; this.tilted.turn=turn; }
        this.hold((x-this.tilted.zero[0])*1.3,(this.tilted.zero[1]-y)*1.3);
      };
      addEventListener("deviceorientation",this.listener);
      this.say("Tilt the phone to tip the tray.");
    }
    hint() {
      this.skip();
      const way=P.route(this.game,this.state);
      if (way) { const side="LRBF".indexOf(way[0]); this.pads.forEach(b=>b.classList.toggle("suggested",b.dataset.side===way[0])); this.say("Tip the "+P.named[side]+" side down."); }
    }
    /** After a win: the coin into the hand, eight tips, the coin into the slot, a few more. Before it: simply start over. */
    putBack() {
      const won=P.out(this.board,this.state), busy=this.script?.list;
      this.skip();
      if (busy) return;
      this.next=this.want=this.run=null;
      if (!won || still()) { this.state=this.board.start; this.count=0; this.lean=[0,0]; this.aim=[0,0]; this.say(this.game.startText); this.draw(); return; }
      this.script={list:P.wayBack(this.game,this.state),i:-1,t:0,lift:0};
      this.say("Coin in your hand. Tip left, back, right, front, twice around.");
      this.wake();
    }

    // ---- time ----
    wake() { if (!this.frame && this.active) { this.last=performance.now(); this.frame=requestAnimationFrame(t=>this.tick(t)); } }
    stop() {
      cancelAnimationFrame(this.frame); this.frame=0;
      if (this.script?.list) { this.state=this.board.start; this.count=0; }
      else if (this.run) this.state=this.run.slide.goal;
      this.run=this.script=this.want=this.next=this.held=this.ghosts=null; this.lean=[0,0]; this.aim=[0,0];
    }
    tick(now) {
      this.frame=0;
      if (!this.active) return;
      const dt=Math.min(40,Math.max(0,now-this.last)); this.last=now;
      if (this.script) this.play(dt);
      const k=1-Math.exp(-dt/(this.script?.list?45:70));
      this.lean=this.lean.map((x,i)=>Math.abs(this.aim[i]-x)<.002?this.aim[i]:x+(this.aim[i]-x)*k);
      if (this.want!==null && !this.run && down[this.want][0]*this.lean[0]+down[this.want][1]*this.lean[1]>=GO) {
        const side=this.want, goal=this.after(side), slide=P.slide(this.game,this.state,goal,side);
        slide.goal=goal; this.want=null; this.ghosts=null; this.run={slide,t:0};
        const h=this.held||this.tilted; if (h) h.done=side;
      }
      if (this.run) {
        this.run.t+=dt*(this.script?1.7:1);
        if (this.run.t>=(this.run.slide.most?this.run.slide.ms+THUD:THUD)) {
          const {slide}=this.run; this.run=null;
          if (!this.script) {
            this.land(slide);
            if (this.next!==null && !P.out(this.board,this.state)) { const side=this.next; this.next=null; this.want=side; this.aim=down[side].map(x=>x*LEAN); }
            else { this.next=null; if (!this.held && !this.tilted) this.aim=[0,0]; }
          } else this.state=slide.goal;
        }
      }
      this.draw();
      const calm=!this.run && !this.script && this.want===null && this.lean.every((x,i)=>x===this.aim[i]);
      if (!calm) this.frame=requestAnimationFrame(t=>this.tick(t));
    }
    /** One step of the invitation or of the way back. */
    play(dt) {
      const s=this.script; s.t+=dt;
      if (s.greet) {
        const a=s.t<700?Math.sin(s.t/700*2*Math.PI)*.09:0; this.aim=[a,0];
        if (s.t>=900) { this.script=null; this.aim=[0,0]; }
        return;
      }
      if (s.i<0) { s.lift=Math.min(1,s.t/350); if (s.t<450) return; s.i=0; s.stage="ready"; }
      if (this.run) return;
      if (s.stage==="sent") { s.i++; s.stage="ready"; s.t=0; }
      const step=s.list[s.i];
      if (!step) {
        this.script=null; this.aim=[0,0]; this.state=this.board.start; this.count=0;
        this.say("Back at the start. "+this.game.startText); return;
      }
      if (step.coin==="slot" && s.lift>0) {
        this.aim=[0,0]; s.lift=Math.max(0,s.lift-dt/300);
        this.say("Coin in the slot. Tip "+P.ending(this.game)+"."); return;
      }
      if (s.stage==="ready") { this.state=step.from; this.want=null; this.aim=down[step.side].map(x=>x*LEAN); s.stage="lean"; }
      if (s.stage==="lean" && down[step.side][0]*this.lean[0]+down[step.side][1]*this.lean[1]>=GO) {
        const slide=P.slide(this.game,step.from,step.to,step.side); slide.goal=step.to;
        this.run={slide,t:0}; s.stage="sent";
      }
    }
    land(slide) {
      const goal=slide.goal||this.after(slide.side), moved=!P.same(goal,this.state);
      if (moved) this.count++;
      this.state=goal; this.pads.forEach(b=>b.classList.remove("suggested"));
      this.say(P.out(this.board,goal)?this.won():"");
    }
    won() { const best=this.game.metric[0]; return "Out! "+tips(this.count)+"."+(this.count>best?" Shortest "+best+".":""); }

    // ---- picture and words ----
    draw() {
      const {game,run,script}=this;
      const {at,knock}=run?P.during(run.slide,run.t):{at:game.rig.pose(this.state),knock:[0,0]};
      let hand=null;
      if (script?.list && script.lift>0) {
        const cup=game.rig.pose([this.board.N,...this.state.slice(1)]).Coin, t=script.lift*script.lift*(3-2*script.lift);
        hand={dx:cup.dx+18*t,dy:cup.dy,dz:42*t};
      }
      this.viewer.set(P.scene(game,{at,lean:this.lean,knock,hand,ghosts:this.ghosts}).map(p=>G.assemble(p)),game.frame);
    }
    say(text) {
      const won=P.out(this.board,this.state) && !this.script;
      $("instruction").textContent=text;
      $("landslideCount").textContent=tips(this.count);
      $("landslideHint").disabled=won || !!this.script?.list;
      $("landslideReset").textContent=won || this.script?.list?"Put it back":"Start over";
      $("landslideNext").classList.toggle("suggested",won);
    }
  }
  globalThis.LandslidePlay=LandslidePlay;
})();
