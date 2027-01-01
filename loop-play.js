// Practice on the actual 3D model. The printed setup and solution stay put.
(() => {
  "use strict";
  const $=id=>document.getElementById(id), engine=PuzzleLab.engines.loop;
  const still=matchMedia("(prefers-reduced-motion: reduce)");
  class LoopPlay {
    constructor(player,viewer) {
      this.player=player;
      this.viewer=viewer;
      $("loopUndo").onclick=()=>this.turn(this.history.at(-1),true);
      $("loopHint").onclick=()=>this.hint();
      $("loopRestart").onclick=()=>this.reset();
    }
    render(r,view) {
      const loop=r.recipe.family==="loop", active=loop && view==="try";
      $("loopPanel").hidden=$("loopTargets").hidden=!active;
      this.viewer.onProject=null;
      if (!loop) {this.game=null;return false;}
      if (!this.game || JSON.stringify(this.game.layout)!==JSON.stringify(r.layout)) {
        this.history=[];
        this.state=r.layout.start;
      }
      this.game=r;
      if (!active) return false;
      this.cells=PuzzleGeometry.range(12).filter(i=>r.layout.active&(1<<i));
      this.buttons=this.cells.map(i=>{
        const b=document.createElement("button");
        b.setAttribute("aria-label","Turn knob. "+engine.cellName(i)+
          ((r.layout.start^r.layout.goal)&(1<<i)?". Flag.":"."));
        b.onclick=()=>this.turn(i);
        return b;
      });
      $("loopTargets").replaceChildren(...this.buttons);
      this.viewer.onProject=(project,scale,tilt)=>{
        const box=$("loopTargets"), canvas=this.viewer.canvas;
        box.hidden=tilt<.35;
        if (box.hidden) return;
        Object.assign(box.style,{left:canvas.offsetLeft+"px",top:canvas.offsetTop+"px",
          width:canvas.clientWidth+"px",height:canvas.clientHeight+"px"});
        const width=r.recipe.params.pitch*scale*.9;
        this.buttons.forEach((button,j)=>{
          const [x,y]=project(r.parts[j+1].center);
          Object.assign(button.style,{left:x+"px",top:y+"px",width:width+"px",height:width+"px"});
        });
      };
      this.show([this.draw()]);
      return true;
    }
    reset() {
      this.history=[];
      this.state=this.game.layout.start;
      this.show([this.draw()]);
    }
    draw() {
      const r=this.game, n=this.history.length, win=this.state===r.layout.goal;
      const flags=this.cells.filter(i=>((r.layout.start^r.layout.goal)&(1<<i)) &&
        !((this.state^r.layout.goal)&(1<<i))).length;
      $("loopCount").textContent=n+(n===1?" turn":" turns")+" · "+flags+"/2 flags";
      $("loopHint").disabled=win;
      $("loopUndo").disabled=!n;
      this.buttons.forEach(b=>{
        b.classList.remove("suggested");
        b.disabled=win;
      });
      const message=win?"One loop, two flags and four dots. You win!":
        flags===2?"Both flags lined up. Bring the other handles back to their dots.":
        "Tap a handle. Keep one loop and aim for both flags. A split loop turns back.";
      return engine.frame(r.parts,r.layout,this.state,message);
    }
    show(steps) {
      this.player.start({recipe:this.game.recipe,walkthrough:steps});
      if (steps.length===1) return;
      if (still.matches) this.player.seek(steps.length-1);
      else this.player.run(steps.length-1,false);
    }
    turn(i,undo=false) {
      if ($("walk").hidden || (!undo && this.state===this.game.layout.goal)) return;
      const {layout,parts}=this.game, next=this.state^(1<<i);
      const before=this.draw();
      if (!engine.legal(layout,next)) {
        const why="That made two loops. The knob turns back. Try a different handle.";
        const split=engine.frame(parts,layout,next,why);
        this.show([before,{...split,duration:360},{...before,caption:why,duration:430}]);
        return;
      }
      this.state=next;
      if (undo) this.history.pop();
      else this.history.push(i);
      this.show([before,this.draw()]);
    }
    hint() {
      this.player.seek(this.player.last);
      const [i]=engine.solve(this.game.layout,this.state).path;
      this.buttons[this.cells.indexOf(i)].classList.add("suggested");
      $("instruction").textContent=engine.cellName(i)+". Try the highlighted handle.";
    }
  }
  globalThis.LoopPlay=LoopPlay;
})();
