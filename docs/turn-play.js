// Tap a knob or tile on the real 3D preview. The recipe, challenge
// pictures and solution remain independent of practice moves.
(() => {
  "use strict";
  const $=id=>document.getElementById(id), {loop,toggles}=PuzzleLab.engines;
  const still=matchMedia("(prefers-reduced-motion: reduce)");
  const games={
    loop:{
      action:"Turn a knob",
      cells:r=>PuzzleGeometry.range(12).filter(i=>r.layout.active&(1<<i)),
      name:(r,i)=>loop.cellName(i)+((r.layout.start^r.layout.goal)&(1<<i)?". Flag.":"."),
      frame:(r,state,caption)=>loop.frame(r.parts,r.layout,state,caption),
      reject:(r,next)=>loop.legal(r.layout,next)?"":"That made two loops. The knob turns back. Try a different handle.",
      hint:(r,state)=>loop.solve(r.layout,state).path[0],
      status({game:r,state,cells,history}) {
        const {start,goal}=r.layout, n=history.length;
        const flags=cells.filter(i=>((start^goal)&(1<<i)) && !((state^goal)&(1<<i))).length;
        $("turnCount").textContent=n+(n===1?" turn":" turns")+" · "+flags+"/2 flags";
        return state===goal?"One loop, two flags and four dots. You win!":
          flags===2?"Both flags lined up. Bring the other handles back to their dots.":
          "Tap a handle. Keep one loop and aim for both flags. A split loop turns back.";
      }
    },
    toggles:{
      action:"Turn a tile",
      cells:()=>PuzzleGeometry.range(6),
      name:(r,i)=>(i<3?"Far":"Near")+" row, column "+(i%3+1)+".",
      frame(r,state,caption) {
        const flipped=state^r.layout.start;
        const parts=r.parts.slice(0,7).map((p,j)=>j && flipped&(1<<(j-1))?{...p,rotate:Math.PI}:p);
        return {parts,state,caption,duration:570};
      },
      reject(r,next) {
        if (toggles.legal(next,r.recipe.params.rule)) return "";
        if (!next) return "That leaves the middle empty. Keep at least one peg facing in.";
        if (r.recipe.params.rule==="Shell") return "All six would face in. Leave at least one peg facing out.";
        return "Too many pegs face in. When both rows face in, each gets just one.";
      },
      hint:(r,state)=>toggles.solve(r.recipe.params.rule,r.recipe.seed,state).path[0],
      status({game:r,state,history}) {
        const count=bits=>(bits&1)+(bits>>1&1)+(bits>>2&1);
        $("turnCount").textContent=history.length+"/6 away · Inward "+count(state)+" far, "+count(state>>3)+" near";
        if (state===r.layout.goal) return "All six pegs point away in six turns. You win!";
        const rule=r.recipe.params.rule;
        return "Tap each tile once. "+(rule==="Shell"?"Keep at least one peg facing in and one facing out.":
          "Keep at least one peg facing in."+(rule==="Restricted"?" If both rows face in, each gets just one.":""));
      }
    }
  };
  class TurnPlay {
    constructor(player,viewer) {
      this.player=player;
      this.viewer=viewer;
      $("turnUndo").onclick=()=>this.turn(this.history.at(-1),true);
      $("turnHint").onclick=()=>this.hint();
      $("turnRestart").onclick=()=>this.reset();
    }
    render(r,view) {
      const family=r.recipe.family, game=games[family], active=game && view==="try";
      $("turnPanel").hidden=$("turnTargets").hidden=!active;
      this.viewer.onProject=null;
      if (!game) {this.game=null;return false;}
      if (!this.game || this.controls!==game || this.game.recipe.params.rule!==r.recipe.params.rule ||
          JSON.stringify(this.game.layout)!==JSON.stringify(r.layout)) {
        this.history=[];
        this.state=r.layout.start;
      }
      this.game=r;
      this.controls=game;
      if (!active) return false;
      this.cells=game.cells(r);
      this.buttons=this.cells.map(i=>{
        const b=document.createElement("button");
        b.setAttribute("aria-label",game.action+". "+game.name(r,i));
        b.onclick=()=>this.turn(i);
        return b;
      });
      const box=$("turnTargets"), canvas=this.viewer.canvas;
      box.setAttribute("aria-label",game.action);
      box.replaceChildren(...this.buttons);
      this.viewer.onProject=(project,scale,tilt)=>{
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
      const win=this.state===this.game.layout.goal;
      $("turnHint").disabled=win;
      $("turnUndo").disabled=!this.history.length;
      this.buttons.forEach((b,i)=>{
        b.classList.remove("suggested");
        b.disabled=win;
        if (this.controls===games.toggles)
          b.setAttribute("aria-pressed",!!((this.state^this.game.layout.start)&(1<<i)));
      });
      return this.controls.frame(this.game,this.state,this.controls.status(this));
    }
    show(steps) {
      this.player.start({recipe:this.game.recipe,walkthrough:steps});
      if (steps.length===1) return;
      if (still.matches) this.player.seek(steps.length-1);
      else this.player.run(steps.length-1,false);
    }
    turn(i,undo=false) {
      if ($("walk").hidden || (!undo && this.state===this.game.layout.goal)) return;
      const next=this.state^(1<<i), before=this.draw();
      if (!undo && this.controls===games.toggles && this.history.includes(i)) {
        this.show([{...before,caption:"That peg already points away. Pick another tile or use Undo."}]);
        return;
      }
      const why=this.controls.reject(this.game,next);
      if (why) {
        const invalid=this.controls.frame(this.game,next,why);
        this.show([before,{...invalid,duration:360},{...before,caption:why,duration:430}]);
        return;
      }
      this.state=next;
      if (undo) this.history.pop();
      else this.history.push(i);
      this.show([before,this.draw()]);
    }
    hint() {
      this.player.seek(this.player.last);
      const i=this.controls.hint(this.game,this.state);
      this.buttons[this.cells.indexOf(i)].classList.add("suggested");
      $("instruction").textContent=this.controls.name(this.game,i)+" Try the highlighted "+(this.controls===games.loop?"handle.":"tile.");
    }
  }
  globalThis.TurnPlay=TurnPlay;
})();
