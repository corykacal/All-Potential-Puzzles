// Try sweeps without changing the printable target or solution.
(() => {
  "use strict";
  const $=id=>document.getElementById(id), engine=PuzzleLab.engines.quilt;
  const still=matchMedia("(prefers-reduced-motion: reduce)");
  class QuiltPlay {
    constructor(player) {
      this.player=player;
      $("quiltUndo").onclick=()=>this.sweep(this.history.at(-1),true);
      $("quiltHint").onclick=()=>this.hint();
      $("quiltRestart").onclick=()=>{
        this.history=[];
        this.state=0;
        this.draw();
      };
    }
    render(r,view) {
      const quilt=r.recipe.family==="quilt";
      $("quiltPanel").hidden=!quilt || view!=="try";
      if (!quilt) {this.game=null;return false;}
      if (!this.game || JSON.stringify(this.game.layout)!==JSON.stringify(r.layout)) {
        this.state=r.layout.start;
        this.history=[];
      }
      this.game=r;
      if (view!=="try") return false;
      // Keep the same goal outline as the handout visible during play.
      const goal=$("diagrams").querySelector("figure:last-child svg").cloneNode(true);
      goal.setAttribute("viewBox",r.layout.cols===4?"0 0 400 300":"50 0 300 300");
      goal.setAttribute("aria-label",goal.getAttribute("aria-label").split(" Example")[0]);
      $("quiltGoal").replaceChildren(goal);
      this.buttons=new Map();
      const moves=QuiltSearch.moves(r.layout);
      for (const axis of ["R","C"]) {
        const line=$(axis==="R"?"quiltRows":"quiltCols");
        line.replaceChildren();
        for (const m of moves.filter(m=>m.axis===axis)) {
          const b=document.createElement("button"), label=engine.name(m);
          b.textContent=label.slice(label.indexOf(" ")+1).replaceAll(" ","");
          b.setAttribute("aria-label","Flip "+label.toLowerCase());
          b.onclick=()=>this.sweep(m);
          line.append(b);
          this.buttons.set(label,b);
        }
      }
      this.draw();
      return true;
    }
    clearHint() {
      for (const b of this.buttons.values()) b.classList.remove("suggested");
    }
    hint() {
      this.player.seek(this.player.last);
      this.clearHint();
      const [move]=engine.solve(this.game.layout,this.state).path;
      if (!move) return;
      this.buttons.get(engine.name(move)).classList.add("suggested");
      $("instruction").textContent=engine.action(move);
    }
    sweep(move,undo=false) {
      if (!move || $("walk").hidden || !undo && this.state===this.game.layout.goal) return;
      const before=this.state;
      this.state=QuiltSearch.step(this.game.layout,before,move);
      if (undo) this.history.pop();
      else this.history.push(move);
      this.draw(move,before);
    }
    draw(move,before) {
      const {parts,layout,recipe,path}=this.game, n=this.history.length;
      const win=this.state===layout.goal;
      this.clearHint();
      for (const b of this.buttons.values()) b.disabled=win;
      $("quiltUndo").disabled=!n;
      $("quiltHint").disabled=win;
      $("quiltCount").textContent=n+(n===1?" sweep":" sweeps")+" · Aim for "+path.length;
      const help="Rows count from the top. Columns count from the left.";
      const caption=win?"Every notch matches. You win!"+(n===path.length?" Shortest solution.":""):
        move?engine.action(move):help+(layout.sweeps==="Neighbors"?" Use + to flip two lines together.":"");
      const steps=[QuiltMotion.frame(parts,layout,this.state,caption,move)];
      if (move) steps.unshift(QuiltMotion.frame(parts,layout,before,help));
      this.player.start({recipe,walkthrough:steps});
      if (!move) return;
      if (still.matches) this.player.seek(1);
      else this.player.run(1,false);
    }
  }
  globalThis.QuiltPlay=QuiltPlay;
})();
