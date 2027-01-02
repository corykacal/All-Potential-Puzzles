// Turn the discs and slide the pin in the preview. The recipe, challenge
// pictures and solution stay as they are.
(() => {
  "use strict";
  const $=id=>document.getElementById(id), practice=PuzzleLab.engines.dials.practice;
  const still=matchMedia("(prefers-reduced-motion: reduce)");
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  class DialPlay {
    constructor(player) {
      this.player=player;
      $("dialIn").onclick=()=>this.move({slide:-1});
      $("dialOut").onclick=()=>this.move({slide:1});
      $("dialUndo").onclick=()=>this.undo();
      $("dialHint").onclick=()=>this.hint();
      $("dialRestart").onclick=()=>this.reset();
    }
    render(r,view) {
      const able=r.recipe.family==="dials" && !!r.layout.branched, active=able && view==="try";
      $("dialPanel").hidden=!active;
      if (!able) { this.game=null; return false; }
      if (!this.game || !same(this.game.layout,r.layout)) {
        this.state=practice.start(r.layout.tracks);
        this.history=[];
      }
      this.game=r;
      if (!active) return false;
      const names=practice.names(r.layout.tracks.length);
      this.turns=names.map((name,disc)=>{
        const row=document.createElement("div"), label=document.createElement("span");
        const color=r.parts[disc].color;
        label.textContent=name;
        label.style.borderColor=PuzzleViewer.paints[color]||color;
        const buttons=[1,-1].map(turn=>{
          const b=document.createElement("button");
          b.textContent=turn>0?"↺":"↻";
          b.setAttribute("aria-label","Turn the "+name.toLowerCase()+(turn>0?" counterclockwise":" clockwise"));
          b.onclick=()=>this.move({disc,turn});
          return b;
        });
        row.append(buttons[0],label,buttons[1]);
        return {row,buttons};
      });
      $("dialTurns").replaceChildren(...this.turns.map(t=>t.row));
      this.show([this.draw()]);
      return true;
    }
    button({disc,turn,slide}) {
      return slide?$(slide>0?"dialOut":"dialIn"):this.turns[disc].buttons[turn>0?0:1];
    }
    draw(caption) {
      const won=practice.solved(this.state), n=this.history.length;
      const moves=[...this.turns.flatMap((t,disc)=>[1,-1].map(turn=>({disc,turn}))),{slide:1},{slide:-1}];
      for (const move of moves) {
        const b=this.button(move);
        b.classList.remove("suggested");
        b.disabled=won;
      }
      $("dialUndo").disabled=!n;
      $("dialHint").disabled=won;
      $("dialCount").textContent=n+(n===1?" step":" steps");
      return practice.frame(this.game,this.state,caption||(won?"The gates are in line and the pin is free. You win!":
        "Turn a disc, then slide the pin where all the slots line up. Bring the gates together at the pin to let it out."));
    }
    show(steps) {
      this.player.start({recipe:this.game.recipe,walkthrough:steps,goal:this.game.walkthrough.at(-1).parts});
      if (steps.length===1) return;
      if (still.matches) this.player.seek(1);
      else this.player.run(1,false);
    }
    move(action) {
      if ($("walk").hidden || practice.solved(this.state)) return;
      const before=this.draw(), {state,why}=practice.act(this.game.layout.tracks,this.state,action);
      if (why) { this.show([{...before,caption:why}]); return; }
      this.history.push(this.state);
      this.state=state;
      this.show([before,this.draw()]);
    }
    undo() {
      if (!this.history.length) return;
      const before=this.draw();
      this.state=this.history.pop();
      this.show([before,this.draw()]);
    }
    reset() {
      this.state=practice.start(this.game.layout.tracks);
      this.history=[];
      this.show([this.draw()]);
    }
    hint() {
      this.player.seek(this.player.last);
      const route=practice.route(this.game.layout.tracks,this.state), move=route[0];
      this.button(move).classList.add("suggested");
      $("instruction").textContent=(move.slide?"Slide the pin "+(move.slide>0?"out":"in")+".":
        "Turn the "+practice.names(this.turns.length)[move.disc].toLowerCase()+(move.turn>0?" counterclockwise.":" clockwise."))+
        " "+route.length+(route.length===1?" step":" steps")+" to go.";
    }
  }
  globalThis.DialPlay=DialPlay;
})();
