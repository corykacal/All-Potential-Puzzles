// Practice is local to the preview. The seed, parts, pictures, score
// and printable solution always belong to the original challenge.
(() => {
  "use strict";
  const $=id=>document.getElementById(id), tilt=PuzzleLab.engines.tilt;
  const keys={ArrowUp:"U",ArrowRight:"R",ArrowDown:"D",ArrowLeft:"L"};
  const same=(a,b)=>a.every((p,i)=>p===b[i]);
  class TiltPlay {
    constructor(player) {
      this.player=player;
      this.edges=Array.from($("tiltPad").children);
      for (const b of this.edges) b.onclick=()=>this.move(b.dataset.edge);
      $("preview").addEventListener("keydown",e=>{
        if ($("tiltPanel").hidden || $("walk").hidden || $("tiltPicker").open ||
            e.altKey || e.ctrlKey || e.metaKey || !Object.hasOwn(keys,e.key)) return;
        e.preventDefault();
        if (!e.repeat) this.move(keys[e.key]);
      });
      $("tiltRestart").onclick=()=>this.place(this.game.layout.start);
      $("tiltHint").onclick=()=>this.hint();
      $("tiltMatch").onclick=()=>this.match();
      $("tiltCancel").onclick=()=>$("tiltPicker").close();
      $("tiltFromStart").onclick=()=>this.guide(false);
      $("tiltFromHere").onclick=()=>this.guide(true);
    }
    render(r,view) {
      const active=r.recipe.family==="tilt", trying=active && view==="try";
      const fromPractice=!$("tiltPanel").hidden;
      $("views").querySelector('[data-val="try"]').hidden=!active && !["loop","toggles","quilt"].includes(r.recipe.family) &&
        !(r.recipe.family==="dials" && r.layout.branched) && !(r.rig && PuzzleRigPlay.handles(r));
      $("tiltPanel").hidden=!trying;
      $("tiltOrigin").hidden=true;
      // The tray takes the arrow keys here. Elsewhere they turn the model.
      this.player.viewer.keys=!trying;
      if ($("tiltPicker").open) $("tiltPicker").close();
      if (!active) { this.game=null; return false; }
      if (!this.game || r.recipe.seed!==this.game.recipe.seed ||
          !same(r.layout.start,this.game.layout.start) || !same(r.layout.goal,this.game.layout.goal) ||
          r.layout.rooms.join()!==this.game.layout.rooms.join()) {
        this.position=r.layout.start.slice();
        this.count=0;
      }
      this.game=r;
      this.board=tilt.forLayout(r.layout);
      if (trying) {
        this.place(this.position,this.count);
        return true;
      }
      if (view==="solve" && !same(this.position,r.layout.start) && !same(this.position,r.layout.goal)) {
        $("tiltOrigin").hidden=false;
        this.guide(fromPractice);
        return true;
      }
      return false;
    }
    guide(here) {
      $("tiltFromStart").setAttribute("aria-pressed",!here);
      $("tiltFromHere").setAttribute("aria-pressed",here);
      this.player.start(here?this.board.preview(this.game,this.position):this.game);
    }
    place(pos,count=0) {
      this.position=pos.slice();
      this.count=count;
      const still=this.board.preview(this.game,pos,[]);
      if (!same(pos,this.game.layout.goal)) still.walkthrough[0].caption=
        "Lower an edge with the buttons or arrow keys. Cover all four "+(this.game.layout.generated?"flags.":"rings.");
      this.player.start(still);
      this.status();
    }
    status() {
      const covered=this.position.filter((p,i)=>p===this.game.layout.goal[i]).length;
      $("tiltCount").textContent=this.count+(this.count===1?" tilt":" tilts")+" · "+covered+"/4 covered";
      $("tiltHint").disabled=covered===4;
      for (const b of this.edges) {
        b.classList.remove("suggested");
        b.disabled=covered===4;
      }
    }
    move(d) {
      if (same(this.position,this.game.layout.goal)) return;
      // The next input starts at the last stop, even mid-animation.
      const step=this.board.preview(this.game,this.position,[d]);
      step.walkthrough[1].duration=620;
      this.position=step.walkthrough[1].state;
      this.count++;
      this.status();
      this.player.start(step);
      this.player.move(1);
    }
    hint() {
      this.player.seek(this.player.last);
      const [d]=this.board.solve(this.position);
      const button=this.edges.find(b=>b.dataset.edge===d);
      button.classList.add("suggested");
      $("instruction").textContent="Try lowering the "+button.textContent.toLowerCase()+" edge.";
    }
    match() {
      this.player.seek(this.player.last);
      const pos=this.position.slice(), cells=[];
      const {rooms,goal,start,generated}=this.game.layout, board=this.board;
      function update() {
        for (const {button,i,j} of cells) button.setAttribute("aria-pressed",pos[i]===j);
        const ok=board.isSettled(pos);
        $("tiltUse").disabled=!ok;
        $("tiltCheck").textContent=ok?"Ready. Check the four dots against your tray.":
          "Check the dots. All four pucks must have stopped after the same tilt.";
      }
      $("tiltMap").replaceChildren();
      rooms.forEach((room,i)=>{
        const maze=document.createElement("div"), n=room.length;
        const name=["Top left","Top right","Bottom left","Bottom right"][i];
        Array.from(room.join("")).forEach((square,j)=>{
          if (square==="#") { maze.append(document.createElement("span")); return; }
          const button=document.createElement("button"), ring=(generated?start:goal)[i]===j;
          const target=generated && goal[i]===j;
          if (target) {
            const flag=document.createElement("span");
            flag.className="flag";
            flag.style.clipPath="polygon("+TiltMesh.flag.map(([x,y])=>
              (50+150*x)+"% "+(50+150*y)+"%").join(",")+")";
            button.append(flag);
          }
          button.classList.toggle("ring",ring);
          button.setAttribute("aria-label",name+", row "+(1+Math.floor(j/n))+
            ", column "+(1+j%n)+(target?", flag":ring?", circle":""));
          button.onclick=()=>{pos[i]=j; update();};
          cells.push({button,i,j});
          maze.append(button);
        });
        $("tiltMap").append(maze);
      });
      $("tiltUse").onclick=()=>{
        $("tiltPicker").close();
        this.place(pos);
      };
      update();
      $("tiltPicker").showModal();
    }
  }
  globalThis.TiltPlay=TiltPlay;
})();
