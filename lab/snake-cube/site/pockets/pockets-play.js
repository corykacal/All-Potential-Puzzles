// Roll the cube on the real 3D preview. The pad is the cube unfolded: the top
// is in the middle and each arrow shows the side that lands when you press it.
// Practice never changes the challenge, its pictures or the printed kit.
(() => {
  "use strict";
  const $=id=>document.getElementById(id), Game=PocketsGame, engine=PuzzleLab.engines.pockets;
  const still=matchMedia("(prefers-reduced-motion: reduce)");
  const keys=["ArrowUp","ArrowRight","ArrowDown","ArrowLeft"], compass="NESW";
  const sides={N:"north",E:"east",S:"south",W:"west"};
  const said=["away from you","right","toward you","left"];
  const cap=s=>s[0].toUpperCase()+s.slice(1);
  const times=(n,one)=>n+" "+one+(n===1?"":"s");
  class PocketsPlay {
    constructor(player,viewer) {
      this.player=player;
      this.viewer=viewer;
      this.pad=said.map((_,i)=>$("pocketsPad").querySelector('[data-way="'+i+'"]'));
      this.pad.forEach((b,i)=>b.onclick=()=>this.roll(i));
      $("pocketsLeft").onclick=()=>this.turn(1);
      $("pocketsRight").onclick=()=>this.turn(-1);
      $("pocketsUndo").onclick=()=>this.undo();
      $("pocketsHint").onclick=()=>this.hint();
      $("pocketsRestart").onclick=()=>this.restart();
      $("preview").addEventListener("keydown",e=>{
        if ($("pocketsPanel").hidden || $("walk").hidden || e.altKey) return;
        const i=keys.indexOf(e.key), command=e.ctrlKey || e.metaKey;
        if (command ? e.key.toLowerCase()!=="z" : i<0) return;
        e.preventDefault();
        if (e.repeat) return;
        if (command) this.undo();
        else if (!e.shiftKey) this.roll(i);
        else if (i%2) this.turn(i===3?1:-1);
      });
    }
    render(r,view) {
      const active=r.recipe.family==="pockets", trying=active && view==="try";
      $("pocketsPanel").hidden=!trying;
      if (!active) {this.game=null;return false;}
      if (!this.game || this.game.layout.cells!==r.layout.cells) {this.twist=0;this.reset(r);}
      this.game=r;
      this.names=engine.names;
      if (!trying) return false;
      // The arrows follow the camera. Right always rolls to the right on screen.
      this.viewer.onProject=()=>{
        const facing=this.facing();
        if (facing!==this.shown) this.draw();
      };
      this.show([this.frame(this.welcome())]);
      return true;
    }
    reset(r=this.game) {
      this.state=Game.start(r.layout,this.twist);
      this.history=[];
    }
    facing() {return ((Math.round(this.viewer.yaw/(Math.PI/2))%4)+4)%4;}
    dir(i) {return compass[(i-this.facing()+4)%4];}
    frame(caption) {return engine.frame(this.game.parts,this.game.layout,this.state,caption);}
    full() {return this.names.filter((_,i)=>this.state.filled>>i&1).length;}
    welcome() {
      const n=this.full();
      return Game.solved(this.state)?this.won():
        this.history.length?"Land each empty pocket on its own peg. "+n+" of 6 are full.":
        "Roll the cube with the arrows. Land each empty pocket on its own peg. Before the first roll you can turn the cube on the star.";
    }
    won() {
      const n=this.history.length, {par}=this.game.layout;
      return "The cube is whole. You win! "+(n===par?"No shorter way exists.":"You took "+times(n,"roll")+". The fewest is "+par+".");
    }

    // ---- moves --------------------------------------------------------------
    // Play one move from the frame on screen to the position reached. Both frames
    // carry the same words, so the message never blinks.
    move(before,caption,extra) {
      this.show([{...before,caption},{...this.frame(caption),...extra}]);
    }
    roll(i) {
      if ($("walk").hidden || Game.solved(this.state)) return;
      // The next input starts at the last stop, even mid-animation.
      const dir=this.dir(i), before=this.frame(), why=Game.why(this.state,dir);
      if (why) {
        this.move(before,this.refusal(dir,why),{dir,why,hit:this.obstacle(dir,why),duration:640});
        void this.pad[i].offsetWidth; // start the shake again on a second try
        this.pad[i].classList.add("refused");
        return;
      }
      const old=this.state;
      this.state=Game.step(old,dir);
      this.history.push({state:old,dir});
      const got=this.names.findIndex((_,k)=>(this.state.filled&~old.filled)>>k&1), name=this.names[got];
      this.fresh=got;
      this.move(before,Game.solved(this.state)?"The "+name+" clicks in. "+this.won():
        name?"The "+name+" clicks in. "+this.full()+" of 6 are full.":
        "Rolled "+said[i]+". The "+this.names[Game.faces(this.state).up.shape]+" side is on top.",{dir,duration:460});
    }
    target(dir) {
      const {side,cells,x,y}=this.state, u=x+(dir==="E")-(dir==="W"), v=y+(dir==="N")-(dir==="S");
      return u<0 || v<0 || u>=side || v>=side?null:cells[(side-1-v)*side+u];
    }
    refusal(dir,why) {
      if (why==="edge") return "The board ends there. Try another way.";
      if (why==="post") return "A post blocks that square. Try another way.";
      const {shape,filled}=Game.faces(this.state)[sides[dir]], peg=this.names[this.target(dir)];
      return filled?"The "+this.names[shape]+" side is already full, so it can't take the "+peg+" peg.":
        "The "+this.names[shape]+" pocket would land on the "+peg+" peg. It doesn't fit.";
    }
    // The part that stands in the way, as an index into the kit.
    obstacle(dir,why) {
      if (why==="edge") return undefined;
      const {x,y,side}=this.state, p=this.game.recipe.params.pitch;
      const at=[x+(dir==="E")-(dir==="W"),y+(dir==="N")-(dir==="S")].map(k=>(k-(side-1)/2)*p);
      return this.frame().parts.findIndex((q,j)=>j && q.name!=="Cube" && at.every((a,k)=>Math.abs(q.center[k]-a)<p/4));
    }
    turn(by) {
      if ($("walk").hidden || this.history.length) return;
      const before=this.frame();
      this.twist=(this.twist+by+4)%4;
      this.reset();
      this.move(before,"Turned. The "+this.names[Game.faces(this.state)[sides[this.dir(0)]].shape]+" side faces away from you.",{turn:by,duration:420});
    }
    undo() {
      if ($("walk").hidden || !this.history.length) return;
      const before=this.frame(), {state,dir}=this.history.pop();
      this.state=state;
      this.move(before,"Rolled back. "+this.full()+" of 6 are full.",{dir,back:true,duration:380});
    }
    restart() {
      this.reset();
      this.show([this.frame(this.welcome())]);
    }
    hint() {
      this.player.seek(this.player.last);
      this.draw();
      const {layout}=this.game, {pars,par}=layout;
      let button, text;
      if (!this.history.length && pars[this.twist]>par) {
        // Only the first touch is free. A better way round saves rolls.
        const best=[1,3,2].find(k=>pars[(this.twist+k)%4]===par);
        button=$(best===3?"pocketsRight":"pocketsLeft");
        text="From here it takes "+pars[this.twist]+" rolls. Turn the cube first and it takes "+par+".";
      } else {
        const way=Game.solve(layout,this.state), i=said.findIndex((_,k)=>this.dir(k)===way[0]);
        button=this.pad[i];
        text="Try rolling "+said[i]+". "+(way.length===1?"That is the last one.":"From here "+way.length+" rolls are enough.");
      }
      button.classList.add("suggested");
      $("instruction").textContent=text;
    }

    // ---- drawing ------------------------------------------------------------
    show(steps) {
      const {recipe,layout,parts}=this.game;
      this.draw();
      this.player.start({recipe,layout,parts,walkthrough:steps});
      if (steps.length===1) return;
      if (still.matches) this.player.seek(1);
      else this.player.run(1,false);
    }
    draw() {
      const faces=Game.faces(this.state), won=Game.solved(this.state), n=this.history.length, {par}=this.game.layout;
      this.shown=this.facing();
      this.pad.forEach((b,i)=>{
        const dir=this.dir(i), {shape,filled}=faces[sides[dir]], on=this.target(dir);
        const where=on===null?"the edge of the board":on==="#"?"a post":on==="."?"a bare square":"the "+this.names[on]+" peg";
        b.classList.remove("suggested","refused");
        b.disabled=won;
        b.setAttribute("aria-label","Roll "+said[i]+". The "+(filled?"full ":"empty ")+this.names[shape]+" side meets "+where+".");
        b.innerHTML=PocketsArt.face(this.game,shape,filled);
      });
      for (const [id,side,word] of [["pocketsTop","up","On top"],["pocketsUnder","down","Under"]]) {
        const {shape,filled}=faces[side];
        $(id).innerHTML=PocketsArt.face(this.game,shape,filled)+"<span>"+word+"</span>";
        $(id).setAttribute("aria-label",word+": "+(filled?"full ":"empty ")+this.names[shape]+" side");
      }
      for (const id of ["pocketsLeft","pocketsRight"]) {
        $(id).hidden=n>0;
        $(id).classList.remove("suggested");
      }
      $("pocketsRow").innerHTML=this.names.map((name,i)=>{
        const full=this.state.filled>>i&1;
        return '<li role="img" aria-label="'+cap(name)+(full?", in the cube":", still to find")+'" class="'+
          (full?"full":"")+(this.fresh===i && full?" fresh":"")+'">'+PocketsArt.mark(this.game,i,full)+"</li>";
      }).join("");
      this.fresh=-1;
      $("pocketsCount").textContent=times(n,"roll")+" · Par "+par;
      $("pocketsUndo").disabled=!n;
      $("pocketsHint").disabled=won;
      $("pocketsBoard").textContent=this.describe();
    }
    // For screen readers: where the cube stands and what is still on the board.
    describe() {
      const {side,cells,x,y}=this.state, at=i=>"row "+(Math.floor(i/side)+1)+", column "+(i%side+1);
      const list=[...cells].map((c,i)=>c==="."?"":(c==="#"?"Post":cap(this.names[c])+" peg")+" at "+at(i)+".").filter(Boolean);
      return "Cube at "+at((side-1-y)*side+x)+". "+list.join(" ")+" Rows count from the far side.";
    }
  }
  globalThis.PocketsPlay=PocketsPlay;
})();
