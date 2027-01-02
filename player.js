// The camera fits the whole path once, so moving a piece never changes zoom.
(() => {
  "use strict";
  const G=PuzzleGeometry, $=id=>document.getElementById(id);
  const still=matchMedia("(prefers-reduced-motion: reduce)");
  function samePose(a,b) {
    return a.rotate===b.rotate && a.invert===b.invert && a.center.every((x,i)=>x===b.center[i]);
  }
  function brighten(color) {
    return "#"+[1,3,5].map(i=>Math.min(255,Math.round(parseInt(color.slice(i,i+2),16)*1.2+15))
      .toString(16).padStart(2,"0")).join("");
  }
  function lightCheck(frame) {
    const box=$("lightCheck");
    box.hidden=!frame.layer;
    if (box.hidden) return;
    [frame.layer,frame.through].forEach((mask,index)=>{
      const canvas=box.children[index].querySelector("canvas");
      const ctx=canvas.getContext("2d"), n=Math.sqrt(mask.length), pitch=canvas.width/(n+1);
      ctx.fillStyle=index?"#102440":"#326699";
      ctx.fillRect(0,0,canvas.width,canvas.height);
      ctx.fillStyle=index?"#ffdc64":"#ffffff";
      for (let j=0;j<mask.length;j++) if (mask[j]==="1")
        ctx.fillRect((j%n+.72)*pitch,(Math.floor(j/n)+.72)*pitch,.56*pitch,.56*pitch);
    });
  }
  class Player {
    constructor(viewer) {
      this.viewer=viewer;
      $("next").onclick=()=>this.move(1);
      $("previous").onclick=()=>this.move(-1);
      $("timeline").oninput=()=>this.seek($("timeline").valueAsNumber);
      $("play").onclick=()=>{
        if (this.running) {this.stop();return;}
        if (this.cursor>=this.last) this.seek(0);
        this.run(this.last,true);
      };
      document.addEventListener("visibilitychange",()=>{if(document.hidden)this.stop();});
    }
    stop() {
      cancelAnimationFrame(this.id);
      this.running=false;
      $("play").textContent="Play";
      $("play").classList.remove("pause");
    }
    start(result) {
      this.stop();
      this.lastStepAt=-Infinity;
      const reuse=["tilt","loop","quilt","dials"].includes(result.recipe.family) && this.result?.recipe===result.recipe;
      this.result=result;
      this.family=result.recipe.family;
      this.steps=result.walkthrough;
      this.last=this.steps.length-1;
      if (!reuse) this.frame=this.measure(result);
      $("timeline").max=this.last;
      this.seek(0);
    }
    measure(result) {
      if (this.family==="snake") return PuzzleLab.engines.snake.bounds(result);
      if (result.rig) return result.frame||PuzzleRigPlay.prepare(result).frame;
      const frames=[this.steps[0].parts,this.steps.at(-1).parts];
      if (result.goal) frames.push(result.goal);
      if (this.family==="comb") frames.push(PuzzleLab.engines.comb.frameParts(result));
      if (this.family==="quilt") frames.push(QuiltMotion.frameParts(result));
      if (this.family==="ferry") frames.push(this.steps[1].parts);
      if (this.family==="tilt") {
        // A practice move can go in any direction. Fit all four poses
        // once per tray, even when starting from a stationary preview.
        const first=this.steps[0];
        for (const d of "URDL") frames.push(PuzzleMotion.pose({
          recipe:result.recipe,path:[d],walkthrough:[first,first]
        },1,.5));
      }
      if (["breakwater","ferry"].includes(this.family))
        frames.push(PuzzleMotion.pose(result,1,.5));
      return this.family==="relay"?(result.resetFrame||RelayMotion.frame(result)):
        PuzzleViewer.measure(frames.flatMap(parts=>parts.flatMap(p=>G.assemble(p).v)));
    }
    seek(i) {
      this.stop(); this.cursor=i; this.draw();
    }
    move(d) {
      // Finish an in-flight move on this click. A burst of further clicks
      // advances one whole pose at a time instead of queuing animations.
      const now=performance.now();
      const instant=this.running || !Number.isInteger(this.cursor) || now-this.lastStepAt<500;
      this.lastStepAt=now;
      if (d===1 && this.cursor>=this.last) {this.seek(0);return;}
      const goal=d===1?Math.floor(this.cursor)+1:Math.ceil(this.cursor)-1;
      if (goal<0) return;
      if (instant || still.matches) this.seek(goal);
      else this.run(goal,false);
    }
    duration(i) {
      if (this.steps[i]?.duration) return this.steps[i].duration;
      if (this.family==="comb" || this.family==="toggles") return 1300;
      if (this.family==="breakwater") return 2100;
      if (this.family==="blocks") return 1150;
      if (this.family==="dials" || this.family==="relay") return 1350;
      if (this.family==="ferry" && this.result.recipe.form!=="corners" && (i===1 || i===this.last)) return 1500;
      return 680;
    }
    run(goal,auto) {
      this.stop(); this.running=true; $("play").textContent="Pause";
      $("play").classList.add("pause");
      const sign=goal>this.cursor?1:-1;
      let lastTime=performance.now(),hold=0;
      const tick=now=>{
        const elapsed=Math.max(0,Math.min(now-lastTime,100));
        lastTime=now;
        if (now>=hold) {
          const target=sign>0?Math.floor(this.cursor)+1:Math.ceil(this.cursor)-1;
          const duration=this.duration(Math.max(target,Math.ceil(this.cursor)));
          const delta=Math.min(Math.abs(target-this.cursor),elapsed/duration);
          this.cursor=Math.abs(target-this.cursor)<=delta?target:this.cursor+sign*delta;
          this.draw();
          if (this.cursor===goal) {this.stop();return;}
          if (auto && this.cursor===target) hold=now+700;
        }
        this.id=requestAnimationFrame(tick);
      };
      this.id=requestAnimationFrame(tick);
    }
    draw() {
      const i=Math.ceil(this.cursor), t=this.cursor-i+1;
      const frame=this.steps[i], prior=this.steps[Math.max(0,i-1)];
      if (this.family==="blackout" && this.lastMask!==frame) {
        this.lastMask=frame;
        lightCheck(frame);
      }
      const parts=PuzzleMotion.pose(this.result,i,t);
      this.viewer.set(parts.map((p,j)=>{
        const mesh=G.assemble(p);
        const lead=frame.lit||frame.lead;
        if (lead?lead.includes(p.name):i && !samePose(prior.parts[j],frame.parts[j])) mesh.color=brighten(p.color);
        if (this.family==="snake") mesh.color=PuzzleLab.engines.snake.shade(this.result,i,t,j);
        return mesh;
      }),this.frame);
      $("progress").textContent=i?"Step "+i+" / "+this.last:"Start · "+this.last+" steps";
      $("instruction").textContent=frame.caption;
      $("timeline").value=i;
      $("previous").disabled=!this.cursor;
      $("next").classList.toggle("restart",this.cursor===this.last);
      $("next").textContent=this.cursor===this.last?"Restart":"Next";
    }
  }
  globalThis.SolutionPlayer=Player;
})();
