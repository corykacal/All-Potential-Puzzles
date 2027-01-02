// The Snake's own controls: a menu of pictures, and a grid to draw a new one.
(() => {
  "use strict";
  const $=id=>document.getElementById(id), side=9, need=18;
  const engine=PuzzleLab.engines.snake, {own}=engine;

  // Find a snake for a drawing, then a way to fold it by hand. Yields progress.
  // This function also runs inside a worker, so it uses nothing from above.
  function* job(rows,seed) {
    const S=ShapeSnake, cells=S.drawing(rows), goal=S.solid(cells), brick=S.solid(S.BRICK), rounds=4;
    let best=null, problem=null;
    for (let k=0;k<rounds && !(best && best.targetFolds===1);k++) {
      let e;
      try {
        const run=S.search(cells,{seed:seed+k});
        for (;;) {
          const {done,value}=run.next();
          if (done) {e=value; break;}
          yield {part:(k+.9*Math.min(1,value.work/value.budget/1.5))/rounds};
        }
      } catch (error) {
        if (/^No single chain/.test(error.message)) throw error;
        problem=error; continue;
      }
      // Keep the one with the fewest folds that the page can count again.
      if (best && e.targetFolds>=best.targetFolds) continue;
      const a=S.count(goal,e.turns,1e6,3e6), b=S.count(brick,e.turns,1e6,3e6), deadEnds=S.grade(goal,e.turns,3e6);
      if (!a.exact || !b.exact || !isFinite(deadEnds)) continue;
      yield {part:(k+.92)/rounds,moves:true};
      const {moves}=SnakeMotion.analyse({turns:e.turns,target:a.fold,brick:b.fold},{via:"short",tries:40});
      if (!moves) {problem=Error("The snake exists, but no way to fold it by hand was found. Try again or move a square."); continue;}
      best={turns:e.turns,targetFolds:a.folds,moves};
      yield {part:(k+1)/rounds,best};
    }
    if (!best) throw problem||Error("No snake found for this picture. Try again or move a square.");
    return best;
  }
  // Start the job in a worker made from the scripts already on the page, which
  // also works when the page is opened as a file. Otherwise run short slices.
  function start(rows,seed,{progress,finish,fail}) {
    let worker, timer, over=false;
    const stop=()=>{over=true; worker?.terminate(); clearTimeout(timer);};
    const end=(act,value)=>{if (!over) {stop(); act(value);}};
    function slices() {
      const run=job(rows,seed);
      const slice=()=>{
        try {
          const until=performance.now()+30;
          let x; do x=run.next(); while (!x.done && !x.value.best && performance.now()<until);
          if (x.done) {end(finish,x.value); return;}
          progress(x.value);
          if (!over) timer=setTimeout(slice,0);
        } catch (error) {end(fail,error.message);}
      };
      timer=setTimeout(slice,0);
    }
    try {
      const code=SnakeCode.map(f=>"("+f+")();").join("\n")+"\nconst job="+job+";\n"+
        "onmessage=({data})=>{let last=0;try{const run=job(...data);for(;;){const x=run.next();"+
        "if(x.done){postMessage({finish:x.value});return;}"+
        "if(x.value.best||x.value.moves||Date.now()-last>80){last=Date.now();postMessage({progress:x.value});}}}"+
        "catch(error){postMessage({fail:error.message});}};";
      const url=URL.createObjectURL(new Blob([code],{type:"text/javascript"}));
      worker=new Worker(url);
      let alive=false;
      worker.onmessage=({data})=>{
        alive=true;
        if (over) return;
        if (data.progress) progress(data.progress);
        else if (data.finish) end(finish,data.finish);
        else end(fail,data.fail);
      };
      worker.onerror=event=>{
        event.preventDefault?.();
        if (over) return;
        worker.terminate(); worker=null;
        if (alive) end(fail,"The search stopped. Try again."); else slices();
      };
      worker.postMessage([rows,seed]);
      setTimeout(()=>URL.revokeObjectURL(url),10000);
    } catch {worker=null; slices();}
    return stop;
  }

  // Why a drawing cannot work. Returns {text,bad:[squares to mark],ok}.
  const near=i=>[[0,-1],[0,1],[-1,0],[1,0]].map(([r,c])=>[Math.floor(i/side)+r,i%side+c])
    .filter(([r,c])=>r>=0 && c>=0 && r<side && c<side).map(([r,c])=>r*side+c);
  function groups(on) {
    const left=new Set(on), list=[];
    while (left.size) {
      const group=[], stack=[left.values().next().value];
      left.delete(stack[0]);
      while (stack.length) {
        const i=stack.pop(); group.push(i);
        for (const j of near(i)) if (left.delete(j)) stack.push(j);
      }
      list.push(group);
    }
    return list.sort((a,b)=>b.length-a.length);
  }
  const some=(n,word)=>n+" "+word+(n===1?"":"s");
  function verdict(on) {
    const list=[...on].sort((a,b)=>a-b);
    if (!list.length) return {text:"Click squares to draw. The picture becomes 2 cubes thick.",bad:[]};
    const apart=groups(list);
    if (list.length<need) return {text:"Add "+some(need-list.length,"more square")+"."+
      (apart.length>1?" All squares must join along their edges.":""),bad:[]};
    if (list.length>need) return {text:"Remove "+some(list.length-need,"square")+".",bad:[]};
    if (apart.length>1) return {text:"Join the marked squares to the rest along their edges. Corners do not count.",bad:apart.slice(1).flat()};
    const found=ShapeSnake.exists(ShapeSnake.solid(ShapeSnake.drawing(rows(on))));
    if (found) return {text:"One snake can fill this picture. Now find one that also folds into the brick.",bad:[],ok:true};
    if (found===null) return {text:"Hard to tell at a glance. The search will find out.",bad:[],ok:true};
    // The snake visits each square at most twice. Taking out one square or a few
    // leaves at most two pieces of snake for each, plus one.
    const pick=(from,n)=>n?from.flatMap((v,i)=>pick(from.slice(i+1),n-1).map(rest=>[v,...rest])):[[]];
    for (let n=1;n<4;n++) for (const cut of pick(list,n)) {
      const arms=groups(list.filter(i=>!cut.includes(i))).length;
      if (arms>2*n+1) return {bad:cut,text:n===1?arms+" arms meet at the marked square. A snake passes it only twice, so it cannot reach them all. Move one arm.":
        "The marked squares hold "+arms+" parts together. A snake can reach only "+(2*n+1)+" of them. Join two parts."};
    }
    return {text:"No single snake can fill this picture. A full search ruled it out. Move a square.",bad:[]};
  }
  // Crop the grid to the picture, top row first.
  function rows(on) {
    const r=[...on].map(i=>Math.floor(i/side)), c=[...on].map(i=>i%side), left=Math.min(...c), right=Math.max(...c);
    return Array.from({length:Math.max(...r)-Math.min(...r)+1},(_,y)=>Array.from({length:right-left+1},(_,x)=>
      on.has((y+Math.min(...r))*side+left+x)?"X":".").join(""));
  }

  class Play {
    constructor(changed) {
      this.changed=changed; this.on=new Set(); this.mine=""; this.drawing=false;
      this.params={shape:"Heart",drawing:""};
      const panel=document.createElement("section");
      panel.id="snakePanel"; panel.hidden=true; panel.setAttribute("aria-label","Picture to fold");
      panel.innerHTML='<div class="label" id="snakeLabel">Picture, easy to hard</div><div id="snakeShapes" role="group" aria-labelledby="snakeLabel"></div>'+
        '<div id="snakeDraw" hidden><div class="line"><strong id="snakeCount"></strong><button type="button" class="text" id="snakeClear">Clear</button></div>'+
        '<div id="snakeGrid" role="group" aria-label="Drawing, 9 by 9 squares. Arrow keys move, Space fills."></div>'+
        '<p id="snakeVerdict" role="status"></p><progress id="snakeBar" max="1" value="0" aria-label="Search progress" hidden></progress>'+
        '<button type="button" id="snakeFind">Find a snake</button><button type="button" id="snakeStop" hidden>Stop</button></div>';
      $("mode").before(panel);
      this.menu(); this.grid();
      $("snakeFind").onclick=()=>this.find();
      $("snakeStop").onclick=()=>this.halt(true);
      $("snakeClear").onclick=()=>{this.halt(); this.on.clear(); this.check();};
      // Both Reset buttons bring back the heart. Listen before the page does.
      for (const id of ["defaults","resetGeneration"]) $(id).addEventListener("click",()=>this.choose("Heart",true),true);
      this.check();
    }
    get own() {return this.params.shape===own;}
    menu() {
      engine.catalog();
      for (const shape of [...engine.fields[0][2]]) {
        const b=document.createElement("button");
        b.type="button"; b.dataset.shape=shape;
        if (shape===own) b.textContent="Draw your own";
        else {
          const e=engine.pick(0,0,shape), ways=some(e.targetFolds,"way");
          b.innerHTML=SnakePictures.thumb(e.target)+"<small>"+ways+"</small>"; b.title=shape+", "+ways+" to fold it"; b.setAttribute("aria-label",b.title);
        }
        $("snakeShapes").append(b);
      }
      $("snakeShapes").onclick=event=>{
        const b=event.target.closest("button");
        if (b) this.choose(b.dataset.shape);
      };
    }
    choose(shape,quiet=false) {
      const before=this.params;
      this.halt();
      this.drawing=shape===own;
      // An empty grid is no puzzle yet. Keep the present one until a snake is found.
      if (shape!==own) this.params={shape,drawing:""};
      else if (this.mine) this.params={shape,drawing:this.mine};
      this.mark();
      if (!quiet && (before.shape!==this.params.shape || before.drawing!==this.params.drawing)) this.changed();
    }
    mark() {
      for (const b of $("snakeShapes").children)
        b.setAttribute("aria-pressed",b.dataset.shape===(this.drawing?own:this.params.shape));
      $("snakeDraw").hidden=!this.drawing;
    }
    // Shown for this family only. Returns the choices that the page adds to its own.
    panel(show) {
      $("snakePanel").hidden=!show;
      if (!show) {this.halt(); return {};}
      this.mark();
      return this.params;
    }
    // A drawing has one snake. A picture with one snake has no levels either.
    levels(level) {
      const {shape}=this.params;
      if (engine.choices(shape)<2) for (const id of ["levelLabel","level"]) $(id).hidden=true;
      $("seed").disabled=this.own; $("shuffle").disabled=engine.choices(shape,level)<2;
    }
    restore({shape,drawing}) {
      this.halt();
      this.params={shape,drawing:shape===own?drawing:""};
      this.drawing=shape===own;
      if (this.own) {
        this.mine=drawing;
        const list=drawing.split(" ")[0].split("/"), top=Math.floor((side-list.length)/2), left=Math.floor((side-list[0].length)/2);
        this.on=new Set(list.flatMap((row,r)=>[...row].flatMap((c,i)=>c==="X"?[(r+top)*side+left+i]:[])));
        this.check("This drawing is the puzzle now.");
      }
      this.mark();
    }

    grid() {
      const host=$("snakeGrid");
      for (let i=0;i<side*side;i++) {
        const b=document.createElement("button");
        b.type="button"; b.dataset.cell=i; b.tabIndex=i===40?0:-1;
        b.setAttribute("aria-label","Row "+(Math.floor(i/side)+1)+", column "+(i%side+1));
        host.append(b);
      }
      const set=(i,fill)=>{
        if (this.on.has(i)===fill) return;
        this.halt();
        if (fill) this.on.add(i); else this.on.delete(i);
        this.check();
      };
      let fill=null;
      const cell=event=>{
        const b=document.elementFromPoint(event.clientX,event.clientY)?.closest?.("#snakeGrid button");
        return b?+b.dataset.cell:-1;
      };
      host.onpointerdown=event=>{
        const i=cell(event);
        if (i<0 || event.button) return;
        event.preventDefault();
        host.setPointerCapture?.(event.pointerId);
        fill=!this.on.has(i); set(i,fill); this.focus(i);
      };
      host.onpointermove=event=>{const i=fill===null?-1:cell(event); if (i>=0) set(i,fill);};
      host.onpointerup=host.onpointercancel=()=>{fill=null;};
      // Keyboard and assistive technology send a click without a pointer.
      host.onclick=event=>{
        const b=event.target.closest("button");
        if (b && !event.detail) set(+b.dataset.cell,!this.on.has(+b.dataset.cell));
      };
      host.onkeydown=event=>{
        const i=+event.target.dataset.cell, step={ArrowUp:-side,ArrowDown:side,ArrowLeft:-1,ArrowRight:1}[event.key];
        if (!step || !near(i).includes(i+step)) return;
        event.preventDefault(); this.focus(i+step);
      };
    }
    focus(i) {
      for (const b of $("snakeGrid").children) b.tabIndex=+b.dataset.cell===i?0:-1;
      $("snakeGrid").children[i].focus({preventScroll:true});
    }
    check(text) {
      const {text:why,bad,ok}=verdict(this.on);
      for (const b of $("snakeGrid").children) {
        const i=+b.dataset.cell;
        b.setAttribute("aria-pressed",this.on.has(i)); b.classList.toggle("bad",bad.includes(i));
      }
      $("snakeCount").textContent=this.on.size+" of "+need+" squares";
      $("snakeVerdict").textContent=text||why;
      $("snakeFind").disabled=!ok; $("snakeClear").disabled=!this.on.size;
      $("snakeFind").textContent="Find a snake";
    }
    find() {
      const list=rows(this.on), key=list.join("/");
      let best=null, seen=0;
      this.halt();
      // Searching again continues with other random chains.
      this.seed=(this.seed??41)+1;
      $("snakeFind").hidden=true; $("snakeStop").hidden=$("snakeBar").hidden=false;
      $("snakeStop").textContent="Stop"; $("snakeStop").focus({preventScroll:true});
      $("snakeBar").value=0; $("snakeVerdict").textContent="Looking for a snake that folds into both solids. This can take a minute.";
      const use=e=>{
        this.end();
        try {
          const drawing=key+" "+e.turns+" "+engine.writeRoute(e.moves);
          const {targetFolds,deadEnds}=engine.readDrawing(drawing);
          this.mine=drawing; this.params={shape:own,drawing};
          $("snakeFind").textContent="Find another snake";
          $("snakeVerdict").textContent="Done. This is the puzzle now, with "+some(targetFolds,"way")+" to fold the picture and "+deadEnds.toLocaleString("en-US")+" dead ends.";
          this.changed();
        } catch (error) {$("snakeVerdict").textContent=error.message;}
      };
      const stop=start(list,1000*this.seed,{
        progress:x=>{
          seen=Math.max(seen,x.part); $("snakeBar").value=seen;
          if (x.moves && !best) $("snakeVerdict").textContent="Found one. Working out how to fold it by hand.";
          if (x.best) {
            best=x.best; $("snakeStop").textContent="Use this one";
            if (best.targetFolds>1) $("snakeVerdict").textContent="Found a snake with "+best.targetFolds+" ways to fold the picture. Looking for one with a single way.";
          }
        },
        finish:use,
        fail:text=>{this.end(); this.check(text);}
      });
      this.running={stop,use:()=>best?use(best):null,best:()=>best};
    }
    end() {
      this.running=null;
      const focus=document.activeElement===$("snakeStop");
      $("snakeStop").hidden=$("snakeBar").hidden=true; $("snakeFind").hidden=false;
      if (focus) $("snakeFind").focus({preventScroll:true});
    }
    // Stop keeps the best snake so far, if the person pressed the button.
    halt(asked=false) {
      const {running}=this;
      if (!running) return;
      running.stop();
      if (asked && running.best()) running.use();
      else {this.end(); if (asked) this.check("Stopped. Your drawing is still here.");}
    }
  }
  globalThis.SnakePlay=Object.assign(Play,{job,start,verdict,rows});
})();
