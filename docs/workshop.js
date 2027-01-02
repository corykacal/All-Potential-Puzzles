/* All Potential Puzzles · MIT. Nothing leaves the browser during generation. */
(() => {
  "use strict";
  const {engines,generate}=PuzzleLab, G=PuzzleGeometry;
  const $=id=>document.getElementById(id);
  const viewer=new PuzzleViewer($("scene"));
  const player=new SolutionPlayer(viewer);
  const tiltPlay=new TiltPlay(player);
  const turnPlay=new TurnPlay(player,viewer);
  const quiltPlay=new QuiltPlay(player);
  const dialPlay=new DialPlay(player);
  const snakePlay=new SnakePlay(()=>{if (!["exploded","plate"].includes(view)) view="win";fields(read("printFields"));resetView();schedule(20);});
  const rigPlay=new RigPlay(player,viewer);
  // Kept for old recipes and shared links, but not offered in the list. Delete an id to bring it back.
  const retired=new Set(["ferry","breakwater","comb","toggles","blackout","loop","quilt"]);
  let family="relay", form, level=1, size=1, autoSize=true, expert=false, view="start", result;
  let legacy=false;
  const gaps=new PrintFit.Gaps(()=>localStorage);
  const currentEngine=()=>legacy?engines[family].legacy:PuzzleForms.engine(family,form);
  const versionName=id=>({freight:"grips",harbor:"posts",canopy:"posts",lid:"posts",switches:"posts",crossgrain:"comb"}[id]||id);
  const physical=()=>PuzzleForms.forms[family]?.[form];
  let timer, toastTimer, toggleRule="Restricted", dotMode="Moving dot";
  const isTransfer=()=>family==="toggles";
  function resetView() {
    viewer.reset();
    Object.assign(viewer,engines[family].page?.view);
    // Match the edge names on the sheet and show the depth of the lanes.
    if (isTransfer()) { viewer.yaw=0; viewer.pitch=1.25; viewer.factor=1.16; }
    if (family==="tilt") { viewer.yaw=0; viewer.pitch=1.19; }
    if (family==="loop") { viewer.yaw=0;viewer.pitch=1.29;viewer.factor=1.18; }
    if (family==="quilt") { viewer.yaw=0;viewer.pitch=1.32;viewer.factor=1.18; }
    if (family==="snake") { viewer.yaw=engines.snake.view.yaw;viewer.pitch=engines.snake.view.tilt; }
  }
  const subtitle=id=>id==="ferry"?"Move the gap":engines[id].subtitle;
  const offered=["relay",...Object.keys(engines).filter(id=>id!=="relay" && !retired.has(id))];
  for (const id of offered) {
    const e=engines[id];
    const b=document.createElement("button");
    b.dataset.val=id; b.dataset.icon=Object.keys(PuzzleForms.forms[id]||{})[0]||id;
    b.innerHTML='<div><strong>'+e.title+'</strong><span>'+subtitle(id)+'</span></div>';
    $("families").append(b);
  }
  function toast(message) {
    clearTimeout(toastTimer); $("toast").textContent=message; $("toast").hidden=false;
    toastTimer=setTimeout(()=>$("toast").hidden=true,Math.max(3800,70*message.length));
  }
  function group(id,action) {
    $(id).onclick=event=>{
      const b=event.target.closest("button");
      if (b && b.getAttribute("aria-pressed")!=="true") action(b.dataset.val);
    };
  }
  function mark(id,value) {
    for (const b of $(id).children) b.setAttribute("aria-pressed",b.dataset.val===String(value));
  }
  const notes={
    snake:engines.snake.page.note,
    quilt:"Single flips one line. Neighbors also allows two adjacent lines in one sweep. Pick a shortest solution or let difficulty choose it.",
    loop:"Choose the fewest turns needed and how many bridges cross the track. Each new board uses the same six knobs.",
    tilt:"Choose the minimum number of tilts and how many shortest routes work. A new seed carves four new mazes.",
    blackout:"Set the grid, layer count and number of winning alignments. Each loose plate has eight orientations.",
    roll:"Choose the minimum number of rolls. A new seed changes the bridges. Start with 1 up and finish with 6 up.",
    relay:"Free the split ring. Expert and seed 42 recreate Relay. For Switchback choose 3 rails, 4 sectors, 9 crossings and rank 1.",
    ferry:"Choose Generated to set the board size and slider count, or a research kit to filter starting packings.",
    sliders:"Choose a 4–9 cell board and 3–26 bars. Leave room for the grip bar and a short blocker.",
    dials:"Slots branch and many branches are dead ends. Try 2 or 3 discs.",
    blocks:"Custom box accepts 2–12 pieces. The four-copy designs use identical shapes.",
    breakwater:"Keep a path open. Protected edges cannot be touched while open.",
    comb:"The seed changes the tile teeth. Each set has exactly two complete fits. Keep all nine tiles together."
  };
  // Update related choices in place, keeping keyboard focus on the selected control.
  function controls(host,definitions,state) {
    let next=host.firstElementChild;
    for (const [key,label,from] of definitions) {
      const values=state.options[key];
      if (!values) continue;
      let input=host.querySelector('[name="'+key+'"]');
      if (!input) {
        const wrap=document.createElement("label");
        input=document.createElement("select");
        wrap.append(document.createTextNode(label),input);
        input.name=key;
        input.oninput=()=>{
          if (key==="pitch") autoSize=false;
          if (host.id==="printFields") { gaps.changed(family,params(),key); showFit(); }
          if (host.id==="fields") fields(preserve(key));
          schedule(35);
        };
      }
      const wrap=input.parentNode;
      if (wrap!==next) host.insertBefore(wrap,next);
      next=wrap.nextElementSibling;
      wrap.className=Array.isArray(from)?"wide":"";
      wrap.firstChild.textContent=key==="maximum" && family==="sliders"?"Maximum slides":
        family==="breakwater" && dotMode==="Moving dot"?label.replace("flips","moves"):label;
      const signature=values.join("|");
      if (signature!==input.dataset.allowed) {
        input.replaceChildren(...values.map(x=>new Option(key==="maximum" && x===0?"No limit":key==="rank" && !x?"Use seed":x,x)));
        input.dataset.allowed=signature;
      }
      input.dataset.numeric=String(!Array.isArray(from));
      input.value=state.params[key];
      input.disabled=values.length===1;
    }
    while (next) {const after=next.nextElementSibling; next.remove();next=after;}
  }
  function read(id) {
    return Object.fromEntries([...$(id).querySelectorAll("select")].map(f=>
      [f.name,f.dataset.numeric==="true"?Number(f.value):f.value]));
  }
  function params() {
    return {...read("fields"),...read("printFields"),
      ...(family==="snake"?snakePlay.params:{}),
      ...(isTransfer()?{rule:toggleRule}:family==="breakwater"?{mode:dotMode}:{})};
  }
  function preserve(changed) {
    const p=params();
    // A wide-open range stays open when a seed, board or kit changes.
    // Keep narrower filters if the next batch can still satisfy them.
    if (!["minimum","maximum"].includes(changed)) {
      const lo=$("fields").querySelector('[name="minimum"]');
      const hi=$("fields").querySelector('[name="maximum"]');
      if (lo?.selectedIndex===0 && p.minimum>=currentEngine().defaults(level,size).minimum) delete p.minimum;
      if (hi && hi.selectedIndex===hi.length-1) delete p.maximum;
    }
    return p;
  }
  // The screw cap of an original Dials link stays as it was shared.
  function fitMessage(settings) {
    const message=gaps.message(family,settings), tight=!gaps.own && !["4","5"].includes(gaps.pins);
    return legacy && family==="dials" && tight && !message.short?{short:true,
      note:"The screw cap of this original kit keeps its 0.32 mm gap. Reset the design for a fitted cap."}:message;
  }
  function showFit() {
    const {note,short}=fitMessage(params()), list=$("fitTest");
    $("fitPanel").hidden=retired.has(family);
    list.replaceChildren(...(gaps.own?[["own","Custom gaps"]]:[]).concat(PrintFit.readings).map(([value,text])=>new Option(text,value)));
    list.value=gaps.own?"own":gaps.pins;
    $("fitNote").textContent=note;
    $("fitNote").classList.toggle("warning",short);
  }
  function showDesignChoices() {
    $("forms").hidden=family!=="ferry";
    $("ruleLabel").hidden=$("ruleChoice").hidden=!isTransfer();
    $("mode").hidden=$("shuffle").parentNode.hidden=isTransfer();
    mark("ruleChoice",toggleRule);
    $("dotChoice").hidden=family!=="breakwater";
    mark("dotChoice",dotMode);
  }
  function fields(values={}) {
    const engine=currentEngine();
    if (family==="breakwater") values={...values,mode:dotMode};
    values={...values,...snakePlay.panel(family==="snake")};
    showDesignChoices();
    const listed=$("families").querySelector('[data-val="'+family+'"]');
    if (listed) listed.dataset.icon=form||family;
    if (physical()) {
      if ($("versions").dataset.family!==family) {
        $("versions").dataset.family=family;
        $("versions").replaceChildren(...Object.entries(PuzzleForms.forms[family]).map(([id,[title]])=>{
          const b=document.createElement("button");
          b.dataset.val=id;
          b.append(title);
          return b;
        }));
      }
      mark("versions",form);
      $("formHint").textContent=physical()[1];
    }
    const state=PuzzleOptions.editor(engine,level,size,$("seed").valueAsNumber,values,expert && !isTransfer());
    state.params=gaps.fill(family,state.params);
    $("expert").hidden=!expert || isTransfer();
    $("seedField").hidden=!expert;
    controls($("fields"),state.generation.filter(([key])=>key!=="mode"),state);
    controls($("printFields"),engine.printFields,state);
    showFit();
    const p=state.params;
    $("rangeNote").textContent=!state.options.minimum?"":
      "Only verified move counts are shown. Narrow filters can give different levels the same score.";
    const fixed=p.profile==="Research 57" || p.board==="Turn the Tide" || p.assembly==="False Twin";
    $("seed").disabled=$("shuffle").disabled=fixed || (family==="relay" && (p.rank>0 || state.options.rank?.length===1));
    $("levelLabel").hidden=$("level").hidden=fixed || family==="comb" || isTransfer() || p.assembly==="Custom box" ||
      family==="quilt" && p.target!=="By difficulty";
    if (family==="snake") snakePlay.levels(level);
    $("algorithmNote").textContent=legacy?"Original printable kit. Reset the design to generate a new board.":
      fixed?"This reference fixes the layout. Choose another design to vary difficulty and seed.":
      p.mode==="Moving dot"?"Each pair turn or swap with the dot counts as one move. Match the entire goal pattern.":
      form==="corners"?"One square stays empty. Choose a board and the number of tiles that fit around the gap.":
      p.profile==="Nested"?"Nested tracks need at least two intervals per disc plus one. The walkthrough supports up to 4,096 radial runs.":
      p.kit==="Generated"?"Use 4–7 cells per side and 4–11 sliders plus the key. The solution starts from the pictured packing.":
      p.assembly==="Custom box"?"Choose the number of cells along each axis and 2–12 pieces. Custom pieces can differ in shape.":notes[family]||engine.page?.note;
  }
  // Bring the chosen puzzle into the list's window without moving the page.
  function showChosen() {
    const list=$("families"), box=list.getBoundingClientRect();
    const button=list.querySelector('[data-val="'+family+'"]');
    if (!button) return;
    const chosen=button.getBoundingClientRect();
    if (chosen.top<box.top+8) list.scrollTop-=box.top+8-chosen.top;
    else if (chosen.bottom>box.bottom-8) list.scrollTop+=chosen.bottom-box.bottom+8;
  }
  // Show the model when the choice was made further down the page.
  function showPreview() {
    const top=$("preview").getBoundingClientRect().top;
    if (top>=0 && top<innerHeight*.65) return;
    $("preview").scrollIntoView();
  }
  // Keep the address on the chosen puzzle, so a reload or bookmark returns to it.
  function address(name) {
    if (retired.has(family)) return;
    try { history.replaceState(null,"","#"+name); } catch {}
  }
  function refresh() {
    mark("families",family); showChosen(); mark("level",level);
    const custom=read("printFields").pitch!==currentEngine().defaults(level,size).pitch;
    mark("size",autoSize?"auto":custom?"custom":size);
    mark("mode",expert?"expert":"basic"); mark("views",view);
    mark("extras",view);
  }
  // Nothing under a failure message can be reached with the keyboard.
  function coverPreview(covered) {
    for (const part of [document.querySelector(".viewbar"),$("scene"),$("viewTools")]) part.inert=covered;
  }
  function busy(value) {
    for (const id of ["download","pdf","copy","save","guideFile","printGuide","parts","format"]) $(id).disabled=value;
    $("wait").hidden=!value;
    coverPreview(false);
    $("wait").textContent="Building your puzzle…";
  }
  function schedule(delay=180,seedChanged=false) {
    player.stop();
    $("walk").hidden=true;
    clearTimeout(timer); PuzzleBuild.stop(); refresh(); busy(true); $("error").hidden=true;
    $("recover").hidden=true;
    timer=setTimeout(function build() {
      try {
        if (seedChanged && expert) fields(preserve());
        const input=params(), seed=isTransfer()?42:$("seed").valueAsNumber, label=$("labelChoice").value;
        const wait=PuzzleBuild.find(family,level,size,seed,input);
        if (wait) { wait.then(build); return; }
        const r=autoSize?PrintFit.choose(family,level,seed,input,label,form,legacy):
          generate(family,level,size,seed,input,label,form,legacy);
        size=r.recipe.size;
        const pitch=$("printFields").querySelector('[name=pitch]');
        if (pitch) pitch.value=r.recipe.params.pitch;
        // Let the page breathe before the heavier views of a rig.
        if (engines[family].page) timer=setTimeout(()=>show(r)); else show(r);
      }
      catch (e) {
        $("error").textContent=e.message; $("error").hidden=false;
        const engine=currentEngine();
        if (expert && (engine===engines.sliders || (engine===engines.dials && params().profile==="Generated"))) {
          const b=$("recover");
          b.hidden=false; b.disabled=false; b.textContent="Find a nearby working setup";
          b.onclick=()=>{
            const fix=PuzzleOptions.suggest(engine,level,size,$("seed").valueAsNumber,params());
            b.disabled=!fix;
            b.textContent=fix?"Use "+fix.label:"No match. Try a new seed.";
            if (fix) b.onclick=()=>{fields(fix.params);schedule(20);};
          };
        }
        $("wait").textContent=e.message;
        coverPreview(true);
        $("stats").replaceChildren();
        document.querySelector(".instructions").hidden=true;
      }
    },delay);
  }
  function preset() { gaps.own=false; fields(); schedule(30); }
  group("families",id=>{
    legacy=false;
    family=id; toggleRule="Restricted"; dotMode="Moving dot"; form=Object.keys(PuzzleForms.forms[id]||{})[0];
    view="start"; resetView(); preset(); address(id);
  });
  $("families").addEventListener("click",event=>{if (event.target.closest("button")) showPreview();});
  group("versions",id=>{
    const shared=form!=="corners" && id!=="corners"?params():read("printFields");
    form=id;
    view="start"; viewer.reset(); fields(shared);schedule(30); address(id);
  });
  group("ruleChoice",v=>{
    toggleRule=v;mark("ruleChoice",v);schedule(30);
  });
  group("dotChoice",v=>{
    dotMode=v;
    const {board}=params();
    view="start"; viewer.reset();
    fields({...read("printFields"),...(board && board!=="Turn the Tide"?{board}:{})});
    schedule(30);
  });
  group("level",v=>{
    level=Number(v);
    const print=read("printFields");
    if (family==="blackout" && expert) {
      const {side,count}=read("fields");
      Object.assign(print,{side,count});
    }
    if (family==="quilt" && expert) Object.assign(print,read("fields"));
    fields(print);schedule(30);
  });
  $("pieceCount").onclick=()=>{
    expert=true;
    fields({...params(),assembly:"Custom box"});
    schedule(30); $("fields").querySelector('[name="count"]').focus();
  };
  group("size",v=>{
    const prev=params(); delete prev.pitch;
    autoSize=v==="auto"; size=autoSize?1:Number(v); fields(prev); schedule(30);
  });
  group("mode",v=>{expert=v==="expert";fields(read("printFields"));schedule(30);});
  $("resetGeneration").onclick=()=>{fields(read("printFields"));schedule(30);};
  $("fitTest").onchange=()=>{
    if ($("fitTest").value==="own") return;
    gaps.choose($("fitTest").value); fields(params()); schedule(30);
  };
  $("printReset").onclick=()=>{gaps.own=false;autoSize=true;size=1;$("labelChoice").value="name";fields(read("fields"));schedule(30);};
  $("labelChoice").onchange=()=>{
    if (view==="label" && $("labelChoice").value==="none") {view="start";resetView();}
    schedule(30);
  };
  function changeView(v) {
    view=v;
    refresh(); resetView();
    if (view==="reassemble" && family==="dials") viewer.pitch=.27;
    if (view==="try" && family==="dials") { viewer.yaw=0; viewer.pitch=1.25; }
    if (view==="label" || family==="blackout" && view==="win") viewer.top();
    render();
  }
  group("views",changeView);
  group("extras",changeView);
  function changeSeed(delay) {
    const input=$("seed");
    if (!Number.isFinite(input.valueAsNumber)) {
      clearTimeout(timer); busy(true); $("wait").textContent="Enter a seed from 0 to 999999.";
      return;
    }
    const seed=Math.min(999999,Math.max(0,Math.round(input.valueAsNumber)));
    if (seed!==input.valueAsNumber) input.value=seed;
    schedule(delay,true);
  }
  $("seed").oninput=()=>changeSeed(220);
  $("seed").onblur=()=>{
    if (!$("seed").value) { $("seed").value=result?.recipe.seed??42;changeSeed(20); }
  };
  $("shuffle").onclick=()=>{
    const fresh=Math.floor(Math.random()*1000000);
    $("seed").value=currentEngine().nextSeed?.({...currentEngine().defaults(level,size),...params()},
      $("seed").valueAsNumber,fresh,level)??fresh;
    changeSeed(20);
  };
  $("defaults").onclick=()=>{legacy=false;toggleRule="Restricted";dotMode="Moving dot";level=1;size=1;autoSize=true;$("seed").value=42;$("labelChoice").value="name";preset();};
  $("skip").onclick=()=>{$("scene").focus({preventScroll:true});$("preview").scrollIntoView();};
  $("top").onclick=()=>viewer.top();
  $("resetView").onclick=resetView;
  $("plus").onclick=()=>viewer.zoom(1.22);
  $("minus").onclick=()=>viewer.zoom(1/1.22);

  function exploded(p,i) {
    const q=G.assemble(p), span=Math.max(...result.parts[0].size);
    const discs=result.layout.tracks?.length;
    const shift=engines[family].page?PuzzleRigPlay.explode(result,p,span):family==="dials"?[0,0,(p.name==="Pin"?(result.layout.branched?0:discs+2):p.name==="Pin cap"?discs+2:p.name==="Cap"?discs+1:p.name==="Spindle"?0:discs-i)*span*.21]:
      [p.center[0]*.25,p.center[1]*.25,i===0?0:span*.17];
    return {...q,v:q.v.map(a=>a.map((x,d)=>x+shift[d]))};
  }
  let fitAnimation;
  function checkFit() {
    const {index,center}=result.checker, lid=result.parts[index];
    const board=result.walkthrough.at(-1).parts.map(p=>G.assemble(p));
    const height=Math.max(...board.map(p=>p.size[2]))+6;
    const raised=z=>G.assemble({...lid,center:[center[0],center[1],center[2]+z]});
    const frame=PuzzleViewer.measure([...board,raised(height)].flatMap(p=>p.v));
    const start=performance.now(), still=matchMedia("(prefers-reduced-motion: reduce)").matches;
    function lower(now) {
      const t=still?1:Math.min(1,(now-start)/1300);
      viewer.set([...board,raised(height*(1-t*t*(3-2*t)))],frame);
      if (t<1) fitAnimation=requestAnimationFrame(lower);
    }
    lower(start);
  }
  // Solution choices belong to playback. Never change the player's kit,
  // challenge sheet or saved recipe when comparing different turn orders.
  const pairChoice=$("pegPair"), orderChoice=$("pegOrder");
  let pairs=[];
  function fillOrders() {
    const pair=pairs[pairChoice.selectedIndex];
    orderChoice.replaceChildren(...pair.orders.map(order=>new Option(order.label)));
  }
  function setHandoffs(r) {
    pairs=isTransfer()?engines.toggles.handoffs(r):[];
    $("handoffs").open=false;
    if (!pairs.length) return;
    pairChoice.replaceChildren(...pairs.map(pair=>new Option(pair.label)));
    const matches=order=>order.path.every((v,i)=>r.path[i]===v);
    pairChoice.selectedIndex=pairs.findIndex(pair=>pair.orders.some(matches));
    fillOrders();
    orderChoice.selectedIndex=pairs[pairChoice.selectedIndex].orders.findIndex(matches);
  }
  function startOrder() {
    const order=pairs[pairChoice.selectedIndex].orders[orderChoice.selectedIndex];
    const preview=engines.toggles.previewOrder(result,order);
    $("answer").textContent=preview.solution;
    playSolution(preview);
  }
  function playSolution(r) {
    player.start(isTransfer() && !$("showBars").checked?engines.toggles.byEye(r):r);
  }
  $("showBars").onchange=()=>{
    if (pairs.length) startOrder();
    else playSolution(result);
  };
  pairChoice.onchange=()=>{
    const order=orderChoice.selectedIndex;
    fillOrders();
    orderChoice.selectedIndex=order;
    startOrder();
    player.seek(3);
  };
  orderChoice.onchange=startOrder;
  $("playOrder").onclick=()=>{player.seek(0);$("play").click();};
  function render() {
    if (!result) return;
    cancelAnimationFrame(fitAnimation);
    player.stop();
    const frame=view==="win"?result.walkthrough.at(-1):result.walkthrough[0];
    $("walkControls").hidden=view!=="solve" && view!=="reassemble";
    $("handoffs").hidden=view!=="solve" || !pairs.length;
    $("barDemo").hidden=view!=="solve" || !isTransfer();
    $("lightCheck").hidden=true;
    const playingTurns=turnPlay.render(result,view);
    const playingQuilt=quiltPlay.render(result,view);
    const playingDials=dialPlay.render(result,view);
    const playingRig=rigPlay.render(result,view);
    if (tiltPlay.render(result,view) || playingTurns || playingQuilt || playingDials || playingRig) return;
    if (view==="reassemble") {
      player.start(family==="dials"?DialAssembly.reassemble(result):RelayMotion.reassemble(result));
      return;
    }
    if (view==="solve") {
      if (pairs.length) startOrder();
      else playSolution(result);
      return;
    }
    const descriptions={start:result.startText,win:result.winText,
      fit:"The tall key passes through the opening and the lid rests flat.",

      label:family==="relay"?"Match the frame cuts to this token. The dot marks the starting pocket. The gap faces inward.":
        "Underside of the "+(result.recipe.engraving?.part||"base")+". Gold highlights the 0.6 mm recesses in this preview.",
      plate:"Print the selected parts at 100% in millimeters. The flat faces rest on the bed.",
      exploded:"The pieces are spaced apart for inspection. Choose Start state for setup."};
    $("instruction").textContent=descriptions[view];
    if (view==="fit") { checkFit(); return; }
    const meshes=view==="plate"?selection():
      view==="label"?[G.assemble({...result.parts[result.labelIndex],center:[0,0,0],invert:true})]:
      view==="exploded" && family==="snake"?engines.snake.exploded(result):
      view==="exploded"?(family==="blocks" || family==="relay"?explodeAssembly(result):
        family==="blackout"?result.walkthrough.at(-1).parts.map(exploded):result.parts.map(exploded)):
      (isTransfer()?frame.parts.slice(0,7):frame.parts).map(p=>G.assemble(p));
    viewer.set(meshes);
  }
  function displaySize(size) { return size.map(x=>Number(x.toFixed(2))).join(" × "); }
  function selection() {
    const key=$("parts").value;
    if (key==="play") return G.plate(result.parts.slice(0,7));
    if (key==="bars") return G.plate(result.parts.slice(7));
    if (["red","blue"].includes(key)) return G.plate(result.parts.filter(p=>p.name.endsWith(key)));
    return key==="-1"?result.plate:[result.parts[Number(key)]];
  }
  function exportInfo() {
    const set=selection(), whole=set.length>1;
    const s=$("parts").value==="-1"?result.extent:whole?G.bounds(set.flatMap(p=>p.v)).size:set[0].size;
    $("dimensions").textContent=displaySize(s)+" mm";
    $("download").querySelector("span").textContent="Download "+$("format").value;
    const largest=set.reduce((a,b)=>Math.max(...a.size.slice(0,2))>=Math.max(...b.size.slice(0,2))?a:b);
    const oversize=Math.max(...s.slice(0,2))>PrintFit.bed;
    $("exportNote").classList.toggle("warning",oversize);
    $("exportNote").textContent=!oversize?(whole?"Plate fits within 220 × 220 mm. Allow space for your brim.":"One part, flat on the bed."):
      !whole?"Over 220 mm. Reduce print size or check your bed.":
      Math.max(...largest.size.slice(0,2))>PrintFit.bed?largest.name+" needs "+displaySize(largest.size.slice(0,2))+" mm. Reduce print size or use a larger bed.":
      "Over 220 mm as laid out. Select individual parts or split the plate in your slicer.";
    const {note,short}=fitMessage(result.recipe.params);
    if (short && !retired.has(family)) {
      $("exportNote").classList.add("warning");
      $("exportNote").append(" "+note);
    }
  }
  $("parts").onchange=()=>{changeView("plate");exportInfo();};
  $("format").onchange=exportInfo;
  function kit(r) {
    const p=r.recipe.params;
    const ferry=family==="ferry";
    const hardware=[$("presetInfo").textContent,p.kit && form!=="corners"?p.kit:null,
      form==="posts"?p.mode:null,
      p.pitch?p.pitch+" mm pitch":null,isTransfer()?"7 parts":r.parts.length+" parts"].filter(Boolean).join(" · ");
    const shared=isTransfer() || r.reusable || form==="posts" ||
      (ferry && (form==="corners"?p.side===6 && p.count===20:p.kit!=="Generated"));
    const {page}=engines[family];
    const challenge=page?page.kit(r):isTransfer()?"The tray and six tiles play all three rules. Check by eye or use the optional bars.":
      family==="quilt"?"Keep the kit and print a new goal sheet. Changing the column count needs a different tray.":
      family==="blackout"?"Each new pattern needs its matching tray and plates. Keep the set together.":
      shared?"Print once. With this kit, a new seed or difficulty only changes the challenge sheet.":
      family==="roll"?"New bridges need a new track. Keep the die if its edge length stays the same.":
      family==="tilt"?"New mazes need a new tray. Keep the pucks at the same lane width and clearance.":
      family==="loop"?"New tracks need a new board. Reuse the six knobs at the same cell width and clearance.":
      family==="snake"?r.kitNote:
      family==="comb"?"Reuse the tray. A new pattern needs all nine matching tiles.":
      family==="dials"?(r.layout.branched?"Nobody has test-printed this design yet. ":"")+"New tracks need new discs. Keep the spindle and cap for the same stack.":
      family==="relay"?"New openings need a matching frame. Keep the ring at the same size.":
      "Match the parts to this design before reusing a kit.";
    return {hardware,challenge,shared};
  }
  function show(r) {
    result=r;
    $("sizeNote").textContent=autoSize?"Auto selected "+(size?"Medium":"Small")+" for a 220 × 220 mm bed. Larger kits may need several print jobs.":
      "Print dimensions affect fit and leave the solution unchanged.";
    const l=r.layout;
    $("pieceCount").hidden=family!=="blocks";
    $("presetInfo").textContent=engines[family].page?engines[family].page.info(r):family==="comb"?"3 × 3 · 9 tiles · 2 complete fits":
      family==="blackout"?r.recipe.params.side+" × "+r.recipe.params.side+" · tray + "+(r.parts.length-1)+" plates":
      family==="roll"?(l.generated?new Set(l.edges.flat()).size+" squares · "+l.edges.length+" bridges":"19 squares · 3 paths"):
      family==="tilt"?"4 mazes · 4 pucks":
      family==="quilt"?l.rows+" × "+l.cols+" · "+(l.sweeps==="Single"?"Single lines":"One line or two neighbors"):
      family==="loop"?"6 knobs · 2 flags · "+(r.recipe.params.bridges===1?"1 bridge":"2 bridges"):
      isTransfer()?"Turn all six pegs away":
      family==="blocks"?l.pieces.length+" pieces · "+(l.box||[4,4,2]).join(" × "):
      family==="relay"?l.model.rails+" rails · "+l.model.sectors+" sectors · "+l.route.length+" crossings":
      family==="dials"?l.tracks.length+" discs · "+l.tracks[0].levels.at(-1)+" intervals":
      family==="sliders"?l.side+" × "+l.side+" · "+l.bars.length+" bars":
      family==="breakwater"?l.n+" × "+l.n+" · "+((l.n*l.n-1)/2)+" dominoes":
      family==="snake"?r.info:
      (l.side||5)+" × "+(l.side||5)+" · "+l.packing.length+(form==="corners"?" tiles · 1 gap":" sliders + key");
    const {engraving}=r.recipe;
    document.querySelector('[data-val="fit"]').hidden=!r.checker;
    $("sizeLabel").hidden=$("size").hidden=$("sizeNote").hidden=!!engines[family].page && !PuzzleRigPlay.sized(family);
    document.querySelector('[data-val="reassemble"]').hidden=family!=="relay" && family!=="dials";
    document.querySelector('[data-val="label"]').textContent=family==="relay"?"Reset map":"Label";
    if (engraving) {
      PuzzleViewer.highlight(r.parts[r.labelIndex],([,,z])=>z===engraving.depth);
    }
    if (family==="roll") {
      const [track,die]=r.parts;
      PuzzleViewer.highlight(track,([,,z])=>z===track.size[2],"#26bdb8");
      if (l.generated) PuzzleViewer.highlight(track,([,,z])=>Math.abs(z-4.35)<.001,"#101436",true);
      PuzzleViewer.highlight(die,point=>point.every(x=>x>0 && x<die.size[0]),"#111936",true);
    }
    if (family==="tilt") {
      const tray=r.parts[0];
      PuzzleViewer.highlight(tray,([,,z])=>z===tray.size[2],"#26bdb8");
      PuzzleViewer.highlight(tray,([,,z])=>Math.abs(z-2.3)<.001,"#ffda63",true);
    }
    if (family==="quilt") {
      const tray=r.parts[0];
      PuzzleViewer.highlight(tray,([x,y,z])=>Math.abs(x-tray.size[0]/2)<=5.01 &&
        y>=tray.size[1]-2.01 && z>=QuiltMesh.floor,"#fff2ac");
    }
    if (family==="loop") {
      const [board,...knobs]=r.parts;
      const height=z=>([,,h])=>Math.abs(z-h)<.001;
      PuzzleViewer.highlight(board,([,,z])=>z>=LoopMesh.track-.001,"#23d4cd",true);
      PuzzleViewer.highlight(board,height(LoopMesh.bridge),"#e0ffff",true);
      PuzzleViewer.highlight(board,height(LoopMesh.dot),"#fffbe0",true);
      PuzzleViewer.highlight(board,height(LoopMesh.flag),"#ff4828",true);
      for (const p of knobs) {
        PuzzleViewer.highlight(p,height(LoopMesh.track-LoopMesh.floor),"#23d4cd",true);
        PuzzleViewer.highlight(p,([,,z])=>z>=LoopMesh.grip-.8,"#ffbf31",true);
      }
    }
    document.querySelector('[data-val="label"]').hidden=r.labelIndex===undefined;
    const score=r.difficulty;
    $("scoreNote").textContent=family==="comb"?"18 lifts and placements · 4 off the tray":
      family==="blackout"?l.ways+" of "+r.secondary[0]+" alignments "+(l.ways===1?"wins":"win"):
      isTransfer()?"6 turns · "+l.count+" shortest orders":
      family==="blocks" && score?score.value+" possible first split"+(score.value===1?"":"s")+" · "+r.planCount+" best plan"+(r.planCount===1?"":"s"):
      score?"Minimum · "+score.value+" "+(score.value===1?score.unit.replace(/s$/,""):score.unit):"";
    if (r.scoreNote) $("scoreNote").textContent=r.scoreNote;
    if (r.difficultyNote && expert) $("rangeNote").textContent=r.difficultyNote;
    const info=kit(r);
    $("shuffle").textContent=info.shared?"New challenge":"New puzzle";
    $("labelChoice").options[1].textContent=info.shared?"Add print settings":"Add seed & settings";
    const kits=document.createElement("a");
    kits.href="https://github.com/corykacal/All-Potential-Puzzles/blob/main/guides/kits.md";
    kits.textContent="Kit guide";
    $("kitNote").replaceChildren((legacy?"Original kit. Reset for a new board. ":"")+info.challenge+" ",kits);
    const name=engines[family].title;
    $("caption").dataset.icon=form||family;
    $("caption").textContent=name+"  ·  "+(family==="breakwater"?dotMode:physical()?.[0]||subtitle(family));
    const instructions=document.querySelector(".instructions");
    instructions.hidden=false;
    instructions.dataset.tray=["posts","gate"].includes(form)?"notched":"plain";
    $("playTitle").textContent="How to play "+name;
    const p=r.recipe.params;
    const variant=family==="breakwater"?[p.mode,p.mode==="Fixed dot"?p.rule:""].filter(Boolean).join(" · "):
      isTransfer()?p.rule:physical()?.[0];
    const reference=isTransfer()?"":p.rank?"Rank "+p.rank:"Seed "+r.recipe.seed;
    $("playMeta").textContent=["All Potential Puzzles",variant,reference,$("presetInfo").textContent].filter(Boolean).join(" · ");
    $("rules").replaceChildren(...playSteps(r).map(line=>{
      const item=document.createElement("li");
      item.textContent=line;
      return item;
    }));
    $("fullRules").textContent=r.rules;
    $("fullRules").parentElement.open=false;
    $("print").textContent=r.print+(family==="relay"?" "+r.startText:"");
    $("spoiler").open=false; $("answer").textContent=r.solution;
    setHandoffs(r);
    $("diagrams").replaceChildren();
    PuzzleDiagrams(r,$("diagrams"));
    if (!$("diagrams").childElementCount) playPictures(r,$("diagrams"));
    $("parts").replaceChildren();
    if (isTransfer()) {
      $("parts").add(new Option("Tray + 6 tiles · 7 parts","play"));
      $("parts").add(new Option("Optional bars · 4 parts","bars"));
    }
    $("parts").add(new Option("Full plate · "+r.parts.length+" parts","-1"));
    if (family==="snake") for (const c of ["red","blue"]) $("parts").add(new Option((c==="red"?"Red cubes":"Blue cubes")+" · "+r.parts.filter(p=>p.name.endsWith(c)).length+" parts",c));
    r.parts.forEach((p,i)=>$("parts").add(new Option(p.name,i)));
    $("stats").replaceChildren();
    const assembled=isTransfer()?r.parts.slice(0,7):family==="blocks"?r.parts:r.walkthrough.at(family==="blackout"?-1:0).parts;
    const box=G.bounds(assembled.flatMap(p=>G.assemble(p).v)).size;
    for (const [value,label] of [r.metric,r.secondary,[isTransfer()?assembled.length:r.parts.length,isTransfer()?"parts to play":"printable parts"],
      [displaySize(box.slice(0,2)),"assembled (mm)"]]) {
      const d=document.createElement("div"), a=document.createElement("strong"), b=document.createElement("span");
      a.textContent=value; b.textContent=label; d.append(a,b); $("stats").append(d);
    }
    $("error").hidden=true; refresh(); render(); $("walk").hidden=false; exportInfo(); busy(false);
  }
  function save(data,type,suffix) {
    const url=URL.createObjectURL(new Blob([data],{type}));
    const a=document.createElement("a");
    const key=result.recipe.params.rank?"rank-"+result.recipe.params.rank:result.recipe.seed;
    a.href=url; a.download=family+"-"+(form?form+"-":"")+key+suffix;
    document.body.append(a); a.click(); a.remove();
    setTimeout(()=>URL.revokeObjectURL(url),30000);
  }
  $("pdf").onclick=async()=>{
    const r=result;
    try {
      playPictures.finish();
      const bytes=await challengePDF(r,{...kit(r),diagrams:$("diagrams")});
      const suffix=isTransfer()?r.recipe.params.rule.toLowerCase():["easy","medium","hard","expert"][r.recipe.level];
      if (r===result) save(bytes,"application/pdf","-"+(family==="comb"?"":suffix+"-")+"challenge.pdf");
    } catch (e) {toast("Could not make this PDF. Use Print how to play instead. "+e.message);}
  };
  $("download").onclick=()=>{
    const set=selection(), key=$("parts").value;
    const name=key==="-1"?"plate":set.length>1?key:set[0].name.replaceAll(" ","-");
    try {
      if ($("format").value==="STL") save(G.stl(set),"model/stl","-"+name+"-mm.stl");
      else save(puzzle3mf(set),"model/3mf","-"+name+".3mf");
    } catch (e) {toast(e.message);}
  };
  $("save").onclick=()=>save(JSON.stringify(result.recipe,null,2)+"\n","application/json",".json");
  $("printGuide").onclick=()=>window.print();
  $("guideFile").onclick=()=>{
    const r=result;
    const selector=isTransfer()?r.recipe.params.rule:r.recipe.params.rank?"Rank "+r.recipe.params.rank:"Seed "+r.recipe.seed;
    const text=[engines[family].title+(physical()?" · "+physical()[0]:"")+" · "+selector,
      "Start\n"+r.startText,playSteps(r).map((s,i)=>(i+1)+". "+s).join("\n"),"Win\n"+r.winText,
      (r.diagrams||[]).map((s,i)=>(i?"Goal":"Start")+"\n"+s).join("\n\n"),r.print,
      r.parts.map(p=>p.name+" · "+displaySize(p.size)+" mm").join("\n"),
      "Print at 100% in millimeters. Physical fit untested."].join("\n\n");
    save(text,"text/plain;charset=utf-8","-guide.txt");
  };
  function restore({version,family:id,level:l,size:s,seed,params:p,layout,mark="none",form:versionId}) {
    if (!p || typeof p!=="object" || Array.isArray(p) || typeof id!=="string" ||
        !(version===1 || (version===2 && engines[id]?.legacy)) ||
        ![l,s,seed].every(Number.isInteger)) throw Error("Choose a supported Workshop recipe.");
    // Version 1 predates the corner-to-corner design. Its Ferry recipes use P.
    const selected=versionName(versionId)||(id==="ferry"?"grips":id==="breakwater"?"posts":undefined);
    const original=version===1 && !!engines[id]?.legacy;
    const r=generate(id,l,s,seed,p,mark,selected,original);
    if (layout && JSON.stringify(layout)!==JSON.stringify(r.layout))
      throw Error("The recipe layout differs from this generator version.");
    clearTimeout(timer);
    family=id;level=l;size=s;autoSize=false;$("seed").value=seed;$("labelChoice").value=mark;
    form=selected; legacy=original;
    if (isTransfer()) toggleRule=p.rule;
    if (family==="breakwater") dotMode=r.recipe.params.mode;
    const e=currentEngine(), defaults=e.defaults(l,s);
    expert=(e.generationFields||e.fields).some(([k])=>k in p && p[k]!==defaults[k]);
    gaps.opened(id,r.recipe.params);
    const fitted=gaps.fit(id,r.recipe.params).settings;
    $("printSettings").open=e.printFields.some(([k])=>k in p && p[k]!==defaults[k] && p[k]!==fitted[k]);
    if (family==="snake") {snakePlay.restore(r.recipe.params);expert=false;}
    view="start";
    fields(p); resetView(); show(r);
  }
  $("load").onclick=()=>$("recipe").click();
  $("recipe").onchange=async()=>{
    try {
      const file=$("recipe").files[0];
      if (!file) return;
      if (file.size>100000) throw Error("Choose a workshop recipe under 100 KB.");
      const recipe=JSON.parse(await file.text());
      busy(true); await PuzzleBuild.recipe(recipe); busy(false);
      restore(recipe);toast("Recipe opened");
    } catch (e) {toast(e.message);}
    finally { $("recipe").value=""; }
  };
  $("copy").onclick=async()=>{
    const {version,family,level,size,seed,params,mark}=result.recipe;
    const link=location.href.split("#")[0]+"#"+encodeURIComponent(JSON.stringify({version,family,level,size,seed,params,mark,form}));
    try { await navigator.clipboard.writeText(link); toast("Puzzle link copied"); }
    catch { window.prompt("Copy this puzzle link",link); }
  };
  function openLink() {
    if (location.hash) {
      const name=versionName(location.hash.slice(1));
      const id=Object.keys(PuzzleForms.forms).find(key=>Object.hasOwn(PuzzleForms.forms[key],name))||
        (name==="interlocks-expert" || name==="interlocks-10"?"blocks":name);
      if (retired.has(id)) {
        toast(engines[id].title+" is no longer in the Workshop. Here is Relay instead.");
        family="relay"; form=undefined; legacy=false; level=1; size=1; autoSize=true; view="start"; expert=false;
        $("seed").value=42; $("labelChoice").value="name";
        resetView(); address("relay"); preset();
        return;
      }
      if (Object.hasOwn(engines,id)) {
        legacy=false;
        family=id; toggleRule="Restricted";dotMode="Moving dot";level=name.startsWith("interlocks-")?3:1; size=1; autoSize=true; view="start"; expert=false;
        const choices=PuzzleForms.forms[id]||{};
        form=Object.hasOwn(choices,name)?name:Object.keys(choices)[0];
        $("seed").value=42;$("labelChoice").value="name";
        resetView();
        if (name==="interlocks-10") {gaps.own=false;expert=true;fields({assembly:"Custom box",count:10});schedule(30);}
        else preset();
        return;
      }
      try {
        const recipe=JSON.parse(decodeURIComponent(location.hash.slice(1))), wait=PuzzleBuild.recipe(recipe);
        if (wait) { busy(true); wait.then(openLink); return; }
        restore(recipe);return;
      }
      catch {toast("Could not open this link. Showing the current settings.");}
    }
    preset();
  }
  window.addEventListener("hashchange",openLink);
  openLink();
})();
