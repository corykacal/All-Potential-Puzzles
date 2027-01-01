/* All Potential Puzzles · MIT. Nothing leaves the browser during generation. */
(() => {
  "use strict";
  const {engines,generate}=PuzzleLab, G=PuzzleGeometry;
  const $=id=>document.getElementById(id);
  const viewer=new PuzzleViewer($("scene"));
  const player=new SolutionPlayer(viewer);
  const icons={
    ferry:'<path fill="#598db2" d="M2 2h14v14H2zM28 2h6v23h-6z"/><path fill="#289586" d="M2 18h14v7H9v9H2zM19 27h15v7H19z"/><path fill="#eca636" d="M18 2h8v23h-8z"/>',
    sliders:'<rect fill="#548eb2" x="2" y="2" width="20" height="9" rx="2"/><rect fill="#25988b" x="25" y="2" width="9" height="21" rx="2"/><rect fill="#e99d33" x="2" y="14" width="20" height="9" rx="2"/><rect fill="#d77150" x="13" y="26" width="21" height="8" rx="2"/>',
    dials:'<circle cx="18" cy="18" r="16" fill="#297f78"/><path d="M18 18V7a11 11 0 1 0 11 11h6" fill="none" stroke="#fff" stroke-width="2.5"/><circle cx="18" cy="18" r="5" fill="#fbba51"/>',
    breakwater:'<g fill="#478895">'+[5,18,31].flatMap(x=>[5,18,31].map(y=>'<circle cx="'+x+'" cy="'+y+'" r="3.6"/>')).join("")+'</g><circle cx="18" cy="18" r="7" fill="#eaa541"/>',
    blocks:'<path d="M18 1 34 9 18 17 2 9Z" fill="#eeae45"/><path d="M2 11 17 19V35L2 27Z" fill="#299d8c"/><path d="M19 19 34 11V27L19 35Z" fill="#5585ae"/><path stroke="white" stroke-width="2" d="m10 5 16 9v9l-8 4-8-4v8"/>'
  };
  let family="ferry", level=1, size=1, expert=false, view="start", result;
  let timer, toastTimer;
  for (const [id,e] of Object.entries(engines)) {
    const b=document.createElement("button");
    b.dataset.val=id;
    b.innerHTML='<svg viewBox="0 0 36 36" aria-hidden="true">'+icons[id]+'</svg><div><strong>'+e.title+'</strong><span>'+e.subtitle+'</span></div>';
    $("families").append(b);
  }
  function toast(message) {
    clearTimeout(toastTimer); $("toast").textContent=message; $("toast").hidden=false;
    toastTimer=setTimeout(()=>$("toast").hidden=true,3800);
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
    ferry:"Choose Generated to set the board size and slider count, or a research kit to filter starting packings.",
    sliders:"Choose a 4–9 cell board and 3–26 bars. Leave room for the grip bar and a short blocker.",
    dials:"Try 2–6 discs. A crossing is one radial interval shared by every disc.",
    blocks:"Custom box accepts 2–12 pieces. The four-copy designs use identical shapes.",
    breakwater:"Choose a board and target. Protected edges cannot be touched while open."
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
          if (host.id==="fields") fields(preserve(key));
          schedule(35);
        };
      }
      const wrap=input.parentNode;
      if (wrap!==next) host.insertBefore(wrap,next);
      next=wrap.nextElementSibling;
      wrap.className=Array.isArray(from)?"wide":"";
      wrap.firstChild.textContent=key==="maximum" && family==="sliders"?"Maximum slides":label;
      const signature=values.join("|");
      if (signature!==input.dataset.allowed) {
        input.replaceChildren(...values.map(x=>new Option(key==="maximum" && x===0?"No limit":x,x)));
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
  function params() { return {...read("fields"),...read("printFields")}; }
  function preserve(changed) {
    const p=params();
    // A wide-open range stays open when a seed, board or kit changes.
    // Keep narrower filters if the next batch can still satisfy them.
    if (!["minimum","maximum"].includes(changed)) {
      const lo=$("fields").querySelector('[name="minimum"]');
      const hi=$("fields").querySelector('[name="maximum"]');
      if (lo?.selectedIndex===0 && p.minimum>=engines[family].defaults(level,size).minimum) delete p.minimum;
      if (hi && hi.selectedIndex===hi.length-1) delete p.maximum;
    }
    return p;
  }
  function fields(values={}) {
    const engine=engines[family];
    const state=PuzzleOptions.editor(engine,level,size,$("seed").valueAsNumber,values,expert);
    $("expert").hidden=!expert;
    controls($("fields"),state.generation,state);
    controls($("printFields"),engine.printFields,state);
    const p=state.params;
    $("rangeNote").textContent=!state.options.minimum?"":
      family==="breakwater" && parseInt(p.board,10)>7?"Flip limits depend on the board and exits. Some seeds cover a smaller range.":
      "Only verified move counts are shown for these settings.";
    const fixed=p.profile==="Research 57" || p.board==="Turn the Tide" || p.assembly==="False Twin";
    $("seed").disabled=$("shuffle").disabled=fixed;
    for (const b of $("level").children) b.disabled=fixed;
    $("algorithmNote").textContent=fixed?"This reference fixes the layout. Choose another design to vary difficulty and seed.":
      p.profile==="Nested"?"Nested tracks need at least two intervals per disc plus one. The walkthrough supports up to 4,096 radial runs.":
      p.kit==="Generated"?"Use 4–7 cells per side and 4–11 sliders plus the key. The solution starts from the pictured packing.":
      p.assembly==="Custom box"?"Choose the number of cells along each axis and 2–8 pieces. Custom pieces can differ in shape.":notes[family];
  }
  function refresh() {
    mark("families",family); mark("level",level); mark("size",size);
    mark("mode",expert?"expert":"basic"); mark("views",view);
    mark("extras",view);
  }
  function busy(value) {
    for (const id of ["download","copy","save","guideFile","parts","format"]) $(id).disabled=value;
    $("wait").hidden=!value;
    $("wait").textContent="Building your puzzle…";
  }
  function schedule(delay=180,seedChanged=false) {
    player.stop();
    $("walk").hidden=true;
    clearTimeout(timer); refresh(); busy(true); $("error").hidden=true;
    timer=setTimeout(()=>{
      try {
        if (seedChanged && expert) fields(preserve());
        show(generate(family,level,size,$("seed").valueAsNumber,params(),$("labelChoice").value));
      }
      catch (e) {
        $("error").textContent=e.message; $("error").hidden=false;
        $("wait").textContent="Adjust the design settings to generate a model.";
        $("stats").replaceChildren();
        document.querySelector(".instructions").hidden=true;
      }
    },delay);
  }
  function preset() { fields(); schedule(30); }
  group("families",id=>{
    family=id; view="start"; viewer.reset(); preset();
  });
  group("level",v=>{
    level=Number(v);
    const print=read("printFields"); delete print.pitch;
    fields(print);schedule(30);
  });
  $("pieceCount").onclick=()=>{
    expert=true;
    fields({...params(),assembly:"Custom box"});
    schedule(30); $("fields").querySelector('[name="count"]').focus();
  };
  group("size",v=>{
    const prev=params(); delete prev.pitch;
    size=Number(v); fields(prev); schedule(30);
  });
  group("mode",v=>{expert=v==="expert";fields(read("printFields"));schedule(30);});
  $("resetGeneration").onclick=()=>{fields(read("printFields"));schedule(30);};
  $("printReset").onclick=()=>{fields(read("fields"));schedule(30);};
  $("labelChoice").onchange=()=>{
    if (["guide","label"].includes(view) && $("labelChoice").value==="none") {view="start";viewer.reset();}
    schedule(30);
  };
  function changeView(v) {
    view=v;
    refresh(); viewer.reset();
    if (view==="label" || view==="guide") viewer.top();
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
  $("shuffle").onclick=()=>{$("seed").value=Math.floor(Math.random()*1000000);changeSeed(20);};
  $("defaults").onclick=()=>{level=1; size=1; $("seed").value=42; $("labelChoice").value="name";preset();};
  $("top").onclick=()=>viewer.top();
  $("resetView").onclick=()=>viewer.reset();
  $("plus").onclick=()=>viewer.zoom(1.22);
  $("minus").onclick=()=>viewer.zoom(1/1.22);

  function exploded(p,i) {
    const q=G.assemble(p), span=Math.max(...result.parts[0].size);
    const discs=result.layout.tracks?.length;
    const shift=family==="dials"?[0,0,(p.name==="Pin"?discs+2:p.name==="Cap"?discs+1:p.name==="Spindle"?0:discs-i)*span*.21]:
      [p.center[0]*.25,p.center[1]*.25,i===0?0:span*(p.name.includes("puck")?.43:.17)];
    return {...q,v:q.v.map(a=>a.map((x,d)=>x+shift[d]))};
  }
  function render() {
    if (!result) return;
    player.stop();
    const frame=view==="win"?result.walkthrough.at(-1):result.walkthrough[0];
    $("walkControls").hidden=view!=="solve";
    if (view==="solve") {player.start(result);return;}
    const descriptions={start:result.startText,win:result.winText,
      guide:result.setupText+" Gold highlights the recessed marks.",
      label:"Underside of the "+(result.recipe.engraving?.part||"base")+". Gold highlights the 0.6 mm recesses in this preview.",
      plate:"Print the selected parts at 100% in millimeters. The flat faces rest on the bed.",
      exploded:"The pieces are spaced apart for inspection. Choose Start state for setup."};
    $("instruction").textContent=descriptions[view];
    const meshes=view==="plate"?selection():view==="guide"?[G.assemble(result.parts[0])]:
      view==="label"?[G.assemble({...result.parts[result.labelIndex],center:[0,0,0],invert:true})]:
      view==="exploded"?(family==="blocks"?result.plate:result.parts.map(exploded)):
      frame.parts.map(p=>G.assemble(p));
    viewer.set(meshes);
  }
  function displaySize(size) { return size.map(x=>Number(x.toFixed(2))).join(" × "); }
  function selection() {
    const i=Number($("parts").value);
    return i<0?result.plate:[result.parts[i]];
  }
  function exportInfo() {
    const whole=$("parts").value==="-1", s=whole?result.extent:selection()[0].size;
    $("dimensions").textContent=displaySize(s)+" mm";
    $("download").querySelector("span").textContent="Download "+$("format").value;
    const largest=result.parts.reduce((a,b)=>Math.max(...a.size.slice(0,2))>=Math.max(...b.size.slice(0,2))?a:b);
    $("exportNote").textContent=whole?largest.name+" needs "+displaySize(largest.size.slice(0,2))+" mm. Choose individual parts if the plate is too large.":"One part, flat on the bed. Choose Full plate for the whole kit.";
  }
  $("parts").onchange=()=>{changeView("plate");exportInfo();};
  $("format").onchange=exportInfo;
  function show(r) {
    result=r;
    const l=r.layout;
    $("pieceCount").hidden=family!=="blocks";
    $("presetInfo").textContent=family==="blocks"?l.pieces.length+" pieces · "+(l.box||[4,4,2]).join(" × "):
      family==="dials"?l.tracks.length+" discs · "+l.tracks[0].levels.at(-1)+" intervals":
      family==="sliders"?l.side+" × "+l.side+" · "+l.bars.length+" bars":
      family==="breakwater"?l.n+" × "+l.n+" · "+((l.n*l.n-1)/2)+" dominoes":
      (l.side||5)+" × "+(l.side||5)+" · "+l.packing.length+" sliders + key";
    const {guide,engraving}=r.recipe;
    document.querySelector('[data-val="guide"]').hidden=!guide;
    if (engraving) {
      PuzzleViewer.highlight(r.parts[r.labelIndex],([,y,z])=>z===engraving.depth ||
        (guide && (y<guide.back?z===guide.floorZ:guide.panel && Math.abs(z-guide.panel.z)<1e-5)));
    }
    document.querySelector('[data-val="label"]').hidden=r.labelIndex===undefined;
    const name=engines[family].title;
    $("caption").textContent=name+"  ·  3D preview";
    document.querySelector(".instructions").hidden=false;
    $("playTitle").textContent="How to play "+name;
    $("rules").textContent=r.rules; $("print").textContent=r.print;
    $("spoiler").open=false; $("answer").textContent=r.solution;
    $("diagrams").replaceChildren();
    PuzzleDiagrams(r,$("diagrams"));
    $("parts").replaceChildren(new Option("Full plate · "+r.parts.length+" parts","-1"));
    r.parts.forEach((p,i)=>$("parts").add(new Option(p.name,i)));
    $("stats").replaceChildren();
    const box=G.bounds(r.parts.map(p=>G.assemble(p)).flatMap(p=>p.v)).size;
    for (const [value,label] of [r.metric,r.secondary,[r.parts.length,"printable parts"],
      [displaySize(box.slice(0,2)),"assembled (mm)"]]) {
      const d=document.createElement("div"), a=document.createElement("strong"), b=document.createElement("span");
      a.textContent=value; b.textContent=label; d.append(a,b); $("stats").append(d);
    }
    $("error").hidden=true; refresh(); render(); $("walk").hidden=false; exportInfo(); busy(false);
  }
  function save(data,type,suffix) {
    const url=URL.createObjectURL(new Blob([data],{type}));
    const a=document.createElement("a");
    a.href=url; a.download=family+"-"+result.recipe.seed+suffix;
    document.body.append(a); a.click(); a.remove();
    setTimeout(()=>URL.revokeObjectURL(url),30000);
  }
  $("download").onclick=()=>{
    const set=selection(), name=$("parts").value==="-1"?"plate":set[0].name.replaceAll(" ","-");
    try {
      if ($("format").value==="STL") save(G.stl(set),"model/stl","-"+name+"-mm.stl");
      else save(puzzle3mf(set),"model/3mf","-"+name+".3mf");
    } catch (e) {toast(e.message);}
  };
  $("save").onclick=()=>save(JSON.stringify(result.recipe,null,2)+"\n","application/json",".json");
  $("printGuide").onclick=()=>window.print();
  $("guideFile").onclick=()=>{
    const r=result;
    const text=[engines[family].title+" · Seed "+r.recipe.seed,r.rules,
      (r.diagrams||[]).map((s,i)=>(i?"Goal":"Start")+"\n"+s).join("\n\n"),r.print,
      r.parts.map(p=>p.name+" · "+displaySize(p.size)+" mm").join("\n"),
      "Print at 100% in millimeters. Physical fit untested."].join("\n\n");
    save(text,"text/plain;charset=utf-8","-guide.txt");
  };
  function restore({version,family:id,level:l,size:s,seed,params:p,layout,mark="none"}) {
    if (version!==1 || !p || typeof p!=="object" || Array.isArray(p) ||
        typeof id!=="string" || ![l,s,seed].every(Number.isInteger)) throw Error("Choose a version 1 workshop recipe.");
    const r=generate(id,l,s,seed,p,mark);
    if (layout && JSON.stringify(layout)!==JSON.stringify(r.layout))
      throw Error("The recipe layout differs from this generator version.");
    clearTimeout(timer);
    family=id;level=l;size=s;$("seed").value=seed;$("labelChoice").value=mark;
    const defaults=engines[id].defaults(l,s);
    expert=(engines[id].generationFields||engines[id].fields).some(([k])=>k in p && p[k]!==defaults[k]);
    $("printSettings").open=engines[id].printFields.some(([k])=>k in p && p[k]!==defaults[k]);
    view="start";
    fields(p); viewer.reset(); show(r);
  }
  $("load").onclick=()=>$("recipe").click();
  $("recipe").onchange=async()=>{
    try {
      const file=$("recipe").files[0];
      if (!file) return;
      if (file.size>100000) throw Error("Choose a workshop recipe under 100 KB.");
      restore(JSON.parse(await file.text()));toast("Recipe opened");
    } catch (e) {toast(e.message);}
    finally { $("recipe").value=""; }
  };
  $("copy").onclick=async()=>{
    const {version,family,level,size,seed,params,mark}=result.recipe;
    const link=location.href.split("#")[0]+"#"+encodeURIComponent(JSON.stringify({version,family,level,size,seed,params,mark}));
    try { await navigator.clipboard.writeText(link); toast("Puzzle link copied"); }
    catch { window.prompt("Copy this puzzle link",link); }
  };
  function openLink() {
    if (location.hash) {
      try { restore(JSON.parse(decodeURIComponent(location.hash.slice(1))));return; }
      catch {toast("Could not open this link. Showing the current settings.");}
    }
    preset();
  }
  window.addEventListener("hashchange",openLink);
  openLink();
})();
