(() => {
  "use strict";
  const $=id=>document.getElementById(id);
  const K=KitSession, G=PuzzleGeometry;
  const viewer=new PuzzleViewer($("view"));
  const entries=[
    ["facets","Facets","Interlocking solids","Fit four identical pieces into one lattice. Change the joint profile and watch how much material each piece needs.",
      '<path fill="#d78b38" d="M6 13l11-6 11 6v13l-11 6-11-6Z"/><path fill="#329988" d="M20 21l11-6 11 6v13l-11 6-11-6Z"/><path d="m6 13 11 6 11-6M17 19v13m3-11 11 6 11-6M31 27v13"/>'],
    ["aspect","Aspect","Minimum travel","Slide four pieces into the target. Change the cell proportions to discover when a different route becomes shorter.",
      '<rect x="4" y="6" width="40" height="36" rx="4"/><path fill="#f8bd55" d="M9 11h17v8H17v9H9Z"/><rect fill="#329988" x="26" y="24" width="13" height="13" rx="1"/><path d="M9 34h11m-3-3 3 3-3 3"/>'],
    ["dials","Tracks","Two mechanisms","Free a pin through synchronized tracks. Swap discs for sliding cards to play the very same solution in a different form.",
      '<circle cx="24" cy="24" r="19" fill="#91c7b5"/><path d="M24 7v7a10 10 0 0 0 0 20v-6m10-16a16 16 0 0 1-3 26"/><circle fill="#ffc75d" cx="24" cy="23" r="4"/>'],
    ["ghost","Ghost","Hidden constraint","Find a route that both visible pawns can finish and no ghost can follow. The shortest ordinary escape hides the difference.",
      '<path d="M6 13h36M6 25h36M6 37h26"/><g fill="#f9bb50"><circle cx="14" cy="13" r="5"/><circle cx="31" cy="25" r="5"/></g><circle fill="#96cbb5" cx="18" cy="37" r="5"/>'],
    ["channel","Channel","Graph maze","Guide a ball between stations on two levels. Each new graph produces a different stack of printed channels.",
      '<path fill="#96cbb5" d="m4 29 20-10 20 10-20 11Z"/><path fill="#fff9e7" d="M4 18 24 8l20 10-20 11Z"/><path d="m11 18 13-6m-6 10 13-7m-5 10 11-7"/><circle fill="#f2ab43" cx="31" cy="15" r="5"/>']
  ].filter(([id])=>Object.hasOwn(PuzzleLab.engines,id));
  const el=(tag,text)=>{const node=document.createElement(tag); node.textContent=text; return node;};
  const pick=(node,value)=>{for(const btn of node.querySelectorAll("button"))
    btn.setAttribute("aria-pressed",String((btn.dataset.id||btn.dataset.mode)===value));};
  const currentBed=()=>Number($("bed").value);
  const twins=[["oneRing",[6]],["twoRings",[3,3]]];
  const twinInput=sizes=>({...K.initial("channel"),params:{ball:"6",objective:"Every row"},graph:RingGraph(sizes)});
  const twinGraphs=twins.map(([,sizes])=>JSON.stringify(RingGraph(sizes).edges));
  let ringIndex=-1;
  let spec, result, plates=[], mode="built", canExport=false;
  const settings=new Map();
  const family=id=>id==="cards"?"dials":id;
  const fields=()=>K.engine(spec.family).fields;
  for (const [id,name,tag,,icon] of entries) {
    const btn=document.createElement("button");
    btn.dataset.id=id;
    // Only static illustrations from the table above are inserted as markup.
    btn.innerHTML='<svg aria-hidden="true" viewBox="0 0 48 48" fill="none" stroke="#173c38" stroke-width="2" stroke-linecap="round" stroke-linejoin="round">'+icon+'</svg>';
    const caption=el("span",name);
    caption.append(el("em",tag)); btn.append(caption);
    btn.onclick=()=>{
      if (result && family(result.recipe.family)===id) return;
      change(settings.get(id)||K.initial(id));
    };
    $("families").append(btn);
  }
  for(const b of K.beds) $("bed").add(new Option(b+" × "+b+" mm",String(b),false,b===220));

  function warn(message,stale=false) {
    $("feedback").hidden=!message;
    $("feedback").textContent=message;
    $("stale").hidden=!stale;
    if(stale) {
      canExport=false; $("download").disabled=true; $("save").disabled=true;
    }
  }
  function form() {
    $("level").selectedIndex=spec.level; $("size").selectedIndex=spec.size;
    $("seed").value=spec.seed;
    const fixed=spec.params.profile==="Research 57";
    $("blueprint").hidden=spec.family!=="channel";
    $("ringDemo").hidden=spec.family!=="channel";
    $("blueprint").querySelector("summary").textContent=spec.graph?"Edit custom graph":"Build from a graph";
    $("level").parentElement.parentElement.hidden=!!spec.graph;
    $("seed").parentElement.parentElement.hidden=!!spec.graph;
    $("fields").replaceChildren(); $("extra").replaceChildren();
    let count=0;
    for(const [key,label,min,max,step=1] of fields()) {
      if(spec.graph && !Object.hasOwn(spec.params,key))continue;
      if(fixed && ["pairs","levels","discs"].includes(key)) continue;
      const list=Array.isArray(min);
      const input=document.createElement(list?"select":"input");
      if(list) for(const item of min) input.add(new Option(item,item));
      else { input.type="number"; input.min=min; input.max=max; input.step=step; }
      input.value=spec.params[key]; input.id="field-"+key;
      input.onchange=()=>{
        spec.params[key]=list?input.value:input.valueAsNumber;
        if(spec.params.profile==="Nested" && ["profile","discs"].includes(key))
          spec.params.levels=Math.max(spec.params.levels,2*spec.params.discs+1);
        if(key==="profile" || key==="discs") form();
        rebuild();
      };
      const row=el("label",label); row.append(input);
      $(count++<3?"fields":"extra").append(row);
    }
    $("adjust").hidden=count<=3;
    $("seed").disabled=fixed;
    $("next").textContent=fixed?"Generate new ↗":"New design ↗";
  }
  function settingsFor(r) {
    const {family,level,size,seed,params,graph}=r.recipe;
    return {family,level,size,seed,params:{...params},...(graph?{graph}:{})};
  }
  function change(next) {
    spec={...next,params:{...next.params}};
    mode="built"; $("adjust").open=false; $("blueprint").open=false; form(); rebuild();
    viewer.reset();
  }
  function display() {
    const r=result, id=family(r.recipe.family);
    settings.set(id,settingsFor(r));
    const i=entries.findIndex(x=>x[0]===id);
    const [,title,,intro]=entries[i];
    $("number").textContent="Experiment "+String(i+1).padStart(2,"0");
    $("title").textContent=title; $("intro").textContent=intro;
    $("medium").hidden=id!=="dials";
    ringIndex=-1;
    if(id==="channel"){
      const {vertices,start,goal,edges}=r.layout.graph;
      if(r.recipe.graph && r.layout.ball===6 && start==="Start" && goal==="Goal" &&
        JSON.stringify(vertices)===JSON.stringify(RingGraph([6]).vertices) && edges.every(e=>e.label===e.reverse)){
        ringIndex=twinGraphs.indexOf(JSON.stringify(edges.map(e=>[e.from,e.to,e.label])));
      }
      twins.forEach(([btn],i)=>$(btn).setAttribute("aria-pressed",String(ringIndex===i)));
      $("ports").hidden=ringIndex<0;
      const rows=edges.map(({from,to,label,reverse},i)=>{
        const row=[from,to];
        if(label!=="R"+(i+1) || reverse!==label)row.push(label);
        if(reverse!==label)row.push(reverse);
        return "    "+JSON.stringify(row);
      });
      $("graph").value='{\n  "vertices": '+JSON.stringify(vertices)+',\n  "start": '+JSON.stringify(start)+
        ', "goal": '+JSON.stringify(goal)+',\n  "edges": [\n'+rows.join(",\n")+'\n  ]\n}';
    }
    pick($("families"),id); pick($("medium"),r.recipe.family);
    for (const key of ["rules","print","solution"]) $(key).textContent=r[key];
    $("solution").parentElement.open=false;
    const diagrams=r.recipe.graph?
      ["Stations from left to right\n"+r.layout.columns.join(" | ")]:r.diagrams||[];
    $("diagrams").replaceChildren(...diagrams.map(d=>el("pre",d)));
    $("parts").replaceChildren(...r.parts.map(p=>{
      const row=el("div",""); row.className="row";
      row.append(el("span",p.name),el("span",p.size.map(K.fmt).join(" × ")+" mm"));
      return row;
    }));
    const volume=r.parts.reduce((v,p)=>v+G.check(p),0);
    const metrics=[r.metric,r.secondary,[r.parts.length,"print parts"],[K.fmt(volume/1000),"cm³ solid"]];
    $("stats").replaceChildren(...metrics.map(([value,label])=>{
      const cell=el("div","");cell.append(el("strong",value),el("span",label));return cell;
    }));
    $("save").disabled=false;
    arrange();
  }
  function rebuild() {
    try { const next=K.make(spec);result=next;display(); }
    catch(error) { warn(error.message,true); }
  }
  function arrange() {
    warn(""); plates=[]; canExport=false;
    try {
      plates=KitFiles.arrange(result,currentBed());
      $("plate").replaceChildren(...plates.map((_,i)=>new Option("Plate "+(i+1)+" of "+plates.length,i)));
      $("packing").textContent=plates.length+" plate"+(plates.length===1?"":"s")+" · "+result.parts.length+" printable parts";
      canExport=true;
    } catch(e) {
      $("packing").textContent="Choose a larger bed to export.";
      mode="built"; warn(e.message);
    }
    $("download").disabled=!canExport;
    document.querySelector('[data-mode="plate"]').disabled=!canExport;
    render();
  }
  function render() {
    if(!result) return;
    const packed=mode==="plate", apart=mode==="apart";
    $("plate").hidden=!packed;
    pick($("modes"),mode);
    const parts=packed?plates[$("plate").selectedIndex]:result.parts.map((p,i)=>{
      if (!apart) return G.assemble(p);
      const placed=G.assemble(p,.42);
      const id=result.recipe.family;
      const z=id==="channel"?(i-2)*12:
        id==="dials"||id==="cards"?(i<result.layout.tracks.length?(result.layout.tracks.length-i)*15:(p.invert?65:-8)):0;
      if(z) for (const v of placed.v) v[2]+=z;
      return placed;
    });
    viewer.set(parts);
  }
  $("bed").onchange=()=>rebuild();
  $("plate").onchange=render;
  $("level").onchange=$("size").onchange=()=>{
    const next=K.initial(spec.family,$("level").selectedIndex,$("size").selectedIndex,spec.seed);
    change(next);
  };
  $("seed").onchange=()=>{
    spec.seed=$("seed").valueAsNumber;
    if(spec.family==="aspect"){spec.params.start=0;spec.params.goal=0;form();}
    rebuild();
  };
  $("next").onclick=()=>{
    spec.seed=(Number.isInteger(spec.seed)?spec.seed+1:42)%1000000;
    const p=spec.params;
    if (spec.family==="aspect") {p.start=0;p.goal=0;}
    if (spec.family==="facets") {
      const sides=["Square","Octagon","12 sides","16 sides"];
      p.profile=sides[(Number(result.metric[0])/4)%4];
    }
    if (spec.family==="ghost") p.n=(p.n+1)%5;
    if (["Research 57","Nested"].includes(p.profile)) p.profile="Generated";
    form(); rebuild();
  };
  $("reset").onclick=()=>change(K.initial(spec.family));
  $("automatic").onclick=()=>change(K.initial("channel"));
  twins.forEach(([btn,sizes])=>$(btn).onclick=()=>change(twinInput(sizes)));
  $("applyGraph").onclick=()=>{
    try {
      const graph=JSON.parse($("graph").value);
      if(!graph || Array.isArray(graph) || typeof graph!=="object")throw Error("Enter a graph object.");
      const {ball,objective}=spec.params;
      const built=K.make({...K.initial("channel"),graph,params:{ball,objective}});
      spec=settingsFor(built); result=built; mode="built"; form();display();viewer.reset();
    } catch(e) {warn(e instanceof SyntaxError?"Invalid JSON. Check the quotes, commas and brackets.":e.message,true);}
  };
  $("medium").onclick=e=>{
    const id=e.target.dataset.id;if(!id||id===spec.family)return;
    try{
      const converted=K.recast(result,id);
      spec=settingsFor(converted);result=converted; form();display();viewer.reset();
    }catch(error){warn(error.message);}
  };
  $("modes").onclick=e=>{
    const m=e.target.dataset.mode; if(!m||m===mode) return;
    mode=m;render(); if(m==="plate")viewer.top();else viewer.reset();
  };
  $("plus").onclick=()=>viewer.zoom(1.2);
  $("minus").onclick=()=>viewer.zoom(1/1.2);
  $("resetView").onclick=()=>mode==="plate"?viewer.top():viewer.reset();
  function download(data,ext,type) {
    const a=document.createElement("a");
    const url=URL.createObjectURL(new Blob([data],{type}));
    const name=ringIndex>=0?"channel-"+(ringIndex===0?"one-ring":"two-rings"):result.recipe.family+"-"+result.recipe.seed;
    a.href=url; a.download=name+ext;
    document.body.append(a);a.click();a.remove();
    setTimeout(()=>URL.revokeObjectURL(url),3000);
  }
  $("save").onclick=()=>download(K.serialize(result,currentBed()),".json","application/json");
  $("ports").onclick=()=>{
    if(ringIndex>=0)download(G.stl([result.parts[2]]),"-ports-mm.stl","model/stl");
  };
  $("download").onclick=()=>{
    if(!canExport)return;
    try{
      const bed=currentBed();
      const data=KitFiles.bundle(result,plates,K.serialize(result,bed),K.guide(result,plates,bed));
      download(data,"-kit.zip","application/zip");
    }catch(e){warn(e.message);}
  };
  $("load").onclick=()=>$("file").click();
  $("file").onchange=async()=>{
    const f=$("file").files[0]; if(!f)return;
    try {
      if(f.size>1048576) throw Error("Select a kit recipe under 1 MB.");
      const restored=K.restore(await f.text());
      spec=settingsFor(restored.result); result=restored.result;mode="built";
      $("bed").value=restored.bed;form();display();viewer.reset();
    }catch(e){warn(e.message,!$("stale").hidden);}
    finally{$("file").value="";}
  };
  change(K.initial("facets"));
})();
