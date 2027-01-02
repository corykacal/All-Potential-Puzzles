(() => {
  "use strict";
  const bed=220;
  function choose(family,level,seed,overrides,mark,form,legacy=false) {
    const settings={...overrides}; delete settings.pitch;
    const build=size=>PuzzleLab.generate(family,level,size,seed,settings,mark,form,legacy);
    const medium=build(1);
    if (Math.max(...medium.extent.slice(0,2))<=bed) return medium;
    return build(0);
  }

  // Gaps from a printed gauge. The Kickstarter and Autodesk test has five
  // loose pins with 0.2, 0.3, 0.4, 0.5 and 0.6 mm of air on every side.
  const gauge={
    name:"Kickstarter × Autodesk FDM test",
    url:"https://github.com/kickstarter/kickstarter-autodesk-3d/tree/master/FDM-protocol",
    license:"Apache 2.0",
    slicers:[["Bambu Studio","ksr FDMTest"],["OrcaSlicer","Autodesk FDM Test"]],
    steps:"Print it in the material you will use. Pull the five loose pins with your fingers, no tools. Count the pins that come out."
  };
  // [value, menu text]. The value is the number of pins that came out.
  const readings=[["","Not tested (loose, safe gaps)"],["5","5 pins came out"],["4","4 pins came out"],
    ["3","3 pins came out"],["2","2 pins came out"],["1","1 pin came out"],["0","No pins came out"]];
  const known=pins=>readings.some(r=>r[0]===String(pins))?String(pins):"";
  const spare=.1, untested="3";
  // One rule per setting. setting = share * air + add, where air is the space
  // between two facing surfaces. The tightest place has setting / share - less.
  // No setting goes above max, the loosest fit whose stops were tested.
  // Two Sliders bars that fill a row share two gaps among three places. One
  // four-cell bar on a four-cell board shares one gap between two.
  // The gap between two Snake cubes is twice the setting. Key Bunch keeps its
  // dovetails 0.05 mm and the sides of its ring 0.15 mm closer than its teeth.
  const rules={
    blocks:()=>({gap:{}}), tilt:()=>({gap:{}}), dials:()=>({gap:{},play:{}}),
    sliders:p=>({gap:{share:p.side===4 && p.four>0?2:1.5}}), snake:()=>({clearance:{share:.5}}),
    stopper:()=>({clearance:{max:.55}}), keybunch:()=>({clearance:{add:.05,less:.15,max:.55}})
  };
  const round=x=>Math.round(x*1e4)/1e4;

  // Print settings for one puzzle. params are its other settings. `short` says
  // that even its largest gap is tighter than the last pin that came out.
  // An engine can carry its own rule as engine.fit(params).
  function fit(family,params={},pins="") {
    const key=known(pins);
    const count=+(key||untested), smallest=round((7-Math.max(1,count))/10), target=round(smallest+spare);
    const engine=PuzzleLab.engines[family], rule=(engine.fit||rules[family])?.(params)||{};
    const settings={};
    let air=Infinity;
    for (const [name,{share=1,add=0,less=0,max=Infinity}] of Object.entries(rule)) {
      const field=engine.printFields.find(f=>f[0]===name);
      if (!field) continue;
      const [,,low,high,step=1]=field;
      const value=Math.ceil((target*share+add)/step-1e-6)*step;
      settings[name]=round(Math.min(high,max,Math.max(low,value)));
      air=Math.min(air,settings[name]/share-less);
    }
    const fixed=!Object.keys(settings).length, short=count===0 || air<smallest-1e-6;
    const note=count===0?"No pin came out, so moving parts may fuse. Lower the flow and check the first layer, then print the test again."
      :short?"This puzzle cannot be made loose enough for that result. Tune the printer and print the test again."
      :fixed?"This puzzle needs no gap setting. Its gaps are wide at every size."
      :key?"Gaps set from your test.":"Loose, safe gaps. Print the test for a closer fit.";
    return {settings,air:fixed?null:round(air),short,note};
  }

  // The gaps of the page. They follow the test result until someone sets a gap
  // by hand or opens a puzzle that came with other gaps. `store` returns the
  // browser storage, which can be switched off.
  const saved="fit-test-pins";
  class Gaps {
    constructor(store=()=>null) {
      this.store=store; this.own=false; this.pins="";
      try { this.pins=known(store()?.getItem(saved)??""); } catch {}
    }
    choose(pins) {
      this.pins=known(pins); this.own=false;
      try { this.store()?.setItem(saved,this.pins); } catch {}
    }
    fit(family,params) { return fit(family,params,this.pins); }
    fill(family,params) { return this.own?params:{...params,...this.fit(family,params).settings}; }
    // Keep the gaps a shared puzzle was built with.
    opened(family,params) {
      this.own=Object.entries(this.fit(family,params).settings).some(([name,value])=>params[name]!==value);
    }
    changed(family,params,name) { if (name in this.fit(family,params).settings) this.own=true; }
    message(family,params) {
      if (this.own) return {note:"These gaps were set by hand or came with the puzzle. Choose your test result to fit them to your printer.",short:false};
      return this.fit(family,params);
    }
  }
  globalThis.PrintFit={bed,choose,gauge,readings,fit,Gaps};
})();
