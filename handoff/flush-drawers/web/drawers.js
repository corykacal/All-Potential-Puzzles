// Drawers · a gem sits behind a grille. Work the drawers until its drawer slides right out.
(() => {
  "use strict";
  // Shortest pushes for Easy, Medium, Hard and Expert. Replace with play-test values.
  // Keep them strictly rising. 3 × 2 drawers have been checked from 7 to 32.
  const TARGETS=[7,13,21,30];
  const STOPS=4;

  const C=Crossed;
  const name=(d,bar)=>bar<d.nx?"side drawer "+(bar+1):"front drawer "+"ABCDEF"[bar-d.nx];
  PuzzleLab.engines.drawers=C.family({
    kind:"drawers",stops:STOPS,targets:TARGETS,
    title:"Drawers",subtitle:"Free the gem",
    fields:[["upper","Side drawers",3,4],["lower","Front drawers",2,3]],
    defaults:{upper:3,lower:2},
    // Deep front drawers leave room for the gem. Its pocket grows with the travel, so the cover
    // still traps it one stop short of open.
    mesh:p=>({low:12,gem:15*p.pitch/8}),
    words:{
      done:"The gem is clear of the cover. Lift it out!",
      action:(d,{bar,from,to})=>(to>from?"Pull "+name(d,bar)+" out ":"Push "+name(d,bar)+" in ")+
        C.plural(Math.abs(to-from),"stop")+".",
      text:d=>({
        startText:"Every drawer is shut. The gem shows through the grille above front drawer "+"ABCDEF"[d.gem]+". Pull a handle.",
        setupText:"Shut every drawer with the gem in its pocket. Count side drawers from the back and front drawers from the left.",
        winText:"The gem drawer is all the way out and the gem lifts free. The other drawers may finish anywhere.",
        rules:"Slide one drawer at a time, in or out. The pins and window walls stop the wrong moves. "+
          "Win when you can lift out the gem. To reset, put the gem back and work every drawer shut again.",
        print:"Print the tray and drawers flat, the cover face down, the pegs on end and the gem on its flat base. "+
          "Lay the front drawers in the tray with every drawer shut, drop in the gem, then the side drawers over their pins. "+
          "Fit the cover and press in the four pegs."
      })
    }
  });
})();
