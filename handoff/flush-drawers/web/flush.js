// Flush · crossed bars stick out of a frame. Push them until every end is level.
(() => {
  "use strict";
  // Shortest pushes for Easy, Medium, Hard and Expert. Replace with play-test values.
  // Keep them strictly rising. 2 × 2 bars have been checked from 8 to 38.
  const TARGETS=[8,16,26,38];
  const STOPS=5;

  const C=Crossed;
  const name=(d,bar)=>bar<d.nx?"upper bar "+(bar+1):"lower bar "+"ABCDEF"[bar-d.nx];
  // Lower bars run away from the player as their stop number grows.
  const way=(d,bar,step)=>bar<d.nx?(step<0?"left":"right"):(step<0?"toward you":"away from you");
  function pose(d) {
    return d.start.map((v,bar)=>{
      const out=v-d.home[bar];
      return name(d,bar)+", "+(out?C.plural(Math.abs(out),"stop")+" "+way(d,bar,out):"level");
    }).join("; ");
  }
  PuzzleLab.engines.flush=C.family({
    kind:"flush",stops:STOPS,targets:TARGETS,
    title:"Flush",subtitle:"Push every bar level",
    fields:[["upper","Left-right bars",2,3],["lower","Front-back bars",2,3]],
    defaults:{upper:2,lower:2},mesh:()=>({}),
    words:{
      done:"Every end is level with the frame!",
      action:(d,{bar,from,to})=>"Push "+name(d,bar)+" "+way(d,bar,to-from)+" "+C.plural(Math.abs(to-from),"stop")+".",
      text:d=>({
        startText:"Bars stick out of the frame. Push any bar along its slot until a pin stops it.",
        setupText:"Count upper bars from the back and lower bars from the left. Before you fit the cover, "+
          "set each bar away from level like this: "+pose(d)+".",
        winText:"Every bar end is level with the edge of the frame on all four sides.",
        rules:"Slide one bar at a time along its own slot. The pins and window walls stop the wrong moves. "+
          "Nothing lifts or turns. Win when no bar sticks out. To play again, push the bars around until you lose track.",
        print:"Print the tray and bars flat, the cover face down and the pegs on end. Lay the lower bars in the tray, "+
          "then the upper bars over their pins. Set the bars to Start, fit the cover and press in the four pegs."
      })
    }
  });
})();
