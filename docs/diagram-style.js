// Paint the flat diagrams, on the page and in the PDF, in the same toy colours
// as the 3D view. diagrams.js draws them. Only colours change here.
(() => {
  "use strict";
  const draw=PuzzleDiagrams, ink="#182446", tray="#33446f";
  const paints={...PuzzleViewer.paints,
    // Trays, walls and outlines
    "#364e60":tray,"#294663":tray,"#17344f":tray,"#182e49":tray,"#336386":"#2f6fe0",
    // Lighter and darker versions of the pieces
    "#72c8b7":"#5fd0c0","#88b9d5":"#86a8f2","#e6961e":"#ffc226","#ffcd67":"#ffd460","#ffc451":"#ffc226"};
  const light=color=>[1,3,5].reduce((sum,i,k)=>sum+[.3,.59,.11][k]*parseInt(color.slice(i,i+2),16),0)>150;
  globalThis.PuzzleDiagrams=(r,container)=>{
    draw(r,container);
    for (const shape of container.querySelectorAll("svg *")) {
      for (const key of ["fill","stroke"]) {
        const color=paints[shape.getAttribute(key)];
        if (color) shape.setAttribute(key,color);
      }
      // White letters need a dark piece behind them.
      const behind=shape.previousElementSibling?.getAttribute("fill");
      if (shape.localName==="text" && shape.getAttribute("fill")==="#fff" && /^#.{6}$/.test(behind) && light(behind))
        shape.setAttribute("fill",ink);
    }
  };
})();
