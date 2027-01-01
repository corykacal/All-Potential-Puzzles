// Paint the flat diagrams, on the page and in the PDF, in the same metals as
// the 3D view. diagrams.js draws them. Only colours change here.
(() => {
  "use strict";
  const draw=PuzzleDiagrams, ink="#06134a";
  const metals={...PuzzleViewer.metals,"#82b268":"#b9c8da",
    // Trays, walls and outlines
    "#364e60":"#0c3a80","#394e61":"#0c3a80","#294663":"#0c3a80","#17344f":"#0c2f6e","#182e49":"#0c2f6e",
    "#336386":"#2f7fd0","#869aad":"#7f9fc8","#74899c":"#6c8cb8",
    // Floors and panels
    "#eff3f1":"#e6eef8","#e1eaf0":"#dbe6f4","#e8eff2":"#dbe6f4","#f4f7f9":"#eef4fb","#eff3f8":"#e6eef8","#e4f4ed":"#ffefc4",
    // Pieces
    "#72c8b7":"#58c6f0","#88b9d5":"#b4dffa","#185b53":"#0c3a80","#245571":"#0c3a80","#a2d9d5":"#b4dffa","#83a6bf":"#58b0ee",
    // Gold, orange and what they mark
    "#e6961e":"#ff9a10","#ffcd67":"#ffb92e","#ffc451":"#ffb92e","#ac4a04":"#e65c00","#942f23":"#e65c00",
    "#146253":"#1f74cc","#006348":"#000080","#105d54":"#a84400","#614006":ink};
  const light=color=>[1,3,5].reduce((sum,i,k)=>sum+[.3,.59,.11][k]*parseInt(color.slice(i,i+2),16),0)>120;
  globalThis.PuzzleDiagrams=(r,container)=>{
    draw(r,container);
    for (const shape of container.querySelectorAll("svg *")) {
      for (const key of ["fill","stroke"]) {
        const color=metals[shape.getAttribute(key)];
        if (color) shape.setAttribute(key,color);
      }
      // White letters need a dark piece behind them.
      const behind=shape.previousElementSibling?.getAttribute("fill");
      if (shape.localName==="text" && shape.getAttribute("fill")==="#fff" && /^#.{6}$/.test(behind) && light(behind))
        shape.setAttribute("fill",ink);
    }
  };
})();
