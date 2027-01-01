// Inline glyphs for the workshop's 36 × 36 family buttons.
(() => {
  "use strict";
  const ink="#244465", blue="#488fc8", aqua="#36b5a2", gold="#f6aa32", red="#e45c42";
  const path=(color,d)=>'<path fill="'+color+'" d="'+d+'"/>';
  const dot=(x,y,r,color)=>'<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+color+'"/>';
  globalThis.formIcons={
    corners:path(ink,"M2 2h32v32H2z")+path(gold,"M5 5h12v12H5z")+
      path(blue,"M19 5h12v12H19z")+path(aqua,"M5 19h12v12H5z")+
      path("#fff4bc","M5 5h12v2H7v10H5zM19 5h12v2H21v10h-2zM5 19h12v2H7v10H5z")+
      path("#9aafc0","M20 20h10v10H20z"),
    freight:path(ink,"M1 8 25 3l10 6v21l-10 4-24-3z")+
      path("#ffda78","M1 8 25 3l10 6-10 3z")+path(gold,"M3 10l21 3v19L3 29z")+
      path("#ad5526","M6 12l3 .4v15L6 27zM12 13l3 .4v15l-3-.4zM18 14l3 .4v15l-3-.4z")+
      path("#db7031","M27 13l6-2v18l-6 2z"),
    gate:path(ink,"M2 2h32v32H2z")+
      path(blue,"M4 4h28v28H4zM11 11v14h7v6h7V11z")+
      path("#c4e7fa","M4 4h7v7H4zM18 4h7v7h-7zM4 18h7v7H4zM25 11h7v7h-7zM25 25h7v7h-7zM11 25h7v7h-7z")+
      path(gold,"M13 13h10v15h-4v-5h-6z"),
    harbor:path(gold,"M1 9l11 2v3L1 16zM35 9l-11 2v3l11 2z")+
      path(ink,"M16 1h4v3l8 5h-3v6h3v3h-3l4 13H7l4-13H8v-3h3V9H8l8-5z")+
      path(red,"M10 8l8-5 8 5zM13 18h10l4 13H9z")+path("#fff4cd","M12 21h12l1 5H11z")+
      path("#ffcc4b","M14 10h8v5h-8z")+path(blue,"M2 31h32v4H2z"),
    switches:path(ink,"M2 2h15v32H2zM19 2h15v32H19z")+
      path("#b4c5d7","M4 4h11v28H4zM21 4h11v28H21z")+
      path(ink,"M8 8h3v20H8zM25 8h3v20h-3z")+
      path(aqua,"M3 4h13v13H3z")+path(gold,"M20 19h13v13H20z")+
      dot(9.5,10.5,3,"#fff")+dot(26.5,25.5,3,ink),
    canopy:path(ink,"M2 7h32v26H2z")+path(aqua,"M2 3h32v26H2z")+
      [[10,10],[26,10],[18,16],[10,22],[26,22]].map(([x,y])=>
        dot(x,y,4,ink)+dot(x,y+1,3,"#e2f4ff")).join(""),
    relay:'<g fill="none" stroke-linecap="round" stroke-width="3">'+
      '<path stroke="'+blue+'" d="M30 18a14 9 0 1 1-8-6M23 21a7 4 0 1 1-6-5M3 20h7m7 5v5m0-18v4"/>'+
      '<path stroke="'+gold+'" stroke-width="4" d="M19 15C19 1 33 1 33 15S21 30 20 21"/></g>'
  };
})();
