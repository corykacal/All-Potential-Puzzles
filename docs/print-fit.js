// Try real plate layouts in millimetres, without shrinking STLs or gaps.
(() => {
  "use strict";
  const bed=220;
  function choose(family,level,seed,overrides,mark,form,legacy=false) {
    const settings={...overrides};
    delete settings.pitch;
    const build=size=>PuzzleLab.generate(family,level,size,seed,settings,mark,form,legacy);
    const medium=build(1);
    if (Math.max(...medium.extent.slice(0,2))<=bed) return medium;
    return build(0);
  }
  globalThis.PrintFit={bed,choose};
})();
