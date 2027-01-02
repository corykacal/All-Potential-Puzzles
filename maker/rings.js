// Replace only the port sheet. See research/puzzles/rings.md for the cost and count proofs.
(() => {
  "use strict";
  function design(lengths) {
    if(!Array.isArray(lengths) || !lengths.length || lengths.some(n=>!Number.isInteger(n)||n<3))
      throw Error("Each ring needs at least three stations.");
    const n=lengths.reduce((a,b)=>a+b,0);
    if(n>11) throw Error("The printable edition supports at most 11 ring stations.");
    const core=Array.from({length:n},(_,i)=>String.fromCharCode(65+i));
    const vertices=["Start","Hub","Goal",...core];
    const edges=[["Start","Hub","gate"],["Hub","Goal","exit"],
      ...core.map(id=>["Hub",id,"spoke"])];
    let base=0;
    for(const k of lengths) {
      // Equal labels in both directions let us orient every reader notch left.
      for(let i=0;i<k-1;i++)edges.push([core[base+i],core[base+i+1],"ring"]);
      edges.push([core[base],core[base+k-1],"ring"]);
      base+=k;
    }
    return {vertices,start:"Start",goal:"Goal",edges};
  }
  globalThis.RingGraph=design;
})();
