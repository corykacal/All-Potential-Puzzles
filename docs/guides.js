// Relief maps are cut into the actual tray. The guide stays readable during play.
(() => {
  "use strict";
  const {raster}=PuzzleLettering;
  const blank=n=>".".repeat(n);
  function stack(gap,...blocks) {
    const width=Math.max(...blocks.map(b=>b[0].length)), rows=[];
    for (const b of blocks) {
      if (rows.length) rows.push(...Array(gap).fill(blank(width)));
      const pad=blank(Math.floor((width-b[0].length)/2));
      for (const line of b) rows.push((pad+line).padEnd(width,"."));
    }
    return rows;
  }
  function across(gap,...blocks) {
    const h=Math.max(...blocks.map(b=>b.length));
    return Array.from({length:h},(_,i)=>blocks.map(b=>
      b[i-Math.floor((h-b.length)/2)]??blank(b[0].length)).join(blank(gap)));
  }
  function square(n,test) {
    return Array.from({length:n},(_,y)=>Array.from({length:n},(_,x)=>test(x,y)?"#":".").join(""));
  }

  // Each domino owns one uninterrupted bar. Leave the centre tile hollow.
  function dominoes(pattern,n,u) {
    return square(n*u,(x,y)=>{
      const i=Math.floor(y/u)*n+Math.floor(x/u), c=pattern[i];
      const a=x%u,b=y%u;
      if ((a===0 && c!=="h") || (a===u-1 && c!=="H") ||
          (b===0 && c!=="v") || (b===u-1 && c!=="V")) return false;
      return c!=="." || a===1 || a===u-2 || b===1 || b===u-2;
    });
  }
  const arrow=["....##...",".....##..","......##.","#########","......##.",".....##..","....##..."];
  function breakwater({n,goal},protectedEdges) {
    const turn=across(3,dominoes("HhHh",2,8),arrow,dominoes("VVvv",2,8));
    const rules=stack(4,raster("TURN PAIRS"),turn,raster(protectedEdges?"GUARD EXITS":"KEEP EXIT"));
    return across(10,stack(3,raster("GOAL"),dominoes(goal,n,n===5?7:n<=9?6:5)),rules);
  }

  // Dots show every empty square. P is solid, including across internal seams.
  function key(mask,n,u) {
    const filled=(x,y)=>x>=0 && y>=0 && x<n && y<n && Math.floor(mask/2**(y*n+x))%2;
    return square(n*u,(x,y)=>{
      const a=Math.floor(x/u), b=Math.floor(y/u);
      if (filled(a,b)) return true;
      const middle=Math.floor(u/2);
      return x%u===middle && y%u===middle;
    });
  }
  function ferry({side=5,start,goal},space) {
    const u=side<=5 && space>=58?7:6;
    const board=(caption,mask)=>stack(3,raster(caption),key(mask,side,u));
    const left=board("START",start), right=board("GOAL",goal);
    return across(6,left,arrow,right);
  }
  function panel(layout,params,family,width) {
    const space=width-10;
    const rows=family==="ferry"?ferry(layout,space):breakwater(layout,params.rule==="Protected");
    const pitch=Math.floor(100*Math.min(space/rows[0].length,49/rows.length,.78))/100;
    if (pitch<.44) throw Error("The guide needs more room on the tray.");
    return {rows,pitch};
  }

  function install(result,recipe) {
    const {family,params,layout}=recipe;
    if (!["ferry","breakwater","sliders"].includes(family)) return;
    const {rows,pitch}=PuzzleReset.floor(result,recipe);
    const depth=.4, z=(params.floor??2.4)-depth;
    let tray=engraveFloor(result.parts[0],rows,pitch,depth);
    const guide={pitch,depth,back:tray.size[1],floorZ:z};
    if (family!=="sliders" && recipe.form!=="corners") {
      const art=panel(layout,params,family,tray.size[0]);
      tray=addGuideShelf(tray,art.rows,art.pitch);
      guide.panel={pitch:art.pitch,depth:.6,z:1.8,extension:tray.size[1]-guide.back};
    }
    result.parts[0]=tray;
    for (const frame of result.walkthrough) frame.parts[0]=tray;
    recipe.guide=guide;
    const hint=recipe.form==="corners"?"Leave the diamond empty. Fill the outlines, then slide the gap to the three chevrons.":
      family==="sliders"?"Match the bars to their recessed outlines. The loop marks the grip.":
      family==="breakwater"?"Match each pair to an outline. Put the square tile in the middle. Turn pairs to match the goal on the tray.":
      params.kit==="Generated"?"Fill every outline. Lift the key, slide the other pieces, then refit the key at GOAL.":
      "Put the key on its outline and pack the remaining pieces. Lift the key, slide the others and refit it at GOAL.";
    result.setupText=hint;
    result.print+=" "+hint+(!guide.panel?"":" Keep the engraved panel at the far edge.")+
      " For contrast, rub paint into the recesses and wipe the surface clean.";
  }
  globalThis.PuzzleGuides={install,panel};
})();
