// Interpolate the solved poses, without changing the assembled or print meshes.
(() => {
  "use strict";
  const mix=(a,b,t)=>a+(b-a)*t;
  function ease(t,from=0,to=1) {
    const u=Math.min(1,Math.max(0,(t-from)/(to-from)));
    return u*u*(3-2*u);
  }
  function slide(a,b,t) {
    if (a===b || t===0) return a;
    if (t===1) return b;
    return {...a,center:a.center.map((v,i)=>mix(v,b.center[i],t))};
  }
  function turn([x,y,z],angle,cx=0,cy=0) {
    const c=Math.cos(angle),s=Math.sin(angle);
    return [cx+(x-cx)*c-(y-cy)*s,cy+(x-cx)*s+(y-cy)*c,z];
  }

  function dials(before,after,t) {
    // The pin can change radius only AFTER each spoke is aligned. The
    // rotation axis is the spindle, slightly offset from each mesh's center.
    const split=before.some((p,i)=>p.rotate!==after[i].rotate) ? .56 : 0;
    return before.map((a,i)=>{
      const b=after[i];
      // The cap of the pin travels with it.
      if (t>=split) return /^Pin/.test(a.name) ? slide(a,b,ease(t,split,1)) : b;
      const angle=(b.rotate-a.rotate)*ease(t,0,split);
      return {...a,rotate:a.rotate+angle,center:turn(a.center,angle)};
    });
  }

  // Lift straight up, travel at a safe height, then lower straight down.
  function carry(a,b,ceiling,t,edge) {
    const h=t<edge?mix(a[2],ceiling,ease(t,0,edge)):
      mix(ceiling,b[2],ease(t,1-edge,1));
    const u=ease(t,edge,1-edge);
    return [mix(a[0],b[0],u),mix(a[1],b[1],u),h];
  }
  function ferry(before,after,t) {
    const a=before[1], b=after[1];
    const [,depth,height]=a.size;
    const flip=a.invert!==b.invert;
    const top=Math.max(a.center[2],b.center[2])+height/2;
    // Reserve the entire swept half-diagonal for a turnover above the tray.
    const ceiling=top+(flip?Math.hypot(depth,height):height)/2+depth*.23;
    const center=carry(a.center,b.center,ceiling,t,.22);
    const angle=b.rotate>Math.PI?b.rotate-2*Math.PI:b.rotate;
    const rotate=angle*ease(t,flip ? .48 : .22,.78);
    const pose={...a,center,rotate};
    if (flip) {
      const roll=Math.PI*ease(t,.22,angle ? .48 : .78);
      const c=Math.cos(roll),s=Math.sin(roll);
      // G.assemble subtracts half the original size before the Z turn.
      pose.v=a.v.map(([x,y,z])=>[x,depth/2+(y-depth/2)*c-(z-height/2)*s,
        height/2+(y-depth/2)*s+(z-height/2)*c]);
    }
    const parts=before.slice();
    parts[1]=pose;
    return parts;
  }

  function breakwater(before,after,t) {
    const parts=before.slice();
    const pair=before.map((p,i)=>i).filter(i=>before[i].rotate!==after[i].rotate);
    const [a,b]=pair.map(i=>before[i]);
    const cx=(a.center[0]+b.center[0])/2, cy=(a.center[1]+b.center[1])/2;
    const top=a.center[2]+a.size[2]/2;
    const index=before.findIndex(p=>p.name==="Small puck");
    if (index>=0) {
      const puck=before[index], large=before[index+1];
      const rest=large?large.center.slice():[before[0].size[0]/2+puck.size[0],0,0];
      rest[2]+=((large?.size[2]||0)+puck.size[2])/2;
      const away=Math.min(1,Math.min(t,1-t)/.25);
      parts[index]={...puck,center:carry(puck.center,rest,top+puck.size[2]+3,away,.28)};
    }

    const lift=ease(Math.min(t,1-t),.25,.37)*(a.size[2]+3);
    const u=ease(t,.37,.63), angle=-Math.PI/2*u;
    for (const i of pair) {
      const p=before[i], q=after[i];
      const center=turn(p.center,angle,cx,cy);
      center[2]+=lift;
      // The orientation colors follow the pair as a unit. A half-turn of
      // an unmarked domino at the endpoint describes the same solid.
      const color="#"+[1,3,5].map(j=>Math.round(mix(parseInt(p.color.slice(j,j+2),16),
        parseInt(q.color.slice(j,j+2),16),u)).toString(16).padStart(2,"0")).join("");
      parts[i]={...p,center,rotate:p.rotate+angle,color};
    }
    return parts;
  }

  function pose(result,step,t) {
    const {walkthrough,recipe}=result;
    if (recipe.family==="snake") return PuzzleLab.engines.snake.pose(result,step,t);
    const after=walkthrough[step].parts;
    if (step===0 || t>=1) return after;
    const before=walkthrough[step-1].parts;
    if (t<=0) return before;
    if (PuzzleLab.engines[recipe.family]?.page) return PuzzleRig.pose(result,step,t);
    if (result.assembly) return DialAssembly.pose(result,step,t);
    if (["comb","toggles","roll","blackout","tilt","loop","quilt"].includes(recipe.family))
      return PuzzleLab.engines[recipe.family].pose(result,step,t);
    if (recipe.family==="dials") return dials(before,after,t);
    if (recipe.family==="relay") return RelayMotion.pose(result,step,t);
    if (walkthrough[step].dotMove) return PuzzleDotMotion.pose(before,after,t);
    if (recipe.family==="breakwater") return breakwater(before,after,t);
    if (recipe.family==="ferry" && recipe.form!=="corners" && (step===1 || step===walkthrough.length-1))
      return ferry(before,after,t);
    return before.map((a,i)=>slide(a,after[i],ease(t)));
  }
  globalThis.PuzzleMotion={pose,breakwater};
})();
