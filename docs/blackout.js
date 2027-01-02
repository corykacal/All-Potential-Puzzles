// Blackout. A vertical sightline survives where every mask is open.
// See research/observation/mirror_budget.md for the registration model.
(() => {
  "use strict";
  const {random,engines}=PuzzleLab, G=PuzzleGeometry, scores=[1,2,4,8,16];
  // One bit per cell, top row first. Flip around X before turning.
  function orientations(n) {
    return Array.from({length:n*n},(_,i)=>Array.from({length:8},(_,j)=>{
      let x=i%n,y=Math.floor(i/n);
      if (j>=4) y=n-1-y;
      for (let k=0;k<j%4;k++) [x,y]=[y,n-1-x];
      return 1n<<BigInt(y*n+x);
    }));
  }
  function tally(cards,limit=Infinity,omit=-1) {
    let count=0,first;
    const stack=cards.filter((_,i)=>i!==omit);
    const order=[0];
    function search(index,light) {
      for (let k=0;k<8;k++) {
        order[index]=k;
        const through=light&stack[index][k];
        if (index===stack.length-1) {
          if (!through) {
            count++;
            if (!first) first=order.slice();
          }
        } else search(index+1,through);
        if (count>limit) break;
      }
    }
    search(1,stack[0][0]);
    return {count,first};
  }

  function readMasks({masks}) {
    const n=Math.sqrt(masks[0].length);
    if (!Number.isInteger(n) || n<5 || n>8 || masks.length<3 || masks.length>5)
      throw Error("Check the grid and plate count.");
    const table=orientations(n);
    return masks.map(s=>{
      if (s.length!==n*n || /[^01]/.test(s)) throw Error("Invalid window pattern.");
      const a=Array(8).fill(0n);
      for (let i=0;i<s.length;i++) if (s[i]==="1")
        for (let k=0;k<8;k++) a[k]|=table[i][k];
      return a;
    });
  }
  function solve(layout) {return tally(readMasks(layout));}
  const grid=(bits,length)=>bits.toString(2).padStart(length,"0").split("").reverse().join("");
  const holes=mask=>mask.split("1").length-1;
  function sample(n,layers,target,seed) {
    const rand=random(seed),table=orientations(n),L=n*n;
    // Independent cells estimate a useful density. Always count wins
    // exactly. The smallest five-layer deck needs one fewer hole here.
    const probability=(target+.2)/8**(layers-1);
    const pick=Math.round(L*Math.pow(1-Math.pow(probability,1/L),1/layers))
      -(n===5 && layers===5 && target<=4?1:0);
    outer: for (let trial=0;trial<480;trial++) {
      const cards=[],seen=new Set();
      for (let j=0;j<layers;j++) {
        const m=Array(8).fill(0n),cells=G.range(L);
        for (let i=0;i<pick+j-Math.floor(layers/2);i++) {
          const r=rand(L-i),v=cells[r];
          cells[r]=cells[L-i-1];
          for (let k=0;k<8;k++) m[k]|=table[v][k];
        }
        // Every plate has eight different poses and one more hole than
        // the previous plate. No printed labels or colors are needed.
        for (const x of m) {
          if (seen.has(x)) continue outer;
          seen.add(x);
        }
        cards.push(m);
      }
      if (tally(cards,target).count!==target) continue;
      // Removing each mask in turn rules out every winning proper subset.
      for (let j=0;j<layers;j++) if (tally(cards,0,j).count) continue outer;
      const chosen=cards.map(c=>c[0]);
      // Among 17 different settings at least one loses. Print the plates
      // in a losing arrangement so their print pose never gives the win.
      for (let t=1;t<=16 && !chosen.reduce((a,b)=>a&b);t++) {
        chosen[1]=cards[1][t%8]; chosen[2]=cards[2][t>>3];
      }
      return {masks:chosen.map(x=>grid(x,L)),ways:target};
    }
  }
  function construct({side,count,ways},seed) {
    if (!scores.includes(ways)) throw Error("Choose 1, 2, 4, 8 or 16 winning alignments.");
    // Seed 42 has a tested witness for every supported combination.
    const layout=sample(side,count,ways,seed)||sample(side,count,ways,42);
    if (!layout) throw Error("No verified stack for these settings.");
    return layout;
  }

  function initial(parts) {
    const space=parts[0].size[0]+4;
    const places=parts.length===3?[[0,0],[1,.5],[1,-.5]]:
      parts.length===4?[[0,0],[1,0],[0,-1],[1,-1]]:
      [[0,0],[-1,.5],[1,.5],[-1,-.5],[1,-.5]];
    return parts.map((part,i)=>i?{...part,center:[places[i][0]*space,places[i][1]*space,part.size[2]/2]}:part);
  }
  const angle=k=>[0,Math.PI/2,Math.PI,-Math.PI/2][k%4];
  function guide(parts,layout,path,startText) {
    const cards=readMasks(layout);
    let light=cards[0][0];
    const steps=[{parts:initial(parts),caption:startText}];
    path.forEach((k,i)=>{
      const stack=steps.at(-1).parts.slice(),index=i+1;
      stack[index]={...parts[index],rotate:angle(k),invert:k>=4};
      light&=cards[index][k];
      const through=grid(light,layout.masks[0].length),count=holes(through);
      const act=[k>=4?"flip it top to bottom":"",
        ["","turn left a quarter turn","turn it halfway","turn right a quarter turn"][k%4]].filter(Boolean);
      const label=holes(layout.masks[index])+" holes";
      const instruction=act.length?act.join(", then "):"keep it as shown";
      const caption="Plate with "+label+" — "+instruction+" and lower it into the tray. "+
        (count?count+(count===1?" opening remains.":" openings remain."):"No light gets through. You win!");
      steps.push({parts:stack,caption,duration:1750,open:count,through,
        layer:grid(cards[index][k],layout.masks[0].length)});
    });
    return steps;
  }
  function pose(result,step,t) {
    const after=result.walkthrough[step].parts;
    if (!step || t>=1) return after;
    const before=result.walkthrough[step-1].parts;
    if (t<=0) return before;
    const a=before[step],b=after[step],parts=before.slice();
    const ease=x=>{x=Math.max(0,Math.min(1,x));return x*x*(3-2*x);};
    // Even a vertical plate clears the rim and all waiting plates.
    const high=after[0].size[2]+Math.hypot(a.size[1],a.size[2])/2+3;
    const lift=ease(t/.18),drop=ease((t-.8)/.2),shift=ease((t-.44)/.36);
    const z=a.center[2]+lift*(high-a.center[2])+drop*(b.center[2]-high);
    const moving={...a,rotate:b.rotate*ease((t-(b.invert ? .44 : .18))/(b.invert ? .3 : .5)),
      center:[a.center[0]*(1-shift),a.center[1]*(1-shift),z]};
    if (b.invert) {
      const flip=Math.PI*ease((t-.18)/.26),c=Math.cos(flip),s=Math.sin(flip);
      const h=a.size[1]/2,r=a.size[2]/2;
      moving.v=a.v.map(([x,y,z])=>[x,h+(y-h)*c-(z-r)*s,r+(y-h)*s+(z-r)*c]);
    }
    parts[step]=moving;
    return parts;
  }

  const fields=[["side","Cells per side",5,8],["count","Layers including tray",3,5],["ways","Winning alignments",1,16]];
  engines.blackout={
    title:"Blackout",subtitle:"Block the light",fields,generationFields:fields,
    printFields:[["pitch","Hole spacing (mm)",7,11],["gap","Total tray play (mm)",.3,.7,.05],
      ["thickness","Plate thickness (mm)",2,3,.2]],
    defaults:(level,size)=>({side:6,count:4,ways:[16,8,4,1][level],pitch:[7,8,10][size],gap:.5,thickness:2.4}),
    limits:()=>({ways:{values:scores}}),
    solve,construct,pose,
    build(params,level,seed) {
      const layout=construct(params,seed),parts=BlackoutMesh.kit(layout,params);
      const {count,first}=solve(layout);
      if (!first || count!==params.ways) throw Error("The stack did not pass its alignment check.");
      const path=first.slice(1),total=8**path.length;
      const startText="Empty the tray. Turn and flip the loose plates to block every hole.";
      const winText="Look straight through the stack. All plates sit flat and no opening goes all the way through.";
      const walkthrough=guide(parts,layout,path,startText);
      return {layout,parts,walkthrough,path,startText,winText,setupText:startText,
        metric:[count,count===1?"winning alignment":"winning alignments"],secondary:[total,"possible alignments"],
        difficulty:{metric:"Winning alignments",value:count,unit:"of "+total},
        difficultyNote:"Fewer winning alignments at the same layer count gives a stricter target. Layer order makes no difference.",
        rules:"Use every plate. Turn or flip them in any order, then seat them flat inside the tray. Check for a clear view straight through a square. Ignore angled reflections or a glow through the material.",
        print:"Print all pieces flat in opaque material. Clear any strings from the windows. If you change the challenge, keep its matching pieces together.",
        solution:"Match the tray and loose plates to the Start pictures first.\n"+walkthrough.slice(1).map((s,i)=>(i+1)+". "+s.caption).join("\n")};
    }
  };
})();
