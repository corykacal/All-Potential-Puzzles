// research/false_twin.md — enumerate the 4 × 4 × 2 box, then solve axial assembly.
(() => {
  "use strict";
  const {engines,colors,random}=PuzzleLab, G=PuzzleGeometry;
  const box=[4,4,2], stride=[1,4,16], labels="ABCD";
  const bits=mask=>G.range(32).filter(i=>mask&(1<<i));
  const coords=i=>[i&3,(i>>2)&3,i>>4];

  // One 32-bit word is a full box. Grow connected placements in the box
  // itself, avoiding any catalog download or precomputed shape list.
  function grow() {
    let level=new Set(G.range(32).map(i=>1<<i));
    for (let n=1;n<8;n++) {
      const next=new Set();
      for (const m of level) {
        const border=((m&0x77777777)<<1)|((m&0xeeeeeeee)>>>1)|
          ((m&0x0fff0fff)<<4)|((m&0xfff0fff0)>>>4)|(m<<16)|(m>>>16);
        for (let s=border&~m;s;s&=s-1) next.add(m|(s&-s));
      }
      level=next;
    }
    return level;
  }

  // All 24 proper rotations. A reflected piece can be a different puzzle.
  function placements(mask) {
    const cells=bits(mask).map(coords), out=new Set();
    for (let a=0;a<3;a++) for (const sign of [-1,1]) {
      const b=(a+3+sign)%3, c=3-a-b;
      for (const u of [-1,1]) for (const v of [-1,1]) {
        const w=u*v*sign;
        const rot=cells.map(p=>[u*p[a],v*p[b],w*p[c]]);
        const {lo,size}=G.bounds(rot);
        if (size[2]>=2) continue;
        let shape=0;
        for (const [x,y,z] of rot) shape|=1<<(x-lo[0]+4*(y-lo[1])+16*(z-lo[2]));
        for (let z=0;z<2-size[2];z++) for (let y=0;y<4-size[1];y++)
          for (let x=0;x<4-size[0];x++) out.add(shape<<(x+4*y+16*z));
      }
    }
    return out;
  }

  function covers(group) {
    const found=[], byFirst=G.range(32).map(()=>[]), stack=[];
    for (const mask of group) byFirst[31-Math.clz32(mask&-mask)].push(mask);
    function search(free) {
      if (!free) { found.push(stack.slice()); return; }
      for (const mask of byFirst[31-Math.clz32(free&-free)]) {
        if ((free&mask)!==mask) continue;
        stack.push(mask);
        search(free^mask);
        stack.pop();
      }
    }
    search(-1);
    return found;
  }

  // blocking[d][S] is the union of all pieces strictly ahead of any cell
  // in S on an axis-d line, even across gaps left by a previous split.
  function solve(cover) {
    const occupant=[];
    cover.forEach((mask,i)=>{ for (const k of bits(mask)) occupant[k]=i; });
    const blocking=stride.map((step,d)=>{
      const ahead=new Int32Array(16);
      for (let i=0;i<32;i++) {
        const count=box[d]-coords(i)[d];
        for (let k=1;k<count;k++) ahead[1<<occupant[i]]|=1<<occupant[i+k*step];
      }
      for (let s=1;s<16;s++) ahead[s]=ahead[s&-s]|ahead[s&(s-1)];
      return ahead;
    });
    const plans=[];
    for (let u=1;u<=15;u++) {
      const best={cost:Infinity,steps:[],options:0,plans:0};
      plans[u]=best;
      if (!(u&(u-1))) { best.cost=0; best.plans=1; continue; }
      for (let s=(u-1)&u;s;s=(s-1)&u) {
        const t=u^s;
        const cost=Math.max(plans[s].cost,plans[t].cost,(s&(s-1))&&(t&(t-1))?2:1);
        if (!Number.isFinite(cost)) continue;
        for (let d=0;d<3;d++) {
          if (blocking[d][s]&t) continue;
          if (cost<best.cost) {
            best.cost=cost;
            best.steps=[...plans[s].steps,...plans[t].steps,[s,t,d]];
            best.options=0;
            best.plans=0;
          }
          if (cost===best.cost) {
            best.options++;
            // Each split fixes an axis and two independently assembled
            // groups. Reordering independent joins is the same plan.
            best.plans+=plans[s].plans*plans[t].plans;
          }
        }
      }
    }
    return {cover,...plans[15]};
  }
  // Adjacent cubes hide two unit faces. A tree of eight cubes exposes 34.
  function exposed(mask) {
    let faces=48;
    for (const i of bits(mask)) {
      const cell=coords(i);
      for (let d=0;d<3;d++) if (cell[d]+1<box[d] && (mask&(1<<(i+stride[d])))) faces-=2;
    }
    return faces;
  }

  let catalog;
  function census() {
    if (catalog) return catalog;
    const masks=grow(), out=[];
    for (const m of masks) {
      const group=placements(m);
      for (const p of group) masks.delete(p);
      const all=covers(group).map(solve);
      if (!all.length) continue;
      const cost=Math.min(...all.map(a=>a.cost));
      const viable=all.filter(a=>a.cost===cost && Number.isFinite(cost));
      const options=Math.max(0,...viable.map(a=>a.options));
      out.push({m,cost,faces:exposed(m),options,all,viable});
    }
    catalog=out;
    return out;
  }

  function layers(cover) {
    const grid=[];
    cover.forEach((m,i)=>{ for (const k of bits(m)) grid[k]=labels[i]; });
    // Read the box from above, with physical +Y towards the back.
    return [0,16].map(start=>[12,8,4,0].map(row=>grid.slice(start+row,start+row+4).join("")).join("\n"));
  }
  function assemblyGuide(answer,parts,pitch) {
    const name=mask=>bits(mask).map(i=>labels[i]).join("+");
    const stage=caption=>({caption,parts:parts.map(p=>({...p,center:p.center.slice()}))});
    const walkthrough=[stage("Orient the four copies as shown. Keep them apart and leave room to slide each one straight in.")];
    for (const [s,t,d] of answer.steps) {
      const swap=bits(s).length>bits(t).length;
      const moving=bits(swap?t:s), fixed=bits(swap?s:t), sign=swap?-1:1;
      const from=swap?["the left","the front","below"]:["the right","the back","above"];
      const caption="Hold "+name(swap?s:t)+". Slide "+name(swap?t:s)+" in from "+from[d]+".";

      // Back out each new join in ALL prior frames. Clear the full extent
      // of the two subassemblies, including their earlier assembly strokes.
      // More space vertically keeps stacked pieces legible in the tilted view.
      let distance=0;
      for (const frame of walkthrough) {
        const edge=(i,side)=>sign*frame.parts[i].center[d]+side*parts[i].size[d]/2;
        distance=Math.max(distance,Math.max(...fixed.map(i=>edge(i,1)))-Math.min(...moving.map(i=>edge(i,-1))));
      }
      distance+=pitch*(d===2?5:1.5);
      for (const frame of walkthrough) for (const i of moving) frame.parts[i].center[d]+=sign*distance;
      walkthrough.push(stage(caption));
    }
    const [low,high]=layers(answer.cover);
    const joins=walkthrough.slice(1).map(({caption},i)=>(i+1)+". "+caption);
    const solution="Bottom layer\n"+low+"\n\nTop layer\n"+high+
      "\n\nBoth viewed from above. The top row is the back. Orient the four copies as shown. "+
      "Make each join in open space. Hold joined groups together for later slides.\n"+joins.join("\n");
    return {walkthrough,solution};
  }

  // The specific handedness and pair-assemblable packing A from False Twin.
  const reference="01120133002312230332113210221003";
  const referenceCover=G.range(4).map(piece=>
    Array.from(reference).reduce((mask,ch,i)=>Number(ch)===piece?mask|(1<<i):mask,0));
  const classes=["Many openings","Few openings","Pair required","False Twin"];
  const complexity=["Any","24–30 faces","32 faces","34 faces"];
  const planFilter=["Any","Fewest","Most"];
  function inactive({assembly,surface}) {
    if (assembly===classes[3]) return ["surface","plans"];
    // Every 32-face pair packing has eight optimal plans.
    return assembly===classes[2] && surface===complexity[2]?["plans"]:[];
  }
  function select(params,seed) {
    const {assembly,surface,plans}=params;
    const hidden=inactive(params);
    const rng=random(seed);
    const candidates=[];
    for (const shape of census()) {
      if (!hidden.includes("surface") && surface!==complexity[0] &&
          surface!==complexity[shape.faces<=30?1:shape.faces===32?2:3]) continue;
      if (assembly===classes[2] && shape.cost!==2) continue;
      if ((assembly===classes[0] || assembly===classes[1]) &&
          (shape.cost!==1 || (shape.options>=6)!==(assembly===classes[0]))) continue;
      const covers=shape.viable.filter(a=>assembly===classes[3]?
        a.cover.every((m,i)=>m===referenceCover[i]):a.options===shape.options);
      if (covers.length) candidates.push({shape,covers});
    }
    if (!candidates.length) throw Error("No assembly fits that complexity. Select Any under exposed faces.");
    if (!hidden.includes("plans") && plans!==planFilter[0]) {
      const counts=candidates.flatMap(c=>c.covers.map(a=>a.plans));
      const target=plans===planFilter[1]?Math.min(...counts):Math.max(...counts);
      for (const c of candidates) c.covers=c.covers.filter(a=>a.plans===target);
    }
    // Choose a shape first to avoid oversampling pieces with many packings.
    const eligible=candidates.filter(c=>c.covers.length);
    const {shape,covers}=eligible[rng(eligible.length)];
    return {shape,answer:covers[rng(covers.length)]};
  }

  engines.blocks={
    title:"Interlocks",subtitle:"Pack four solids",census,inactive,
    fields:[["assembly","Assembly",classes],["surface","Exposed faces",complexity],
      ["plans","Assembly plans",planFilter]],
    printFields:[["pitch","Cube width (mm)",8,24,0.5],["gap","Part gap (mm)",0.2,1,0.05]],
    defaults:(level,size)=>({assembly:classes[level],surface:"Any",plans:"Any",pitch:[10,14,19][size],gap:0.4}),
    build(params,level,seed) {
      const {pitch,gap}=params;
      const {shape,answer}=select(params,seed);
      let support=false;
      const pieces=answer.cover.map(mask=>bits(mask).map(coords));
      const parts=pieces.map((cells,i)=>{
        const {lo,hi}=G.bounds(cells);
        const center=box.map((n,d)=>(lo[d]+hi[d]+1-n)*pitch/2);
        // Turn over the print pose for maximum bed contact. This is a
        // half-turn about X, not a change of the part's handedness.
        const invert=cells.filter(c=>c[2]).length>4;
        const pose=invert?cells.map(([x,y,z])=>[x,3-y,1-z]):cells;
        if (pose.some(([x,y,z])=>z && !pose.some(([a,b,c])=>a===x && b===y && !c))) support=true;
        return G.part(labels[i],G.blocks(pose,pitch,gap),colors[i],center,0,invert);
      });
      return {parts,layout:{pieces,faces:shape.faces},planCount:answer.plans,
        metric:[answer.options,answer.options===1?"first split":"first splits"],
        secondary:[answer.cost===2?"Pair":"Single","group needed"],
        rules:"Fit four copies into a 4 × 4 × 2 block. Orient pieces freely before each join, then slide straight along one axis. Support groups by hand. First splits count ways to start taking this packing apart on a best plan. "+
          (answer.cost===2?"Every complete axial plan needs a pair against a pair.":"This packing can come apart one piece at a time.")+
          " This packing has "+answer.plans+" optimal assembly "+(answer.plans===1?"plan.":"plans.")+
          " Changing the order of independent joins counts once. Each copy exposes "+shape.faces+" unit faces before assembly.",
        print:"Print all four copies or print one four times. Keep their handedness. "+
          (support?"Use removable supports beneath overhangs and clean contact faces before assembly.":"Each upper cube sits on a lower cube in the print pose.")+
          " Nominal gap between neighbors is "+gap+" mm. Check the fit without forcing the pieces.",
        startText:"Start with the four identical pieces apart. Turn each piece to line it up before sliding it into place.",
        winText:"Fit all four pieces into a solid block four cubes wide, four deep and two high. All six faces should be flat.",
        ...assemblyGuide(answer,parts,pitch),path:answer.steps};
    }
  };
})();
