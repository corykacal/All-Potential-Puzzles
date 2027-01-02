// research/puzzles/false_twin.md — enumerate the 4 × 4 × 2 box, then solve axial assembly.
(() => {
  "use strict";
  const {engines,colors,random}=PuzzleLab, G=PuzzleGeometry;
  const box=[4,4,2], stride=[1,4,16], labels="ABCDEFGHIJKL";
  const palette=[...colors,"#967049","#57bccc","#be4970","#b3ae41"];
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
      return ahead;
    });
    return {cover,...solveGroups(blocking,4)};
  }
  function solveGroups(blocking,n) {
    const full=(1<<n)-1;
    const sizes=new Uint8Array(full+1);
    for (let s=1;s<=full;s++) {
      sizes[s]=1+sizes[s&(s-1)];
      for (const ahead of blocking) ahead[s]=ahead[s&-s]|ahead[s&(s-1)];
    }
    // Only visit groups reachable by a clear split. The full subset
    // search takes O(3^n) in the worst case, so cap the kit at 12 pieces.
    const plans=[];
    function plan(u) {
      if (plans[u]) return plans[u];
      const best={cost:Infinity,steps:[],options:0,plans:0};
      plans[u]=best;
      if (!(u&(u-1))) { best.cost=0; best.plans=1; return best; }
      for (let s=(u-1)&u;s;s=(s-1)&u) {
        const t=u^s;
        const small=Math.min(sizes[s],sizes[t]);
        if (small>best.cost) continue;
        for (let d=0;d<3;d++) {
          if (blocking[d][s]&t) continue;
          const left=plan(s), right=plan(t);
          const cost=Math.max(left.cost,right.cost,small);
          if (!Number.isFinite(cost)) continue;
          if (cost<best.cost) {
            best.cost=cost;
            best.steps=[...left.steps,...right.steps,[s,t,d]];
            best.options=0;
            best.plans=0;
          }
          if (cost===best.cost) {
            best.options++;
            // Each split fixes an axis and two independently assembled
            // groups. Reordering independent joins is the same plan.
            best.plans+=left.plans*right.plans;
          }
        }
      }
      return best;
    }
    return plan(full);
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

  // Grow two combs from opposite faces. Each column consists of a low
  // prefix and high suffix. Each comb's strips overlap at the back edge
  // from layer to layer, keeping each piece face-connected.
  function partition(dims,count,rng) {
    let d=rng(2);
    if (2*dims[1-d]<count && dims[d]>dims[1-d]) d=1-d;
    const [w,h,zmax]=[dims[d],dims[1-d],dims[2]];
    const first=Math.floor(count/2), pieces=G.range(count).map(()=>[]);
    const widths=G.range(h*zmax).map(()=>1+rng(w-1));
    const split=1+rng(w-2);
    widths[0]=split;
    widths[h]=split+1;
    function strips(n,offset) {
      // If there are more strips than rows, stack two bands that slide
      // apart vertically after the combs separate. Each band then needs
      // at most three rows, even in a twelve-piece kit.
      if (n>h) {
        const middle=Math.floor(zmax/2), half=Math.floor(n/2);
        const bottom=strips(half,offset), top=strips(n-half,offset+half);
        return z=>z<middle?bottom(z):top(z-middle);
      }
      const cuts=G.range(n+1).map(i=>Math.floor(i*h/n));
      return z=>{
        const prev=cuts.slice();
        for (let i=1;i<n;i++) {
          const k=cuts[i]+rng(3)-1;
          if (k>cuts[i-1] && k<cuts[i+1] && (!z || (k>prev[i-1] && k<prev[i+1]))) cuts[i]=k;
        }
        return G.range(h).map(y=>offset+cuts.findIndex(t=>t>y)-1);
      };
    }
    const lower=strips(first,0), upper=strips(count-first,first);
    const owners=new Map(), seams=[];
    // Moving one tooth changes two volumes without disturbing the outer
    // faces. This avoids a kit of identical copies even for two pieces.
    const total=widths.reduce((a,b)=>a+b,0);
    if (total*count===w*h*zmax*first) widths[1]+=widths[1]===1?1:-1;
    for (let z=0;z<zmax;z++) {
      const a=lower(z),b=upper(z);
      for (let y=0;y<h;y++) {
        const low=a[y], high=b[y];
        let edge=widths[z*h+y];
        // Even a strip spanning just one row in a single layer needs
        // two cubes. The opposite strip always has room since w >= 4.
        if (zmax<4 && count>2*h) {
          if (low!==a[y-1] && low!==a[y+1]) edge=Math.max(edge,2);
          if (high!==b[y-1] && high!==b[y+1]) edge=Math.min(edge,w-2);
        }
        for (let x=0;x<w;x++) {
          const id=x<edge?low:high, k=x+16*y+256*z;
          owners.set(k,id);
          if (y && id===owners.get(k-16)+1 && id!==first) seams.push(k);
        }
      }
    }
    // A transverse seam can also have teeth. Move a boundary cube to
    // its face neighbor only if its original piece stays connected.
    // The strip order along each transverse line is preserved, so each
    // comb can still separate sideways once the two combs are apart.
    const sizes=G.range(count).map(()=>0);
    for (const i of owners.values()) sizes[i]++;
    for (let n=seams.length;n>0;n--) {
      const j=rng(n), k=seams[j];
      seams[j]=seams[n-1];
      const a=owners.get(k-16), b=owners.get(k);
      if (a+1!==b || b===first || !rng(3)) continue;
      const cell=rng(2)?k:k-16, from=owners.get(cell), to=from===a?b:a;
      if (sizes[from]<=2) continue;
      const adjacent=[1,-1,16,-16,256,-256].map(i=>cell+i).filter(i=>owners.get(i)===from);
      if (adjacent.length>1) {
        const seen=new Set([adjacent[0]]);
        for (const p of seen) {
          for (const step of [1,-1,16,-16,256,-256]) {
            const q=p+step;
            if (q!==cell && owners.get(q)===from) seen.add(q);
          }
          if (adjacent.every(i=>seen.has(i))) break;
        }
        if (!adjacent.every(i=>seen.has(i))) continue;
      }
      owners.set(cell,to);
      sizes[from]--;
      sizes[to]++;
    }
    for (const [k,id] of owners) {
      const x=k&15,y=(k>>4)&15,z=k>>8;
      pieces[id].push(d?[y,x,z]:[x,y,z]);
    }
    return pieces;
  }

  // Recompute every obstruction from occupied cells, independently of
  // the construction. The chosen plan may be easier than separating combs.
  function solveBox(dims,pieces) {
    const [w,h,z]=dims, step=[1,w,w*h], owners=new Int8Array(w*h*z).fill(-1);
    const index=([x,y,k])=>x+w*(y+h*k);
    for (const [i,cells] of pieces.entries()) for (const p of cells) {
      if (owners[index(p)]!==-1) throw Error("Overlapping block cells.");
      owners[index(p)]=i;
    }
    if (owners.includes(-1)) throw Error("Incomplete block.");
    const blocking=step.map((stride,d)=>{
      const ahead=new Int32Array(1<<pieces.length);
      for (const [i,cells] of pieces.entries()) for (const p of cells)
        for (let k=1;k<dims[d]-p[d];k++) ahead[1<<i]|=1<<owners[index(p)+k*stride];
      return ahead;
    });
    const answer=solveGroups(blocking,pieces.length);
    if (answer.steps.length!==pieces.length-1) throw Error("No complete axial assembly plan.");
    return answer;
  }
  function customBox({width,depth,height,count},level,seed) {
    const dims=[width,depth,height], rng=random(seed);
    // Expert searches twice as many packings for a harder group split.
    const choices=G.range(level===3?18:9).map(()=>{
      const pieces=partition(dims,count,rng);
      return {dims,pieces,answer:solveBox(dims,pieces)};
    });
    // More required groups and fewer first splits give a stricter target. Players have not rated these.
    choices.sort((a,b)=>a.answer.cost-b.answer.cost || b.answer.options-a.answer.options);
    return level===3?choices.at(-1):choices[level*4];
  }

  function layers(pieces,[w,h,n]) {
    const grid=G.range(n).map(()=>G.range(h).map(()=>[]));
    pieces.forEach((cells,i)=>{ for (const [x,y,z] of cells) grid[z][h-1-y][x]=labels[i]; });
    return grid.map((layer,i)=>(i===0?"Bottom layer":i===n-1?"Top layer":"Layer "+(i+1))+
      "\n"+layer.map(row=>row.join("")).join("\n")).join("\n\n");
  }
  function assemblyGuide(answer,parts,pitch,pieces,dims) {
    const name=mask=>bits(mask).map(i=>labels[i]).join("+");
    const stage=caption=>({caption,parts:parts.map(p=>({...p,center:p.center.slice()}))});
    const walkthrough=[stage("Orient the pieces as shown. Keep them apart and leave room to slide each one straight in.")];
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
    const joins=walkthrough.slice(1).map(({caption},i)=>(i+1)+". "+caption);
    const solution=layers(pieces,dims)+
      "\n\nView each layer from above. The top row is the back. Orient the pieces as shown. "+
      "Make each join in open space. Hold joined groups together for later slides.\n"+joins.join("\n");
    return {walkthrough,solution};
  }

  // The specific handedness and pair-assemblable packing A from False Twin.
  const reference="01120133002312230332113210221003";
  const referenceCover=G.range(4).map(piece=>
    Array.from(reference).reduce((mask,ch,i)=>Number(ch)===piece?mask|(1<<i):mask,0));
  const classes=["Many openings","Few openings","Pair required","False Twin","Custom box"];
  const boxFields=[["count","Piece count",2,labels.length],
    ["width","Width (cells)",4,10],["depth","Depth (cells)",4,10],["height","Height (cells)",2,8]];
  const complexity=["Any","24–30 faces","32 faces","34 faces"];
  const planFilter=["Any","Fewest","Most"];
  const surfaceClass=shape=>complexity[shape.faces<=30?1:shape.faces===32?2:3];
  function matches(shape,assembly) {
    if (!shape.viable.length) return false;
    if (assembly===classes[2]) return shape.cost===2;
    if (assembly===classes[3]) return true; // Match the reference cover in select().
    return shape.cost===1 && (shape.options>=6)===(assembly===classes[0]);
  }
  // Assembly is the parent control. Keep it unrestricted, then offer only
  // surface classes represented by a solvable shape in that population.
  function limits({assembly}) {
    if (assembly===classes[3] || assembly===classes[4]) return {};
    const available=new Set(census().filter(s=>matches(s,assembly)).map(surfaceClass));
    return {surface:{values:complexity.filter((v,i)=>i===0 || available.has(v))}};
  }
  function inactive({assembly,surface}) {
    if (assembly===classes[4]) return ["surface","plans"];
    const hidden=boxFields.map(f=>f[0]);
    if (assembly===classes[3]) return [...hidden,"surface","plans"];
    // Every 32-face pair packing has eight optimal plans.
    return assembly===classes[2] && surface===complexity[2]?[...hidden,"plans"]:hidden;
  }
  function select(params,seed) {
    const {assembly,surface,plans}=params;
    const hidden=inactive(params);
    const rng=random(seed);
    const candidates=[];
    for (const shape of census()) {
      if (!matches(shape,assembly)) continue;
      if (!hidden.includes("surface") && surface!==complexity[0] && surface!==surfaceClass(shape)) continue;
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
    const answer=covers[rng(covers.length)];
    return {shape,answer,dims:box,pieces:answer.cover.map(mask=>bits(mask).map(coords))};
  }

  engines.blocks={
    title:"Interlocks",subtitle:"Pack solid blocks",census,inactive,limits,
    fields:[["assembly","Assembly",classes],["surface","Exposed faces",complexity],
      ["plans","Assembly plans",planFilter],...boxFields],
    printFields:[["pitch","Cube width (mm)",8,24,0.5],["gap","Part gap (mm)",0.2,1,0.05]],
    // The census gives strictly fewer first splits on the same four-copy
    // target: 6–18, 4, 2, 1. The pair classes at the last two levels have
    // eight and one optimal plans respectively. Custom boxes stay separate.
    defaults:(level,size)=>({assembly:classes[Math.min(level,2)],surface:"Any",
      plans:level===3?"Fewest":level===2?"Most":"Any",
      ...(level===3?{width:8,depth:8,height:5,count:10}:{width:5,depth:5,height:3,count:5}),
      pitch:[10,14,22][size],gap:0.4}),
    build(params,level,seed) {
      const {pitch,gap}=params;
      const custom=params.assembly===classes[4];
      const {shape,answer,dims,pieces}=custom?customBox(params,level,seed):select(params,seed);
      let support=false;
      const parts=pieces.map((cells,i)=>{
        const {lo,hi}=G.bounds(cells);
        const center=dims.map((n,d)=>(lo[d]+hi[d]+1-n)*pitch/2);
        // Turn over the print pose for maximum bed contact. This is a
        // half-turn about X, not a change of the part's handedness.
        const invert=cells.filter(c=>c[2]===hi[2]).length>cells.filter(c=>c[2]===lo[2]).length;
        const pose=invert?cells.map(([x,y,z])=>[x,dims[1]-1-y,dims[2]-1-z]):cells;
        const occupied=new Set(pose.map(p=>p.join()));
        if (pose.some(([x,y,z])=>z && !occupied.has([x,y,z-1].join()))) support=true;
        return G.part(labels[i],G.bevel(G.blocks(pose,pitch,gap),undefined,undefined,.6),palette[i],center,0,invert);
      });
      const common={parts,metric:[answer.options,answer.options===1?"first split":"first splits"],
        print:(custom?"Print one of each piece. The optional solution shows the layers. ":"Print all four copies or print one four times. Keep their handedness. ")+
          (support?"Use removable supports beneath overhangs and clean contact faces before assembly.":"Each upper cube sits on a lower cube in the print pose.")+
          " Nominal gap between neighbors is "+gap+" mm. Check the fit without forcing the pieces.",
        ...assemblyGuide(answer,parts,pitch,pieces,dims),path:answer.steps};
      if (custom) {
        const target=dims.join(" × ");
        return {...common,layout:{pieces,box:dims},
          secondary:[answer.cost,"group size"],
          rules:"Join all "+pieces.length+" pieces into a "+target+" block. Use the different shapes in this set. Turn them freely before each join, then slide straight along one axis. "+
            "Group size measures the smallest number of pieces you must move together at the hardest join for this packing. First splits count ways to start taking it apart with that limit.",
          startText:"Lay out one of each part. Leave room to join groups by sliding them together.",
          winText:"Make a solid "+target+" block with all six faces flat and no missing cells."};
      }
      return {...common,layout:{pieces,faces:shape.faces},planCount:answer.plans,
        difficulty:{value:answer.options,unit:"first splits",metric:"Available openings"},
        secondary:[answer.cost===2?"Pair":"Single","group needed"],
        rules:"Fit four copies into a 4 × 4 × 2 block. Orient pieces freely before each join, then slide straight along one axis. Support groups by hand. First splits count ways to start taking this packing apart on a best plan. "+
          (answer.cost===2?"Every complete axial plan needs a pair against a pair.":"This packing can come apart one piece at a time.")+
          " This packing has "+answer.plans+" optimal assembly "+(answer.plans===1?"plan.":"plans.")+
          " Changing the order of independent joins counts once. Each copy exposes "+shape.faces+" unit faces before assembly.",
        startText:"Start with the four identical pieces apart. Turn each piece to line it up before sliding it into place.",
        winText:"Fit all four pieces into a solid block four cubes wide, four deep and two high. All six faces should be flat."};
    }
  };
})();
