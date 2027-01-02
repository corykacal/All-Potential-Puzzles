// Crossgrain. The integer fit test, nominal dimensions and transfer bound
// are derived in research/puzzles/comb_puzzle.md. All coordinates here are in mm.
(() => {
  "use strict";
  const G=PuzzleGeometry, {engines,colors,dark,random}=PuzzleLab;
  const letters="ABCDEFGHI", reference=[
    "313333 311212 133312 132312", "313333 313332 133232 133232",
    "311132 313322 132223 131112", "312233 313332 133312 133232",
    "311112 313322 132223 131112", "313332 312132 132223 131122",
    "312221 312322 131322 133232", "313122 311112 131111 132122",
    "311211 313232 131111 133232"
  ].map(row=>row.split(" "));
  function profilesFor(seed) {
    // Reflect the assignment in tile coordinates, renaming tiles to keep
    // the same front reset. After turnover the reflection axes exchange.
    // Permute lanes in pairs of opposing edges. Preserve the first two
    // lanes, which make every mixed-face contact impossible.
    const axis=(seed+2)%4, pick=random(seed);
    const order=[0,1].map(()=>{
      const a=[2,3,4,5];
      if (seed!==42) for (let i=a.length-1;i>0;i--) {
        const j=pick(i+1);
        [a[i],a[j]]=[a[j],a[i]];
      }
      return a;
    });
    return reference.map((_,i)=>{
      const x=i%3, y=Math.floor(i/3);
      const edges=reference[(axis&1?2-x:x)+3*(axis&2?2-y:y)];
      return edges.map((_,d)=>{
        const source=axis&(d%2?1:2)?d^2:d;
        return (d<2?"31":"13")+order[d%2].map(j=>edges[source][j]).join("");
      });
    });
  }

  // Exhaust both possible faces of every unused tile in every cell.
  // The diagonal turnover maps N,E,S,W to W,S,E,N, without reversing lanes.
  function solve(profiles) {
    const faces=profiles.concat(profiles.map(p=>p.slice().reverse()));
    function contacts(d,limit) {
      return faces.map(a=>faces.map(b=>Array.from(a[d]).every((digit,i)=>
        Number(digit)+Number(b[d^2][i])<=limit)));
    }
    const right=contacts(1,4), down=contacts(2,5), board=[], solutions=[];
    function search(cell,used) {
      if (cell===9) {
        solutions.push(board.map(i=>letters[i%9]).join(""));
        return;
      }
      for (let i=0;i<18;i++) {
        const bit=1<<(i%9);
        if (used&bit || cell%3 && !right[board[cell-1]][i] ||
            cell>=3 && !down[board[cell-3]][i]) continue;
        board[cell]=i;
        search(cell+1,used|bit);
      }
    }
    search(0,0);
    if (solutions.length!==2 || solutions[0]!==letters) throw Error("Expected two complete assemblies.");
    return solutions;
  }

  const neighbors=G.range(9).map(i=>G.range(9).filter(j=>
    Math.abs(i%3-j%3)+Math.abs(Math.floor(i/3)-Math.floor(j/3))===1));
  function transfer(goal) {
    // Each tile must leave and return. Search for a witness using exactly
    // these 18 operations. Front and back subsets each fit by construction.
    // The second back insertion requires its own vacancy plus at least
    // three empty outside neighbors of the pair. Four off is optimal.
    const state=Array(9).fill(0), failed=new Set(), steps=[];
    function find(off) {
      if (steps.length===18) return true;
      const key=state.join("");
      if (failed.has(key)) return false;
      for (let cell=8;cell>=0;cell--) {
        const lift=state[cell]===0;
        const tile=lift?letters[cell]:goal[cell];
        if (lift?off===4:state[cell]===2 || steps.length<4 ||
            !state[letters.indexOf(tile)] || neighbors[cell].some(j=>state[j]===0)) continue;
        steps.push({tile,cell,lift});
        state[cell]++;
        if (find(off+(lift?1:-1))) return true;
        state[cell]--;
        steps.pop();
      }
      failed.add(key);
      return false;
    }
    if (!find(0)) throw Error("No optimal four-tile transfer.");
    return steps;
  }

  // Each quadrilateral has a central fan or an annulus around a registered
  // bore. Divide the annulus on the four cardinal radii. Adjacent panels
  // share their edges, including where each post meets the base.
  function panel(corners,hole,cap,edge) {
    const center=[0,1].map(k=>corners.reduce((sum,v)=>sum+v[k],0)/4);
    const ring=hole && G.circle(hole[2]).map(([x,y])=>[hole[0]+y,hole[1]-x]);
    corners.forEach((a,i)=>{
      const b=corners[(i+1)%4];
      edge(a,b,ring?ring[18*i]:center);
      if (ring) for (let j=18*i;j<18*i+18;j++) cap(b,ring[(j+1)%72],ring[j]);
    });
    return ring;
  }
  // Millimeters cut from the post tips and from both mouths of every bore.
  // The lower mouth keeps a flared first layer out of the sliding fit.
  const bevel=.4;
  const resize=(ring,[x,y,r],to)=>ring.map(([u,v])=>[x+(u-x)*to/r,y+(v-y)*to/r]);
  const box=(x,y,u,v)=>[[x,y],[u,y],[u,v],[x,v]];
  function stock(scale,height) {
    const mesh=G.extrude([],height);
    const at=([x,y],z)=>[x*scale,y*scale,z];
    const top=(a,b,c)=>mesh.tri(at(a,height),at(b,height),at(c,height));
    const bottom=(a,b,c)=>mesh.tri(at(c,0),at(b,0),at(a,0));
    const wall=(a,b,z=0,h=height)=>mesh.quad(at(a,z),at(b,z),at(b,h),at(a,h));
    return {mesh,at,top,bottom,wall};
  }
  const site=i=>[46.8*(i%3-1),49.2*(1-Math.floor(i/3))];
  function tray(s,floor) {
    const {mesh,at,top,bottom,wall}=stock(s,floor), h=floor+4*s;
    const xs=[-75,-23.4,23.4,75], ys=[-77,-24.6,24.6,77];
    function edge(a,b,c) {
      top(a,b,c);
      if (a[0]===b[0] && Math.abs(a[0])===75 || a[1]===b[1] && Math.abs(a[1])===77) {
        wall(a,b);
        bottom(a,b,[0,0]);
      }
    }
    for (let i=0;i<9;i++) {
      const [x,y]=site(i), j=i%3, k=2-Math.floor(i/3);
      for (const d of [-1,1]) {
        const hole=[x+10*d,y-10*d,d===-1?3:2];
        const region=box(d<0?xs[j]:x,ys[k],d<0?x:xs[j+1],ys[k+1]);
        const ring=panel(region,hole,top,edge);
        // A beveled tip finds the bore without catching its edge.
        const tip=resize(ring,hole,hole[2]-bevel/s);
        ring.forEach((a,n)=>{
          const m=(n+1)%ring.length, b=ring[m];
          wall(a,b,floor,h-bevel);
          mesh.quad(at(a,h-bevel),at(b,h-bevel),at(tip[m],h),at(tip[n],h));
          mesh.tri(at(tip[n],h),at(tip[m],h),at(hole,h));
        });
      }
    }
    return G.part("Tray",mesh,dark,[0,0,h/2]);
  }

  // Reuse the engraving on two central patches. The underside reads upright
  // after the diagonal flip. An underline distinguishes faces.
  function engrave(mesh,id,s,h) {
    const patch=G.rectangle(12,12);
    const part=G.part("Patch",G.loft([patch,0],[patch,4]),dark,[0,0,2]);
    const rows=PuzzleLettering.raster(id);
    for (const back of [false,true]) {
      const width=rows[0].length, gap=".".repeat(width);
      const marks=back?[...rows,gap,gap,"#".repeat(width)]:rows;
      const {v,f}=engraveBottom(part,marks,1,.6);
      const point=([x,y,z])=>back?[(y-6)*s,(6-x)*s,z]:[(x-6)*s,(6-y)*s,h-z];
      for (const tri of f) if (tri.every(i=>v[i][2]<1)) mesh.tri(...tri.map(i=>point(v[i])));
    }
  }
  function piece(profiles,i,s,{gap,floor}) {
    const h=4*s, {mesh,at,top,bottom,wall}=stock(s,h);
    const cap=(a,b,c)=>{top(a,b,c);bottom(a,b,c);};
    function edge(a,b,c) {
      const dx=Math.sign(b[0]-a[0]), dy=Math.sign(b[1]-a[1]);
      const side=dx===0 && Math.abs(a[0])===18?(dy>0?1:3):
        dy===0 && Math.abs(a[1])===18?(dx>0?2:0):-1;
      if (side<0) return cap(a,b,c);
      const along=dx?0:1, dir=dx||dy;
      let previous=a;
      for (let j=0;j<6;j++) {
        const lane=dir*(dx?1:-1)>0?j:5-j;
        const distance=(-10+4*lane)*(dx?1:-1);
        if ((distance-a[along])*dir<=0 || (distance-b[along])*dir>=0) continue;
        const length=2.4*Number(profiles[side][lane]);
        const point=(t,r)=>[dx?distance+t*dir:a[0]+dy*r,dy?distance+t*dir:a[1]-dx*r];
        const p=point(-1.3,0), q=point(1.3,0), u=point(-1.3,length), v=point(1.3,length);
        cap(previous,p,c); wall(previous,p);
        cap(p,q,c); cap(p,u,v); cap(p,v,q);
        wall(p,u); wall(u,v); wall(v,q);
        previous=q;
      }
      cap(previous,b,c); wall(previous,b);
    }
    // Exterior seams end between lanes. Interior seams bound the 12 mm
    // patch, keeping the lettering clear of the two through-holes.
    const cuts=[-18,-6,6,18];
    for (let x=0;x<3;x++) for (let y=0;y<3;y++) {
      if (x===1 && y===1) continue;
      const corners=box(cuts[x],cuts[y],cuts[x+1],cuts[y+1]).map(([u,v])=>[
        Math.abs(v)===18 && Math.abs(u)===6?4*Math.sign(u):u,
        Math.abs(u)===18 && Math.abs(v)===6?4*Math.sign(v):v
      ]);
      const hole=x+y===2?[(x-1)*10,(y-1)*10,(x===0?3:2)+(gap/2+bevel)/s]:null;
      const mouth=panel(corners,hole,cap,edge);
      if (mouth) {
        const bore=resize(mouth,hole,hole[2]-bevel/s);
        mouth.forEach((p,j)=>{
          const k=(j+1)%mouth.length;
          mesh.quad(at(mouth[k],0),at(p,0),at(bore[j],bevel),at(bore[k],bevel));
          wall(bore[k],bore[j],bevel,h-bevel);
          mesh.quad(at(bore[k],h-bevel),at(bore[j],h-bevel),at(p,h),at(mouth[k],h));
        });
      }
    }
    engrave(mesh,letters[i],s,h);
    // G.part uses the bounding-box center. Asymmetric teeth put that
    // center slightly off the diagonal through the pair of pins.
    const {lo,hi}=G.bounds(mesh.v);
    const offset=[(lo[0]+hi[0])/2,(lo[1]+hi[1])/2];
    const [x,y]=site(i), center=[x*s+offset[0],y*s+offset[1],floor+h/2];
    return {...G.part("Tile "+letters[i],mesh,colors[i]||"#cc924f",center),offset};
  }

  function guide(parts,steps,s,floor) {
    const reserve=Array(4).fill(null), current=parts.slice();
    const startText="Orient each post pair with the large post at top left. Seat A B C / D E F / G H I in rows from top to bottom, plain letters up.";
    const winText="Seat all nine tiles with the underlined letters up. Every tile changes position and no two former neighbors share an edge.";
    const walkthrough=[{parts:current.slice(),caption:startText}];
    for (const {tile,cell,lift} of steps) {
      const index=letters.indexOf(tile)+1, p=parts[index], [u,v]=p.offset;
      const slot=reserve.indexOf(lift?null:tile);
      reserve[slot]=lift?tile:null;
      const [x,y]=site(cell);
      const center=lift?[(slot-1.5)*54*s+u,-106*s+v,2*s]:
        [x*s-v,y*s-u,floor+2*s];
      current[index]={...p,center,invert:!lift,rotate:lift?0:-Math.PI/2};
      const where="row "+(1+Math.floor(cell/3))+", column "+(1+cell%3);
      const action=lift?"Lift "+tile+" from "+where+".":"Flip "+tile+" so the underline shows. Seat it in "+where+".";
      const off=reserve.filter(Boolean).length;
      walkthrough.push({parts:current.slice(),caption:action+" "+(off?off+" of 4 off the tray.":"All nine fit. Solved!")});
    }
    const solution=walkthrough.slice(1).map((step,i)=>(i+1)+". "+step.caption).join("\n");
    return {walkthrough,startText,winText,solution};
  }

  // Carry by the diagonal through the bores. Lift clear of all posts
  // before translating and allow room for the full swept tile radius.
  function pose(result,step,t) {
    const end=result.walkthrough[step].parts;
    if (!step || t>=1) return end;
    const start=result.walkthrough[step-1].parts;
    if (t<=0) return start;
    const parts=start.slice(), i=start.findIndex((p,j)=>p!==end[j]);
    const a=start[i], b=end[i], [u,v]=a.offset;
    function ease(lo,hi) {
      const x=Math.max(0,Math.min(1,(t-lo)/(hi-lo)));
      return x*x*(3-2*x);
    }
    const f=ease(.22,.78), angle=b.invert?Math.PI*f:0;
    const c=Math.cos(angle), d=Math.sin(angle)*Math.SQRT1_2;
    const h=start[0].size[2]+result.recipe.params.pitch*(b.invert?1:.22);
    const center=[a.center[0]-u,a.center[1]-v].map((x,k)=>
      x*(1-f)+f*(b.center[k]-(b.invert?[-v,-u]:[u,v])[k]));
    center.push(a.center[2]+(h-a.center[2])*ease(0,.22)+(b.center[2]-h)*ease(.78,1));
    const half=a.size.map(x=>x/2);
    const points=a.v.map(([x,y,z])=>{
      x+=u-half[0]; y+=v-half[1]; z-=half[2];
      const along=(x-y)/2, across=(x+y)*c/2-z*d;
      return [half[0]+along+across,half[1]-along+across,half[2]+(x+y)*d+z*c];
    });
    parts[i]={...a,v:points,center};
    return parts;
  }

  engines.comb={
    title:"Crossgrain",subtitle:"Turn all nine tiles",fields:[],pose,
    frameParts:r=>r.walkthrough[4].parts,
    printFields:[["pitch","Tile body width (mm)",30,48],["gap","Bore allowance (mm)",.15,.6,.01],
      ["floor","Base thickness (mm)",2.4,4,.2]],
    defaults:(level,size)=>({pitch:[30,36,42][size],gap:.5,floor:3}),
    build(params,level,seed) {
      const {pitch,gap,floor}=params, s=pitch/36;
      const profiles=profilesFor(seed), solutions=solve(profiles), steps=transfer(solutions[1]);
      const parts=[tray(s,floor),...profiles.map((p,i)=>piece(p,i,s,params))];
      return {parts,layout:{profiles,solutions,steps},...guide(parts,steps,s,floor),
        metric:[steps.length,"lifts + placements"],secondary:[4,"tiles off at most"],
        rules:"Turn every tile over and find the other complete fit. Lift or place one tile at a time. Keep at most four off the tray, including any in your hand. Match both posts and lower each tile flat. Never force the teeth.",
        print:"Print the tray posts up and all nine tiles flat, plain letters up. Keep tiles from one seed together. The tray works with any seed at the same tile body width. Bore diameters exceed post diameters by "+gap.toFixed(2)+" mm. Test one tile on both faces, remove first-layer flare and check for play. Fit assumes accurate registration. This design awaits a physical print test."};
    }
  };
})();
