// Three rule sets on one six-place board. See research/puzzles/exchange.md.
(() => {
  "use strict";
  const G=PuzzleGeometry, {engines,colors,dark,random}=PuzzleLab;
  const names=["A1","A2","A3","B1","B2","B3"];
  const start=7, goal=56, rules=["Open","Shell","Restricted"];
  const single=x=>!(x&(x-1));
  function legal(mask,rule) {
    const a=mask&7,b=mask>>3;
    return mask>0 && mask<=63 && (rule==="Open" || (rule==="Shell"?mask!==63:
      !a || !b || single(a)&&single(b)));
  }
  function solve(rule,seed=42,from=start) {
    if (!rules.includes(rule)) throw Error("Choose Open, Shell or Restricted.");
    if (!Number.isInteger(from) || !legal(from,rule)) throw Error("Start with a legal peg position.");
    // Count shortest suffixes. The seed chooses a witness by rank and
    // never changes the board, the distances or the number of solutions.
    const queue=[goal], depth=[], ways=[];
    depth[goal]=0; ways[goal]=1;
    for (const at of queue) for (let i=0;i<6;i++) {
      const to=at^(1<<i);
      if (!legal(to,rule)) continue;
      if (depth[to]===undefined) {
        depth[to]=depth[at]+1;
        ways[to]=0;
        queue.push(to);
      }
      if (depth[to]===depth[at]+1) ways[to]+=ways[at];
    }
    const states=[from], path=[];
    let rank=random(seed)(ways[from]);
    while (states.at(-1)!==goal) {
      const at=states.at(-1);
      for (let i=0;i<6;i++) {
        const to=at^(1<<i);
        if (depth[to]!==depth[at]-1) continue;
        if (rank>=ways[to]) { rank-=ways[to]; continue; }
        states.push(to); path.push(i); break;
      }
    }
    return {states,path,count:ways[from]};
  }

  // Cut rectangular wells and windows and raise locating posts on a
  // common grid. Each boundary vertex belongs to a single indexed shell.
  function panel(w,h,z,features,labels) {
    const v=[],f=[],ids=new Map();
    function index(...p) {
      const q=p.map(x=>Math.round(x*1e6)/1e6), key=q.join();
      if (!ids.has(key)) ids.set(key,v.push(q)-1);
      return ids.get(key);
    }
    function quad(a,b,c,d) { f.push([a,b,c],[a,c,d]); }
    function cuts(axis,span) {
      const xs=[-span/2,span/2];
      for (const rect of [...features,...labels])
        xs.push(rect[axis]-rect[axis+2]/2,rect[axis]+rect[axis+2]/2);
      return [...new Set(xs.map(x=>Math.round(x*1e6)/1e6))].sort((a,b)=>a-b);
    }
    const xs=cuts(0,w),ys=cuts(1,h);
    const inside=(x,y)=>r=>Math.abs(x-r[0])<r[2]/2 && Math.abs(y-r[1])<r[3]/2;
    const heights=xs.slice(1).map((x,i)=>ys.slice(1).map((y,j)=>
      features.find(inside((x+xs[i])/2,(y+ys[j])/2))?.[4]??z));
    heights.forEach((row,i)=>row.forEach((high,j)=>{
      if (!high) return;
      const x=xs[i],u=xs[i+1],y=ys[j],t=ys[j+1];
      const corners=[[x,y],[u,y],[u,t],[x,t]];
      quad(...corners.map(p=>index(...p,0)).reverse());
      if (!labels.some(inside((x+u)/2,(y+t)/2))) quad(...corners.map(p=>index(...p,high)));
      [row[j-1],heights[i+1]?.[j],row[j+1],heights[i-1]?.[j]].forEach((lo=0,k)=>{
        if (lo>=high) return;
        const m=(k+1)%4;
        quad(index(...corners[k],lo),index(...corners[m],lo),index(...corners[m],high),index(...corners[k],high));
      });
    }));
    // Inlay each legend flush with the surrounding surface. Match every
    // perimeter subdivision to the grid, and retain only the engraved cap.
    for (const [cx,cy,width,height,text,pixel] of labels) {
      const within=(xs,c,d)=>xs.map(x=>x-c).filter(x=>Math.abs(x)<=d/2+1e-6);
      const X=within(xs,cx,width), Y=within(ys,cy,height);
      const ring=[...X.slice(0,-1).map(x=>[x,Y[0]]), ...Y.slice(0,-1).map(y=>[X.at(-1),y]),
        ...X.slice(1).reverse().map(x=>[x,Y.at(-1)]), ...Y.slice(1).reverse().map(y=>[X[0],y])];
      const patch=G.part(text,G.loft([ring,0],[ring,1]),dark,[0,0,0]);
      const cap=engraveFloor(patch,PuzzleLettering.raster(text),pixel,.5);
      for (const face of cap.f) if (face.every(i=>cap.v[i][2]>0))
        f.push(face.map(i=>{
          const [x,y,d]=cap.v[i];
          return index(x+cx-width/2,y+cy-height/2,z+d-1);
        }));
    }
    return {v,f};
  }
  function board(p,gap) {
    const features=[];
    for (const side of [1,-1]) {
      // At minimum pitch and maximum play there is still a 0.8 mm web
      // between the outermost pocket and the nearest locating post.
      for (const lane of [-1,0,1])
        features.push([lane*p,side*.85*p,.72*p+gap,1.26*p+gap,3]);
      for (const lane of [-1.5,1.5])
        features.push([lane*p,side*1.01*p,.16*p,.16*p,11.8]);
    }
    // One tactile V on the far rim, three on the near rim. Add grid
    // breaks at the slopes before lowering the lip, leaving the wells clear.
    const marks=[[0,1],[-7,-1],[0,-1],[7,-1]];
    for (const [x,side] of marks) for (const a of [-1,1])
      features.push([x+a*1.1,side*(2*p-1.6),2.2,3.2,6.2]);
    const mesh=panel(4*p,4*p,6.2,features,[]);
    for (const v of mesh.v) if (v[2]===6.2 && marks.some(([x,side])=>v[0]===x && v[1]===side*2*p))
      v[2]-=1.6;
    return mesh;
  }
  function tile(p) {
    // Center the loft on the thumb grip, which lies inside the base too.
    const body=inset=>G.rectangle(.72*p-2*inset,1.26*p-2*inset,1.8-inset)
      .map(([x,y])=>[x,y+.32*p]);
    const grip=inset=>G.rectangle(.32*p-2*inset,.32*p-2*inset,1.25-inset);
    return G.bevel(G.loft([body(0),0],[body(0),4.4],[body(.6),5],[grip(0),5],
      [grip(0),10.5],[grip(.5),11]));
  }
  function gauge(p,label) {
    const cuts=[];
    function window(x,y,width) { cuts.push([x*p,y*p,width,width,0]); }
    // Each of the three registration positions selects a different central
    // witness. The offset posts key the ON side toward the center stripe.
    for (let lane=-2;lane<=2;lane++) {
      if (label==="ANY" || lane===0 && label==="ONE") window(lane,-.32,.32*p+2.4);
      if (lane!==0 || label==="ZERO") window(lane,.32,.32*p+2.4);
    }
    for (let lane=-2.5;lane<=2.5;lane++) window(lane,.16,.16*p+1.2);
    return panel(5.4*p,1.32*p,3.2,cuts,[[0,0,.60*p,.18*p,label,.44]]);
  }
  function kit(p,gap) {
    const parts=[G.part("Board",board(p,gap),dark,[0,0,5.9])], thumb=tile(p);
    names.forEach((name,i)=>parts.push(G.part(name,thumb,i<3?colors[0]:colors[2],
      [(i%3-1)*p,(i<3 ? .85 : -.85)*p,8.5])));
    const one=gauge(p,"ONE");
    ["ANY","ZERO","ONE A","ONE B"].forEach((name,i)=>{
      const shape=i<2?gauge(p,name):one;
      parts.push(G.part(name,shape,colors[[1,4,3,3][i]],[6.6*p,(1.5-i)*1.48*p,1.6]));
    });
    return parts;
  }

  const openCheck="Place ANY over either row with an inward peg. Align the middle opening with that peg.";
  const mixedCheck="For two active rows, seat a ONE bar on each row with its middle opening over the inward peg.";
  function solutionText(path) {
    return "Columns run left to right. Turn "+path.map(i=>names[i]).join(", then ")+".";
  }

  // In Restricted the third turn brings one B peg in. The fourth
  // takes the last A peg out. This pair determines the component under
  // legal adjacent swaps (research/spaces/face_swaps.md). The two turns on
  // either side may each be reversed independently.
  function handoffs(result) {
    if (result.recipe.params.rule!=="Restricted") return [];
    const pairs=[];
    for (const a of [0,1,2]) for (const b of [3,4,5]) {
      const first=[0,1,2].filter(i=>i!==a), last=[3,4,5].filter(i=>i!==b);
      const orders=[];
      for (const prefix of [first,first.slice().reverse()])
        for (const suffix of [last,last.slice().reverse()]) {
          const path=[...prefix,b,a,...suffix];
          orders.push({path,label:path.map(i=>names[i]).join(" ")});
        }
      pairs.push({label:names[a]+" + "+names[b],orders});
    }
    return pairs;
  }
  // The walkthrough is a view of the same kit. Preserve the original
  // recipe and the identity of every printable part, including its label.
  function previewOrder(result,order) {
    const {pitch,rule}=result.recipe.params;
    const path=order.path, states=[start];
    if (rule!=="Restricted" || path.length!==6) throw Error("Choose a Restricted solution.");
    for (const i of path) {
      const next=states.at(-1)^(1<<i);
      if (!Number.isInteger(i) || i<0 || i>5 || !legal(next,rule)) throw Error("Invalid peg turn.");
      states.push(next);
    }
    if (states.at(-1)!==goal) throw Error("The selected turns do not finish the puzzle.");
    const walkthrough=guide(result.parts,{states,path},pitch,rule,result.startText);
    walkthrough[3].caption+=" Only "+names[path[3]]+" and "+names[path[2]]+
      " should point inward, one in each row.";
    return {...result,path,layout:{...result.layout,states},walkthrough,solution:solutionText(path)};
  }
  function guide(parts,{states,path},p,rule,startText) {
    const steps=[{parts,state:start,caption:startText}];
    const move=(i,part,state,caption,check=false)=>{
      const next=steps.at(-1).parts.slice();
      next[i]=part;
      steps.push({parts:next,state,caption,check,duration:check?1550:1150});
    };
    let shown=false;
    path.forEach((i,j)=>{
      const state=states[j+1], part=parts[1+i];
      const action=(state>>i)&1?"inward":"outward";
      move(1+i,{...part,rotate:Math.PI},state,"Turn "+names[i]+" so its peg points "+action+".");
      if (shown || !(state&7) || !(state>>3)) return;
      shown=true;
      const gauges=rule==="Restricted"?[9,10]:[7];
      gauges.forEach((id,bank)=>{
        const col=G.range(3).find(x=>state&(1<<(bank*3+x)));
        const center=[(col-1)*p,(bank?-.85:.85)*p,9.6];
        const caption=id===7?openCheck+(rule==="Shell"?" Also point to one outward peg.":""):
          "Check row "+(bank?"B":"A")+" with ONE. Align its middle hole with "+names[bank*3+col]+".";
        move(id,{...parts[id],center,rotate:bank*Math.PI},state,caption,true);
      });
      for (const id of gauges.reverse()) move(id,parts[id],state,
        "Lift "+parts[id].name+" straight off the pegs and set it aside.",true);
    });
    return steps;
  }
  // The optional bars only verify a resting state. The six tile turns
  // and the original full-kit recipe stay identical with or without them.
  function byEye(result) {
    const walkthrough=result.walkthrough.filter(step=>!step.check)
      .map(step=>({...step,parts:step.parts.slice(0,7)}));
    return {...result,walkthrough};
  }
  function pose(result,step,t) {
    const now=result.walkthrough[step];
    if (!step || t>=1) return now.parts;
    const prev=result.walkthrough[step-1].parts;
    if (t<=0) return prev;
    const ease=x=>{ const u=Math.min(1,Math.max(0,x)); return u*u*(3-2*u); };
    const u=ease((t-.25)*2), lift=ease(4*Math.min(t,1-t));
    return now.parts.map((q,i)=>{
      const a=prev[i];
      if (a===q || i<=6 && a.rotate===q.rotate) return q;
      const center=a.center.map((x,k)=>x+(q.center[k]-x)*u);
      const high=i<=6?22:20;
      center[2]=high+(1-lift)*((t<.5?a:q).center[2]-high);
      return {...q,center,rotate:a.rotate+(q.rotate-a.rotate)*u};
    });
  }
  const fields=[["rule","Transfer rule",rules]];
  engines.toggles={
    title:"Toggles",subtitle:"Turn all six pegs away",fields,generationFields:fields,
    printFields:[["pitch","Tile pitch (mm)",20,26],["gap","Tile play (mm)",.3,.8,.05]],
    defaults:(level,size)=>({rule:level?"Restricted":"Open",pitch:[20,22,26][size],gap:.5}),
    legal,solve,pose,handoffs,previewOrder,byEye,
    build({rule,pitch,gap},level,seed) {
      const answer=solve(rule,seed), {count,path,states}=answer;
      const parts=kit(pitch,gap), restricted=rule==="Restricted";
      const startText="Keep the three notches near you. Start with all six pegs toward you. A peg facing the other row is on.";
      const winText="All six pegs point away from you after six turns. Only the near row is on.";
      const check=restricted?"For a single active row, align the middle opening of ANY with one inward peg and center ZERO on the opposite row. "+mixedCheck:
        openCheck+(rule==="Shell"?" Also point to at least one outward peg before placing the bar.":"");
      return {parts,layout:{start,goal,states,count},path,metric:[path.length,"turns"],secondary:[count,"shortest orders"],
        startText,winText,setupText:startText,walkthrough:guide(parts,answer,pitch,rule,startText),
        rules:"Row A is farthest from you. Row B is nearest. Count columns 1 to 3 from the left. Lift one tile, turn it halfway and return it to the same pocket. Never turn everything off. "+
          (restricted?"If both rows are on, each must have exactly one inward peg. ":
            rule==="Shell"?"Never turn everything on either. ":"Any nonempty selection works. ")+
          "Check by eye after each turn. If you printed the optional bars, you can also check the fit. "+check+" Hold the label face up, upright for A and upside down for B. Fit the small holes over both board posts so the bar sits flat. Remove all bars before turning again. Checks cost no turns.",
        print:"Print the tray and six identical tiles flat. This seven-piece set plays all three rules. The four checking bars are optional. If you print them later, use the same tile pitch.",
        solution:solutionText(path)};
    }
  };
})();
