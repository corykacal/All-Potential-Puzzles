// research/observation/diagnosis.md. A player's route must defeat every possible ghost.
(() => {
  "use strict";
  const G=PuzzleGeometry, {engines,colors,random}=PuzzleLab;

  function tracks({n,rise,direction},seed) {
    const flip=direction==="Seeded"?random(seed)(2)===1:direction==="Mirror";
    const levels=6+rise;
    return [[3,2,5,1],[4,...Array(n).fill([2,3]).flat(),1,3,2],[3,2]].map(turns=>{
      const row=[0];
      for (const stop of [...turns.map(v=>v+rise),levels]) {
        while (row.at(-1)!==stop) row.push(row.at(-1)+Math.sign(stop-row.at(-1)));
      }
      return flip?row.reverse().map(v=>levels-v):row;
    });
  }

  // Breadth first on actual A/B positions and the SET of surviving ghost
  // positions. A rejected word can finish several beats after the first jam.
  // Paths store the two zero-based indices and surviving mask AFTER each beat.
  function solve([a,b,g],reject=true) {
    const mask=[];
    g.forEach((h,i)=>{ mask[h]=(mask[h]||0)|(1<<i); });
    const queue=[{state:[0,0,1]}], seen=new Set(["0,0,1"]);
    for (const node of queue) {
      const [i,j,m]=node.state;
      if (i===a.length-1 && j===b.length-1) {
        if ((m===0)!==reject) continue;
        const path=[];
        for (let v=node;v.prev;v=v.prev) path.push(v.state);
        return path.reverse();
      }
      for (const x of [i+1,i-1]) for (const y of [j+1,j-1]) {
        if (a[x]===undefined || a[x]!==b[y]) continue;
        const bits=((m<<1)|(m>>>1)) & mask[a[x]];
        if (!bits && !reject) continue;
        const state=[x,y,bits], key=state.join();
        if (seen.has(key)) continue;
        seen.add(key);
        queue.push({state,prev:node});
      }
    }
    throw Error("These tracks cannot separate the two routes.");
  }

  // Pixel strokes are at least 1 mm wide. Solid margins surround every
  // raised digit. Each panel contributes cap faces and any exposed step.
  const digits=["75557","22222","71747","71717","55711","74717","74757","71111","75757"];
  const lift=0.8, margin=1.2, strokes=[1.05,1.6,1.05,1.6,1.05];
  const legend=2*margin+strokes.reduce((a,b)=>a+b,0);
  function rail(row,p,r,floor) {
    const v=[],f=[],ids=new Map(),edges=new Map();
    function index(x,y,z) {
      const pt=[x,y,z].map(t=>Math.round(t*1e6)/1e6),key=pt.join();
      if (!ids.has(key)) { ids.set(key,v.length); v.push(pt); }
      return ids.get(key);
    }
    function wall(i,j,h,z) {
      const a=index(...v[i].slice(0,2),h), b=index(...v[j].slice(0,2),h);
      const c=index(...v[j].slice(0,2),z), d=index(...v[i].slice(0,2),z);
      f.push([a,b,c],[a,c,d]);
    }
    function panel(poly,raised=false) {
      const z=floor+(raised?lift:0);
      const bot=poly.map(pt=>index(...pt,0)), top=poly.map(pt=>index(...pt,z));
      for (let k=2;k<poly.length;k++) f.push([top[0],top[k-1],top[k]],[bot[0],bot[k],bot[k-1]]);
      bot.forEach((i,k)=>{
        const j=bot[(k+1)%bot.length],key=j+","+i,prev=edges.get(key);
        if (!prev) { edges.set(i+","+j,z); return; }
        edges.delete(key);
        if (prev<z) wall(i,j,prev,z);
        if (prev>z) wall(j,i,z,prev);
      });
    }

    row.forEach((height,i)=>{
      const x=(i+.5)*p, y=p/2;
      const xs=[-y,-1.95,-.9,.9,1.95,y].map(d=>x+d);
      let t=-y;
      [margin,...strokes,margin].forEach((dy,j)=>{
        const bits=Number(digits[height][j-1]||0);
        for (let k=0;k<5;k++) {
          const l=xs[k],h=xs[k+1];
          panel([[l,t-dy],[h,t-dy],[h,t],[l,t]],k>0 && k<4 && (bits&(8>>k)));
        }
        t-=dy;
      });
      // A low skyline gives a second cue to the direction of the next step.
      const crown=[0,1,1,1,1,0].map(b=>y+1+b*height*.72);
      for (let k=0;k<5;k++) {
        const l=xs[k],h=xs[k+1];
        panel([[l,y],[h,y],[h,crown[k+1]],[l,crown[k]]]);
      }
      // Join the through-socket to the square perimeter. Match all of the
      // perimeter's split edges exactly to the digit and neighboring cells.
      const loop=[...xs.map(u=>[u,-y]),[x+y,0],...xs.slice().reverse().map(u=>[u,y]),[x-y,0]];
      loop.forEach((a,k)=>{
        const b=loop[(k+1)%loop.length];
        const alpha=Math.atan2(a[1],a[0]-x), beta=Math.atan2(b[1],b[0]-x);
        const angle=(beta-alpha+G.tau)%G.tau, steps=Math.ceil(angle/(G.tau/36));
        const at=u=>[x+r*Math.cos(u),r*Math.sin(u)];
        let prev=at(alpha);
        for (let j=1;j<=steps;j++) {
          const next=at(alpha+angle*j/steps);
          panel([a,next,prev]);
          prev=next;
        }
        panel([a,b,prev]);
      });
    });
    for (const [key,z] of edges) {
      const [i,j]=key.split(",").map(Number);
      wall(i,j,0,z);
    }
    return {v,f};
  }

  function guide(rows,path) {
    const jam=1+path.findIndex(v=>!v[2]);
    const steps=path.map(([x,y,m],i)=>{
      const [a,b]=i?path[i-1]:[0,0];
      const g=G.range(rows[2].length).filter(j=>m&(1<<j)).map(j=>j+1);
      return String(i+1).padStart(3)+"   "+(x>a?"R":"L")+" "+(y>b?"R":"L")+"    "+rows[0][x]+
        "    "+(g.join("+")|| (i+1===jam?"out":"-"));
    });
    return "R and L mean one hole right or left. G lists all possible ghost holes, counting from 1 on the left. "+
      "The last ghost vanishes on beat "+jam+". Finish the route even after it vanishes.\n\n"+
      "Beat  A B  Digit  G\n"+steps.join("\n");
  }

  engines.ghost={
    title:"Ghost", subtitle:"Lose your shadow", solve,
    fields:[["n","Extra bends on B (pairs)",0,4],["rise","Extra levels",0,2],
      ["direction","Track direction",["Seeded","Forward","Mirror"]],
      ["pitch","Hole spacing (mm)",7.5,10,.5],["diameter","Peg diameter (mm)",3.2,4,.2],
      ["gap","Socket gap per side (mm)",.25,.5,.05],["floor","Rail thickness (mm)",2.4,4,.2]],
    defaults:(level,size)=>({n:[0,1,2][level],rise:0,direction:"Seeded",
      pitch:[7.5,8.5,9.5][size],diameter:3.6,gap:.35,floor:3.2}),
    build(params,level,seed) {
      const {pitch:p,diameter,gap,floor}=params,rows=tracks(params,seed);
      const path=solve(rows),safe=solve(rows,false),last=rows[0].at(-1);
      const width=Math.max(...rows.map(r=>r.length))*p;
      const spacing=p+legend+1+last*.72+6, parts=[];
      const names=["A","B","G"],body=7,pegHeight=body+floor-.5;
      const peg=G.peg(p*.39,diameter/2,body,pegHeight);
      rows.forEach((row,i)=>{
        const railMesh=rail(row,p,diameter/2+gap,floor),y=(1-i)*spacing;
        const {lo,hi}=G.bounds(railMesh.v);
        parts.push(G.part("Rail "+names[i],railMesh,colors[[1,2,4][i]],
          [(row.length*p-width)/2,y+(hi[1]+lo[1])/2,(floor+lift)/2]));
        parts.push(G.part("Pawn "+names[i],peg,colors[i===2?7:0],
          [(p-width)/2,y,floor+body-pegHeight/2],0,true));
      });
      parts.push(G.part("Spare G",peg,colors[7],[(rows[2].length+1)*p-width/2,-spacing,pegHeight/2]));
      const word=route=>"0"+route.map(([x])=>rows[0][x]).join("");
      return {parts,layout:{rows,word:word(path),accepted:word(safe)},path,
        metric:[path.length,"beats"],secondary:[safe.length,"with ghost"],
        diagrams:[rows.map((row,i)=>names[i]+"  "+row.join("")).join("\n"),
          "Start on 0\nFinish A and B on "+last+"\nLeave G empty"],
        rules:"Set A, B and G on their leftmost 0. Keep one spare ghost off the board. Each beat, move A and B one hole each, left or right independently, to equal digits. Now mark every G hole one step from either old ghost position that shows that digit. Use both ghosts if needed. If no hole matches, remove both for good. Finish A and B on "+last+" with G empty. A jam alone does not count.",
        print:"Print flat with supports off. The rail digits face up. Print pawns on their wide ends, then flip them into the sockets. Arrange the rows as shown, with G the short row. Use a contrasting pen on the raised digits if helpful. Count adjacent holes only. Players enforce the moves.",
        solution:guide(rows,path)+"\n\nCommon digits\n"+word(path)+"\n\nFor comparison, a shortest escape the ghost CAN follow takes "+
          safe.length+" beats.\n"+word(safe)};
    }
  };
})();
