// CAGEBALL: tip a cage until the eight chunks inside make one ball.
//
// Cells 0 to 7 are the box, cell = x + 2y + 4z. Cell 8 is the porch, next to cell 1.
// Chunk k belongs in cell k. A state lists the chunk in every cell, -1 for the empty one.
// One move is one tip: every chunk that can slide that way slides one cell.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.CageballMesh) require("./cageball-mesh.js");
  const M=CageballMesh,cells=[...Array.from({length:8},(_,i)=>[i&1,i>>1&1,i>>2&1]),[2,0,0]];
  const tips=[["+x",[1,0,0],"right side, the side with the porch"],["-x",[-1,0,0],"left side"],["+y",[0,1,0],"back"],["-y",[0,-1,0],"front"],["+z",[0,0,1],"lid"],["-z",[0,0,-1],"feet"]];
  const goal=[0,1,2,3,4,5,6,7,-1],at=c=>cells.findIndex(q=>q.every((v,i)=>v===c[i]));

  // next[cell][d] is the cell a chunk slides to, or -1 at a wall.
  const next=cells.map(c=>tips.map(([,v])=>at(c.map((q,k)=>q+v[k]))));
  // Tip once. The line of chunks behind the empty cell moves up, and the empty cell runs to its far end.
  function tip(state,d) {
    const s=state.slice(),moved=[]; let gap=s.indexOf(-1);
    for (;;) {
      const from=next.findIndex(n=>n[d]===gap); if (from<0) break;
      moved.push({chunk:s[from],from,to:gap}); s[gap]=s[from]; s[from]=-1; gap=from;
    }
    return {state:s,moved};
  }
  const code=s=>s.reduce((n,c)=>n*9+c+1,0);
  // Every arrangement that tipping the finished ball can reach, with the fewest tips out and the fewest tips home.
  function explore() {
    const list=[goal],ids=new Map([[code(goal),0]]),out=[0],to=[];
    for (let i=0;i<list.length;i++) for (let d=0;d<6;d++) {
      const {state,moved}=tip(list[i],d); let j=i;
      if (moved.length) { const k=code(state); j=ids.get(k); if (j===undefined) { ids.set(k,j=list.length); list.push(state); out.push(out[i]+1); } }
      to.push(j);
    }
    const back=list.map(()=>[]); to.forEach((j,e)=>{ const i=Math.floor(e/6); if (i!==j) back[j].push(e); });
    const home=new Int16Array(list.length).fill(-1),queue=[0]; home[0]=0;
    for (const j of queue) for (const e of back[j]) { const i=Math.floor(e/6); if (home[i]<0) { home[i]=home[j]+1; queue.push(i); } }
    return {list,to,out,home,ids};
  }
  // Shortest way home from state i, as tip ids.
  function route(g,i) {
    const r=[]; while (i) { const d=[0,1,2,3,4,5].find(d=>g.home[g.to[6*i+d]]===g.home[i]-1); r.push(tips[d][0]); i=g.to[6*i+d]; }
    return r;
  }
  function setup(g,i) {
    const r=[]; while (i) { const e=g.to.findIndex((j,e)=>j===i && g.out[Math.floor(e/6)]===g.out[i]-1); r.unshift(tips[e%6][0]); i=Math.floor(e/6); }
    return r;
  }
  const settled=s=>s.reduce((n,c,i)=>n+(c===i?1:0),0);

  let known=null; const graph=()=>known||=explore();
  // A start that is the asked number of tips from home.
  function make(want,seed) {
    const rand=PuzzleLab.random(seed),g=graph();
    // Of all starts that far out, take one where the pieces of the face lie on top or in the porch, and few chunks are at home.
    const messy=s=>settled(s)-2*[4,5,6,7].filter(k=>s.indexOf(k)>3 && s[k]!==k).length;
    let picks=g.list.map((_,i)=>i).filter(i=>g.home[i]===want); const least=Math.min(...picks.map(i=>messy(g.list[i])));
    picks=picks.filter(i=>messy(g.list[i])<=least+1);
    const i=picks[rand(picks.length)];
    return {start:g.list[i],g,i,far:Math.max(...g.home),average:g.home.reduce((a,b)=>a+b,0)/g.list.length};
  }

  function build(params,level,seed) {
    const {start,g,i,far,average}=make(params.tips,seed),c=params.clearance,p=M.pitch(c),G=PuzzleGeometry;
    const centre=k=>cells[k].map(x=>(x+.5)*p),where=s=>s.reduce((o,c,k)=>{ if (c>=0) o[c]=k; return o; },[]);
    const mid=m=>{ const b=G.bounds(m.v); return b.lo.map((x,k)=>x+b.size[k]/2); },one=M.chunk(),box=M.cage(c),top=M.lid(c),from=where(start);
    const parts=[G.part("Cage",box,PuzzleLab.dark,mid(box)),G.part("Lid",top,"#d5e6ef",mid(top)),
      ...from.map((cell,k)=>{ const {rotate,invert}=M.stand(cells[k]); // The four upper chunks carry the eyes and the mouth.
        return {...G.part("Chunk "+(k+1),k<4?one:M.chunk(M.mark(cells[k][0],cells[k][1])),PuzzleLab.colors[0],centre(cell),rotate,invert),shape:k<4?"chunk":"face"+k}; })];
    const name=k=>"Chunk "+(k+1),shift=(k,cell,d=[0,0,0])=>{ const a=centre(cell),b=centre(from[k]); return {dx:a[0]-b[0]+d[0],dy:a[1]-b[1]+d[1],dz:a[2]-b[2]+d[2]}; };
    const pose=s=>Object.fromEntries(where(s).map((cell,k)=>[name(k),shift(k,cell)])),along=(d,far)=>tips[d][1].map(x=>x*far);
    const plural=n=>n+(n===1?" chunk slides":" chunks slide");
    const rig={
      start,solution:route(g,i),won:s=>s.every((c,k)=>c===goal[k]),pose,
      moves:s=>tips.flatMap(([id,,side],d)=>{ const r=tip(s,d); return r.moved.length?[{id,to:r.state,say:"Tip it onto its "+side+". "+plural(r.moved.length)+".",
        path:[{},Object.fromEntries(r.moved.map(m=>[name(m.chunk),shift(m.chunk,m.to)]))]}]:[]; }),
      blocked:s=>{
        const list=[],cell=where(s),gap=s.indexOf(-1);
        // Every chunk pushed every way that its cell does not allow: walls, windows, other chunks.
        cell.forEach((a,k)=>tips.forEach(([id],d)=>{ if (next[a][d]!==gap) list.push({id:name(k)+" "+id,path:[{},{[name(k)]:shift(k,a,along(d,p))}]}); }));
        // Two chunks racing for the empty cell from two sides, and a chunk that follows one stuck half-way.
        const in2=tips.map((_,d)=>next.findIndex(n=>n[d]===gap)).map((a,d)=>({a,d})).filter(q=>q.a>=0);
        in2.forEach((u,n)=>{ in2.slice(n+1).forEach(v=>list.push({id:"race "+tips[u.d][0]+tips[v.d][0],dense:true,path:[{},{[name(s[u.a])]:shift(s[u.a],u.a,along(u.d,(u.d^1)===v.d?.6*p:p/3)),[name(s[v.a])]:shift(s[v.a],v.a,along(v.d,(u.d^1)===v.d?.6*p:p/3))}]}));
          tips.forEach((_,d)=>{ const b=next.findIndex(n=>n[d]===u.a); if (b<0 || b===gap || d===u.d) return; const half={[name(s[u.a])]:shift(s[u.a],u.a,along(u.d,p/2))};
            list.push({id:"follow "+tips[u.d][0]+tips[d][0],path:[half,{[name(s[b])]:shift(s[b],b,along(d,p))}]}); }); });
        list.push({id:"lift the lid",path:[{},{Lid:{dz:8}}]},{id:"lid left",path:[{},{Lid:{dx:-8}}]},{id:"lid back",path:[{},{Lid:{dy:8}}]});
        return list;
      },
      built:()=>parts.map(q=>PuzzleRig.posed(q,pose(goal)[q.name])),
      press:{"Lid|Cage":.62},grip:{"Chunk*":"tip"},show:{start:{...pose(start),Lid:false},win:{...pose(goal),Lid:false}} // the lid is clear
    };
    const n=rig.solution.length,mix=setup(g,i),words=Object.fromEntries(tips.map(t=>[t[0],t[2].split(",")[0]]));
    const result={layout:{start},parts,rig,path:rig.solution,
      startText:"A broken face. Flat sides with rings belong inside the ball.",winText:"The face is whole again, and the porch is empty.",
      setupText:"Build the whole ball, close the lid, then tip the cage onto these sides in turn: "+mix.map(x=>words[x]).join(", ")+". Or tip it about as you like for a surprise start.",
      metric:[n,n===1?"tip":"tips"],secondary:[8,"chunks"],
      difficulty:{metric:"tips",value:n,unit:"tips"},difficultyNote:"The fewest tips from this start. The furthest start in this cage is "+far+" tips from home and the average is "+average.toFixed(0)+".",
      rules:"Tip the cage onto any of its six sides. Chunks slide into the empty cell and stop. Chunks never turn.",
      print:"Print the cage standing on its floor and eight chunks on a flat ringed face. No supports. Cut the lid from 2 mm clear sheet, or print it in clear plastic. Paint the eyes and the mouth black.",
      solution:rig.solution.map(x=>words[x]).join(", "),reusable:true,count:g.list.length,far,average,mix};
    result.walkthrough=PuzzleRig.walkthrough(parts,rig,{start:result.startText,end:result.winText});
    return result;
  }
  PuzzleLab.engines.cageball={
    title:"Cageball",subtitle:"Mend the broken face",
    fields:[["tips","Fewest tips",3,20]],
    printFields:[["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:level=>({tips:[6,11,15,18][level],clearance:.35}),
    build,
    page:{
      note:"A smiling ball has fallen to pieces in its box. Tip the box until the face is whole.",
      steps:()=>["Build the ball in the cage, face up, and slide the clear lid shut until it clicks.","Tip it about to scramble it. Nothing has to come apart.","Tip it onto any side. Chunks slide into the empty cell.","Done when the face is whole and the porch is empty."],
      info:r=>r.metric[0]+" tips · 8 chunks",
      kit:()=>"Nothing. Every start uses the same cage, lid and eight chunks."
    }
  };
  globalThis.Cageball={cells,tips,goal,next,tip,explore,graph,route,setup,make,settled};
})();
