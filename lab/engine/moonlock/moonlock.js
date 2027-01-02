// Moonlock. Six bitten moons lean over the edge of a loose lid.
//
// Rule. Moon i has six rim places, each bitten or whole. Two neighbours overlap, so
// at least one of them must show the other a bite. A moon turns only while both of its
// neighbours show it a bite. The lid comes out when all six show it a bite.
// Positions: turns[i] counts clicks clockwise from 0 to 5. Seen from moon i at
// turn t, bite k faces the lid when k = 3+t, the next moon clockwise when k = 4+t and
// the one before when k = 2+t, all modulo six.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab, N=6**6, pow=[1,6,36,216,1296,7776], six=[0,1,2,3,4,5];
  const PREV=1,LID=2,NEXT=4;
  const views=bites=>six.map(t=>(bites[(2+t)%6]?PREV:0)|(bites[(3+t)%6]?LID:0)|(bites[(4+t)%6]?NEXT:0));
  const code=turns=>turns.reduce((s,t,i)=>s+t*pow[i],0), turnsOf=s=>six.map(i=>Math.floor(s/pow[i])%6);
  const before=i=>(i+5)%6, after=i=>(i+1)%6;
  const free=(V,o,i)=>!!(V[before(i)][o[before(i)]]&NEXT) && !!(V[after(i)][o[after(i)]]&PREV);
  const legal=(V,o)=>six.every(i=>(V[i][o[i]]&NEXT) || (V[after(i)][o[after(i)]]&PREV));
  const open=(V,o)=>six.every(i=>V[i][o[i]]&LID);

  // Distance in turns from every position to the nearest open flower. One turn is any
  // number of clicks of one moon.
  const dist=new Int8Array(N), queue=new Int32Array(N);
  function explore(V) {
    dist.fill(-1); let n=0,h=0; const o=[0,0,0,0,0,0];
    const goals=V.map(v=>six.filter(t=>v[t]&LID));
    (function pick(i) { if (i===6) { if (legal(V,o)) { const s=code(o); dist[s]=0; queue[n++]=s; } return; } for (const t of goals[i]) { o[i]=t; pick(i+1); } })(0);
    while (h<n) {
      const s=queue[h++],d=dist[s]+1; let q=s; for (let i=0;i<6;i++) { o[i]=q%6; q=(q-o[i])/6; }
      for (let i=0;i<6;i++) if ((V[(i+5)%6][o[(i+5)%6]]&NEXT) && (V[(i+1)%6][o[(i+1)%6]]&PREV))
        for (let t=0,u=s-o[i]*pow[i];t<6;t++,u+=pow[i]) if (dist[u]<0) { dist[u]=d; queue[n++]=u; }
    }
    return {count:n,deepest:n?dist[queue[n-1]]:-1};
  }
  function route(V,start) {        // shortest, by walking down the distances
    const o=[...start],list=[]; let d=dist[code(o)];
    while (d>0) {
      let best=null;
      for (const i of six) if (free(V,o,i)) for (const k of [1,-1,2,-2,3]) {
        const t=(o[i]+k+6)%6, s=code(o)+(t-o[i])*pow[i];
        if (dist[s]===d-1 && (!best || Math.abs(k)<Math.abs(best.k))) best={i,k,t};
      }
      o[best.i]=best.t; list.push({i:best.i,k:best.k}); d--;
    }
    return list;
  }
  // Lazy players. greedy: show the lid a bite whenever some free moon can, else turn
  // any free moon at random. Returns the middle number of turns over some games.
  function lazy(V,start,rand,greedy,games=41,cap=3000) {
    const runs=[];
    for (let g=0;g<games;g++) {
      const o=[...start]; let n=0,last=-1;
      while (n<cap && !open(V,o)) {
        let f=six.filter(i=>free(V,o,i)); if (f.length>1) f=f.filter(i=>i!==last);
        const good=greedy?f.filter(i=>!(V[i][o[i]]&LID) && V[i].some(v=>v&LID)):[];
        const i=(good.length && rand(4)?good:f)[rand(good.length && f.length?Math.min(good.length,f.length):f.length)]??f[0];
        const to=six.filter(t=>t!==o[i] && (!good.includes(i) || V[i][t]&LID)); o[i]=to[rand(to.length)]; last=i; n++;
      }
      runs.push(n);
    }
    return runs.sort((a,b)=>a-b)[games>>1];
  }

  // ---- Generator ----
  // [fewest, most turns, moons free on average, sets to compare]
  const levels=[[4,6,2.2,1],[7,8,2.2,3],[10,11,2,3],[13,15,1.9,2]];
  function search(lo,hi,loose,want,seed) {
    const rand=random(seed); let best=null,good=0;
    for (let tries=0;tries<4000;tries++) {
      const moons=six.map(()=>{ for (;;) { const b=six.map(()=>rand(2)),n=b.reduce((x,y)=>x+y); if (n>1 && n<5) return b; } });
      const V=moons.map(views), {count,deepest}=explore(V);
      if (deepest<lo || deepest>hi) continue;
      let f=0; const o=[0,0,0,0,0,0];
      for (let k=0;k<count;k+=7) { let s=queue[k]; for (let i=0;i<6;i++) { o[i]=s%6; s=(s-o[i])/6; } for (let i=0;i<6;i++) if (free(V,o,i)) f++; }
      f/=Math.ceil(count/7);
      if (f<loose-(tries>1500?.5:0)) continue;
      // Of the hardest starts take one where the lid looks nearly free.
      const ends=[]; for (let k=count-1;k>=0 && dist[queue[k]]===deepest;k--) ends.push(queue[k]);
      const tease=s=>{ const o=turnsOf(s); return 3*six.filter(i=>V[i][o[i]]&LID).length+six.filter(i=>free(V,o,i)).length; };
      const top=Math.max(...ends.map(tease)), starts=ends.filter(s=>tease(s)===top), start=turnsOf(starts[rand(starts.length)]);
      const kinds=new Set(moons.map(b=>Math.min(...six.map(r=>six.reduce((s,k)=>s*2+b[(k+r)%6],0))))).size;
      const score=f+.25*kinds;
      if (!best || score>best.score) best={score,moons,start,deepest,count,choices:+(5*f).toFixed(1)};
      if (++good>=want) break;
    }
    if (!best) throw Error("No set of moons found. Allow a wider range of turns.");
    return best;
  }

  // ---- The moving model ----
  const hour=i=>2*i+1, words=["","one click","two clicks","half a turn"], step=Math.PI/3;
  const spoken=(i,k)=>"Turn the moon at "+hour(i)+" o'clock "+words[Math.abs(k)]+(Math.abs(k)===3?".":k>0?" to the right.":" to the left.");
  function rigFor(layout,solution) {
    const V=layout.moons.map(m=>views(m.bites)), start=layout.moons.map(m=>m.start);
    const spot=i=>{ const a=(60-60*i)*Math.PI/180; return [36.25*Math.cos(a),36.25*Math.sin(a),0]; };
    const turned=(i,t,extra=0)=>({rotate:-(t-start[i]+extra)*step,pivot:spot(i)}), name=i=>"Moon "+hour(i);
    const pose=s=>({...Object.fromEntries(six.map(i=>[name(i),turned(i,s.turns[i])])),...(s.out&&{Lid:false})});
    const away=s=>s.out?{Lid:{dx:84,dz:-7.5}}:{};
    const moves=s=>{
      if (s.out) return [{id:"back",to:{...s,out:false},say:"Put the lid back.",path:[{Lid:{dz:30}},{Lid:{dz:0}}]}];
      const list=[];
      for (const i of six) if (free(V,s.turns,i)) for (const k of [1,-1,2,-2,3])
        list.push({id:hour(i)+(k>0?"+":"")+k,to:{...s,turns:s.turns.map((t,j)=>j===i?(t+k+6)%6:t)},say:spoken(i,k),path:[{},{[name(i)]:turned(i,s.turns[i],k)}]});
      if (open(V,s.turns)) list.push({id:"lift",to:{...s,out:true},say:"Lift out the lid.",path:[{},{Lid:{dz:30}},{Lid:false}]});
      return list;
    };
    const blocked=s=>{
      const list=[],F=six.map(i=>free(V,s.turns,i)), shut=!open(V,s.turns), add=(id,...path)=>list.push({id,path});
      for (const i of six) {
        const j=after(i);
        if (!F[i]) for (const k of [1,-1]) add(hour(i)+(k>0?" right":" left"),{},{[name(i)]:turned(i,s.turns[i],k)});
        add(hour(i)+" lift out",{},{[name(i)]:{...turned(i,s.turns[i]),dz:12}});
        // Stop a moon between two clicks, then try the next one, or the lid.
        if (F[i]) {
          const half={[name(i)]:turned(i,s.turns[i],.5)};
          for (const k of [1,-1]) add(hour(j)+" while "+hour(i)+" is half-way "+k,half,{[name(j)]:turned(j,s.turns[j],k)});
          add("lid while "+hour(i)+" is half-way",half,{Lid:{dz:20}});
        }
      }
      if (!s.out && shut) {
        add("pull the lid",{},{Lid:{dz:20}});
        const i=six.find(i=>!(V[i][s.turns[i]]&LID)), [x,y]=spot(i), L=Math.hypot(x,y);
        add("pull the lid off centre",{Lid:{dx:-.3*x/L,dy:-.3*y/L}},{Lid:{dx:-.3*x/L,dy:-.3*y/L,dz:20}});
        add("tip the lid",{},{Lid:{rotate:.6,axis:[-y/L,x/L,0],pivot:[20*x/L,20*y/L,22.4]}});
      }
      return list;
    };
    const first={turns:start,out:false}; let end=first;
    for (const id of solution.slice(0,-1)) end=moves(end).find(m=>m.id===id).to;
    return {start:first,solution,pose,away,moves,blocked,won:s=>s.out,
      show:{start:pose(first),half:pose(end),win:{...pose(end),Lid:{dz:26}}},
      press:{"Moon*|Latch ring":.95,"Top plate|Box":.3},
      twist:{"Latch ring":{rotate:-8.2/36.25,axis:[0,0,1],pivot:[0,0,0]}},directions:["+z","-z"]};
  }

  function build(p,level,seed) {
    const [,,loose,want]=levels[level], found=search(p.fewest,Math.max(p.fewest,p.most),loose,want,seed);
    const layout={moons:found.moons.map((bites,i)=>({bites,start:found.start[i]})),turns:found.deepest,choices:found.choices,positions:found.count};
    const V=found.moons.map(views); explore(V);
    const way=route(V,found.start), ids=[...way.map(({i,k})=>hour(i)+(k>0?"+":"")+k),"lift"];
    const mesh=globalThis.MoonlockMesh, parts=mesh?mesh.parts(layout,p):[], rig=rigFor(layout,ids), n=way.length;
    const spell=b=>b.map(x=>x?"bite":"whole").join(", ");
    return {layout,parts,rig,path:ids,
      walkthrough:globalThis.PuzzleRig?PuzzleRig.walkthrough(parts,rig,{start:"Six moons lean over the lid.",end:"The moons are open and the lid is free."}):[],
      startText:"The lid is in and rattles. The moons stand as in the picture, with the star at the top.",
      winText:"The lid is out of the box.",
      setupText:"Turn all six bites to the lid and drop it in. Then follow the solution backwards, or just turn moons at random.",
      metric:[n,"turns"],secondary:[6,"moons"],
      difficulty:{metric:"turns",value:n,unit:"turns"},
      difficultyNote:"At least "+n+" turns from this start, with about "+Math.round(found.choices)+" turns to pick from each time.",
      rules:"Turn one moon at a time. It clicks six times a round. A moon turns only while both neighbours show it a bite. Lift the lid out when all six moons show it a bite. Do not force anything.",
      print:"Print everything as it lies, without supports: moons and top plate face down, lid, ring and box face up. Moons have one to six dots underneath. Dot one goes right of the star, the rest follow clockwise.",
      solution:way.map(({i,k},j)=>(j+1)+". "+spoken(i,k)).join(" ")+" Lift out the lid.",
      reusable:false,bites:found.moons.map(spell)};
  }
  engines.moonlock={
    title:"Moonlock",subtitle:"Free the lid",
    fields:[["fewest","Fewest turns",4,16,1],["most","Most turns",4,19,1]],
    printFields:[["clearance","Gap per side (mm)",.15,.6,.05],["grip","Click strength (mm)",0,.3,.05]],
    defaults:level=>({fewest:levels[level][0],most:levels[level][1],clearance:.35,grip:.15}),
    build,
    page:{
      note:"Every seed bites the moons in new places, and the bites are the whole puzzle. More turns make it harder.",
      steps:r=>["Put a fingertip in a crater and turn. Every moon clicks six times a round.",
        "A moon turns only while both neighbours show it a bite.",
        "Get all six bites to face the lid. The shortest way takes "+r.metric[0]+" turns.",
        "Then the lid lifts out. Hide something under it for the next player."],
      info:r=>"6 moons · "+r.metric[0]+" turns",
      kit:()=>"A new seed needs six new moons. Box, ring, plate and lid stay the same."
    }
  };
  globalThis.Moonlock={views,explore,route,lazy,free,legal,open,code,turnsOf,search,levels,dist,queue,PREV,LID,NEXT};
  if (typeof module==="object" && module.exports) module.exports=globalThis.Moonlock;
})();
