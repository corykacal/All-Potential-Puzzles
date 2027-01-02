// Sinkers. Round coins share one road and drop into stepped slots.
//
// A slot is a list of widths from the top down, never growing. Coin s fits a
// step of width w when s <= w. Coins cannot pass each other, so a slot is a
// stack and the road is a row of parking places, one over each slot.
// State: {road:[coin or 0, ...], slots:[[top coin, ..., deepest coin], ...]}.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.SinkersMesh) require("./sinkers-mesh.js");
  const {engines,random}=PuzzleLab, range=n=>Array.from({length:n},(_,i)=>i);
  const copy=s=>({road:[...s.road],slots:s.slots.map(l=>[...l])});
  const code=s=>s.road.join("")+"|"+s.slots.map(l=>l.join("")).join("|");
  const fits=(list,wide)=>list.length<=wide.length && list.every((s,i)=>s<=wide[i]);

  // ---- the rule ----------------------------------------------------------
  // One move takes one coin from where it rests to another place to rest.
  function steps(layout,state) {
    const {slots:W}=layout,out=[];
    W.forEach((_,c)=>{
      const parked=state.road[c],coin=parked||state.slots[c][0];
      if (!coin) return;
      const base=copy(state);
      if (parked) base.road[c]=0; else base.slots[c].shift();
      const reach=[c];
      for (const way of [-1,1]) for (let x=c+way;x>=0 && x<W.length && !base.road[x];x+=way) reach.push(x);
      for (const e of reach) {
        if (!(parked && e===c)) { const s=copy(base); s.road[e]=coin; out.push({coin,from:c,to:e,park:true,state:s}); }
        const list=[coin,...base.slots[e]];
        if ((parked || e!==c) && fits(list,W[e])) { const s=copy(base); s.slots[e]=list; out.push({coin,from:c,to:e,park:false,state:s}); }
      }
    });
    return out;
  }
  const coinsOf=layout=>layout.slots[layout.funnel].length;
  const full=layout=>{ const n=coinsOf(layout); return {road:layout.slots.map(()=>0),slots:layout.slots.map((_,c)=>c===layout.funnel?range(n).map(i=>n-i):[])}; };
  const won=(layout,s)=>code(s)===code(full(layout));
  // Every move can be taken back, so one search out from the win finds the
  // fewest moves from everywhere.
  function survey(layout) {
    const first=full(layout),near=new Map([[code(first),{d:0,state:first,next:[]}]]),queue=[near.get(code(first))];
    for (const u of queue) for (const m of steps(layout,u.state)) {
      const k=code(m.state); let v=near.get(k);
      if (!v) { near.set(k,v={d:u.d+1,state:m.state,next:[]}); queue.push(v); }
      u.next.push({coin:m.coin,v});
    }
    return {near,all:queue};
  }
  const idOf=m=>m.coin+(m.park?" park ":" sink ")+(m.to+1);
  function solve(layout,start,near=survey(layout).near) {
    const ids=[]; let s=start,d=near.get(code(s))?.d;
    if (d===undefined) return null;
    while (d>0) { const m=steps(layout,s).find(m=>near.get(code(m.state)).d===d-1); ids.push(idOf(m)); s=m.state; d--; }
    return ids;
  }

  // ---- how good is a start? ----------------------------------------------
  // Real choices along a shortest route, and how much of the work one coin does.
  function taste(u) {
    let bits=0,last=0,moves=0; const by={};
    for (let s=u;s.d>0;) {
      const other=new Set(s.next.filter(m=>m.coin!==last).map(m=>m.v));
      bits+=Math.log2(Math.max(1,other.size)); moves++;
      const m=s.next.find(m=>m.v.d===s.d-1); by[m.coin]=(by[m.coin]||0)+1; last=m.coin; s=m.v;
    }
    return {bits:bits/Math.max(1,moves),busy:Math.max(...Object.values(by))/Math.max(1,moves),used:Object.keys(by).length};
  }
  // Coins, and the range of fewest moves asked of a start.
  const levels=[[3,5,7],[4,9,12],[4,14,18],[5,20,26]];
  function search(coins,wells,lo,hi,seed,tries) {
    const rand=random(seed); let best=null;
    for (let t=0,good=0;t<tries*12 && good<tries;t++) {
      const funnel=rand(wells),slots=range(wells).map(c=>c===funnel?range(coins).map(i=>coins-i):
        range(1+rand(coins-1)).map(()=>1+rand(coins)).sort((a,b)=>b-a));
      const layout={funnel,slots},{all}=survey(layout);
      const starts=all.filter(u=>u.d>=lo && u.d<=hi && u.state.road.every(x=>!x));
      if (!starts.length) continue;
      good++;
      for (let k=0;k<8;k++) {
        const u=starts[rand(starts.length)],q=taste(u),score=q.bits-3*Math.max(0,q.busy-.4)+.15*q.used+.02*u.d;
        if (!best || score>best.score) best={score,layout,start:u.state,moves:u.d,places:all.length,taste:q};
      }
    }
    if (!best) throw Error("No start of that length. Try another seed or a shorter one.");
    return best;
  }

  // ---- the moving model --------------------------------------------------
  // Coins are drawn as deep as they go. Level 0 is the road.
  function places(layout,state) {
    const at={};
    state.road.forEach((s,c)=>{ if (s) at[s]=[c,0]; });
    state.slots.forEach((list,c)=>{
      let floor=layout.slots[c].length;
      for (const s of [...list].reverse()) { while (layout.slots[c][floor-1]<s) floor--; at[s]=[c,floor]; floor--; }
    });
    return at;
  }
  const words=["","smallest","second","third","fourth","fifth"];
  function rigOf(layout,start,solution,size) {
    const n=coinsOf(layout),W=layout.slots,home=places(layout,start),xy=([c,l])=>[size.x(c),size.y(l)];
    const name=s=>"Coin "+s,move=(s,to)=>{ const a=xy(home[s]),b=Array.isArray(to)&&to.length===2?xy(to):to; return {dx:b[0]-a[0],dy:b[1]-a[1]}; };
    const pose=state=>{ const at=places(layout,state),o={}; for (const s of range(n)) o[name(s+1)]=move(s+1,at[s+1]); return o; };
    const say=(m,at)=>{
      const up=at[1]?"Lift coin "+m.coin+" to the road":"Take coin "+m.coin;
      const go=m.to===m.from?"":m.to<m.from?", slide it left":", slide it right";
      return m.park?(m.to===m.from?up+" and leave it there.":up+go+" and park it over slot "+(m.to+1)+"."):
        (m.to===m.from?"Drop coin "+m.coin+" into slot "+(m.to+1)+".":up+go+" and let it sink in slot "+(m.to+1)+".");
    };
    const moves=state=>{
      const at=places(layout,state);
      return steps(layout,state).map(m=>{
        const end=places(layout,m.state)[m.coin],way=[at[m.coin],[m.from,0],[m.to,0],end];
        const path=way.filter((p,i)=>!i || p.join()!==way[i-1].join()).map(p=>({[name(m.coin)]:move(m.coin,p)}));
        return {id:idOf(m),to:m.state,path,say:say(m,at[m.coin])};
      });
    };
    // Everything a player will try that must not work. Points are [x,y] or [x,y,z].
    function blocked(state) {
      const at=places(layout,state),out=[],who={},P=size.pitch,S=size.space,last=W.length-1;
      const shift=(s,[x,y,h=0])=>{ const a=xy(home[s]); return {dx:x-a[0],dy:y-a[1],dz:h}; };
      const no=(id,s,a,b)=>out.push({id,path:[{[name(s)]:shift(s,a)},{[name(s)]:shift(s,b)}]});
      for (let s=1;s<=n;s++) who[at[s].join()]=s;
      for (let s=1;s<=n;s++) {
        const [c,l]=at[s],[x,y]=xy(at[s]);
        if (l || !fits([s,...state.slots[c]],W[c])) no(s+" deeper",s,[x,y],[x,y-P]);
        no(s+" out of the front",s,[x,y],[x,y,25]);
        no(s+" out of the back",s,[x,y],[x,y,-12]);
        if (l) {
          for (const way of [-1,1]) {
            no(s+" sideways through the wall",s,[x,y],[x+way*S,y]);
            // Half-way up the slot, and from there straight across.
            if (!who[[c,l-1].join()]) no(s+" across from half-way up",s,[x,y+P/2],[x+way*S,y+P/2]);
          }
          for (let k=l-1;k>0;k--) if (who[[c,k].join()]) { no(s+" up through coin "+who[[c,k].join()],s,[x,y],[x,0]); break; }
          if (state.road[c]) no(s+" up through coin "+state.road[c],s,[x,y],[x,0]);
        } else {
          no(s+" over the top",s,[x,0],[x,P]);
          for (const way of [-1,1]) {
            let e=c+way; while (e>=0 && e<=last && !state.road[e]) e+=way;
            if (e>=0 && e<=last) no(s+" past coin "+state.road[e],s,[x,0],[size.x(e),0]);
            else no(s+" off the end of the road",s,[x,0],[size.x(e),0]);
            if (e!==c+way) for (const f of [.3,.5,.7]) no(s+" down between two slots",s,[x+way*f*S,0],[x+way*f*S,-P]);
          }
        }
      }
      return out;
    }
    return {start,solution,won:s=>won(layout,s),pose,moves,blocked,show:{start:pose(start),win:pose(full(layout))},
      press:{"Back|Body":.95,"Back|Coin*":.95}};
  }

  engines.sinkers={
    title:"Sinkers",subtitle:"Fill the funnel",
    fields:[["coins","Coins",3,5],["least","Fewest moves, from",3,30],["most","Fewest moves, to",3,34]],
    printFields:[["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:level=>({coins:levels[level][0],least:levels[level][1],most:levels[level][2],clearance:.35}),
    build(p,level,seed) {
      const wells=3,f=search(p.coins,wells,p.least,Math.max(p.least,p.most),seed,level===3?6:14),{layout,start}=f;
      const solution=solve(layout,start),size=SinkersMesh.size(layout,p);
      const home=places(layout,start),parts=SinkersMesh.parts(layout,p,home),rig=rigOf(layout,start,solution,size);
      const list=solution.map((id,i)=>(i+1)+". coin "+id.replace("park","to the road over slot").replace("sink","into slot")).join(", ");
      const where=layout.slots.map((_,c)=>"slot "+(c+1)+": "+(start.slots[c].length?start.slots[c].map(s=>"coin "+s).join(" above "):"empty")).join(". ");
      const result={layout:{...layout,start},parts,rig,path:solution,
        startText:"The coins stand in the wrong slots. "+where[0].toUpperCase()+where.slice(1)+".",
        winText:"The funnel is full, and every coin sits in its own step.",
        setupText:"Start from the full funnel and play until the coins stand as in the picture. Nothing has to come apart.",
        metric:[f.moves,"moves"],secondary:[p.coins,"coins"],difficulty:{metric:"moves",value:f.moves,unit:"moves"},
        difficultyNote:f.places+" positions. The start needs at least "+f.moves+" moves.",
        rules:"Slide one coin at a time along the road and down a slot. A coin stops at the first step that is too narrow. Coins cannot pass or jump.",
        print:"Body face down, back plate with its wide face down, coins foot down. No supports.",
        solution:list,reusable:true};
      result.walkthrough=PuzzleRig.walkthrough(parts,rig,{start:result.startText,end:result.winText});
      return result;
    },
    page:{
      note:"Every seed cuts new slots. The funnel always has one step for each coin.",
      steps:r=>["Put the coins where the picture shows them. You can always get there by playing.",
        "Push one coin at a time: up, along the road, and down another slot.",
        "A wide coin stops where the slot gets too narrow. Coins never pass each other.",
        "You win when the funnel is full and every coin sits in its own step."],
      info:r=>r.secondary[0]+" coins · "+r.metric[0]+" moves",
      kit:()=>"A new seed needs a new body. The back plate and the coins fit every body with as many coins."
    }
  };
  globalThis.Sinkers={steps,survey,solve,search,places,full,won,code,fits,taste,levels,coinsOf,idOf};
})();
