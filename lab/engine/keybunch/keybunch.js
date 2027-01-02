// Key Bunch. Three jagged keys share one tight ring. Take one off.
//
// The ring can sit at a few heights. Stop s of a key leaves it the heights
// lo[s] to hi[s]: a tooth pointing up needs the ring high, a tooth pointing down
// needs it low. All three keys are in the same ring, so at every moment one
// height must suit all of them. That is the shared height law of
// research/travel/height_bounds.md.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab,range=n=>Array.from({length:n},(_,i)=>i),BIG=99;

  // ---- solver ------------------------------------------------------------
  // A place is [a,b,c]: the stop of each key that is inside the ring, 0 is home
  // and `stops` is off. One slide moves one key one way, any distance.
  // With lean, the ring may also tip so that its upper bar stands over one stop
  // and its lower bar over the next one. That costs one tooth step of room.
  function solve(layout,{lean=false,keys=[0,1,2],start=keys.map(()=>0),path=true}={}) {
    const L=layout.stops,W=L+1,n=keys.length,T=lean?3:1,size=W**n,pow=range(n).map(i=>W**i);
    const at=(list,s,off)=>s<0||s>=L?off:list[s];
    // low[t][i][s] and top[t][i][s]: lowest and highest ring at stop s, tipped way t.
    const low=range(T).map(()=>keys.map(k=>range(W).map(s=>at(layout.keys[k].lo,s,-BIG))));
    const top=range(T).map(t=>keys.map(k=>range(W).map(s=>at(layout.keys[k].hi,s-[0,1,-1][t],BIG))));
    const seen=new Int32Array(size*T).fill(-1),from=path?new Int32Array(size*T).fill(-1):null,x=new Int32Array(n);
    const fits=t=>{ let l=-BIG,h=BIG; for (let i=0;i<n;i++) { l=Math.max(l,low[t][i][x[i]]); h=Math.min(h,top[t][i][x[i]]); } return l<=h-(t?1:0); };
    const tips=t=>{ let l=-BIG,h=BIG; for (let i=0;i<n;i++) { l=Math.max(l,low[0][i][x[i]]); h=Math.min(h,top[0][i][x[i]],top[t][i][x[i]]); } return l<=h-1; };
    const s0=start.reduce((a,s,i)=>a+s*pow[i],0); start.forEach((s,i)=>{ x[i]=s; });
    if (!fits(0)) return null;
    let now=[s0],cost=0,places=0,ways=0,goal=-1; seen[s0]=0;
    while (now.length && goal<0) {
      const next=[];
      for (let q=0;q<now.length;q++) {
        const u=now[q],v=u%size,t=(u-v)/size; let off=false;
        for (let i=0,r=v;i<n;i++) { x[i]=r%W; r=(r-x[i])/W; if (x[i]===L) off=true; }
        if (off) { goal=u; break; }
        if (!t) places++;
        if (T>1) for (const w of t?[0]:[1,2]) { const k=v+w*size; if (seen[k]<0 && tips(t||w)) { seen[k]=cost; if (from) from[k]=u; now.push(k); } }
        for (let i=0;i<n;i++) {
          let l=-BIG,h=BIG; for (let j=0;j<n;j++) if (j!==i) { l=Math.max(l,low[t][j][x[j]]); h=Math.min(h,top[t][j][x[j]]); }
          const A=low[t][i],B=top[t][i],need=t?1:0;
          for (const e of [-1,1]) for (let y=x[i],k=u;;) {
            const z=y+e; if (z<0 || z>L || Math.max(l,A[y],A[z])>Math.min(h,B[y],B[z])-need) break;
            y=z; k+=e*pow[i]; if (!t && Math.abs(y-x[i])===1) ways++;
            if (seen[k]<0) { seen[k]=cost+1; if (from) from[k]=u; next.push(k); }
          }
        }
      }
      now=next; cost++;
    }
    if (goal<0) return {slides:Infinity,places};
    const out={slides:seen[goal],places,ways:ways/places};
    if (from) { const r=[]; for (let k=goal;k>=0;k=from[k]) { let v=k%size; const p=[]; for (let i=0;i<n;i++) { p.push(v%W); v=Math.floor(v/W); } r.push(p); } out.route=r.reverse().filter((p,i,a)=>!i || p.join()!==a[i-1].join()); }
    return out;
  }
  // Every place that can be reached without taking a key off, and the way home.
  function survey(layout) {
    const L=layout.stops,seen=new Map([["0,0,0",0]]),list=[[0,0,0]]; let links=0;
    for (const s of list) for (const m of steps(layout,s)) {
      links++; if (m.to.includes(L)) continue;
      const k=m.to.join(); if (!seen.has(k)) { seen.set(k,seen.get(s.join())+1); list.push(m.to); }
    }
    return {places:list.length,ways:links/list.length,list};
  }
  const heights=(layout,s,skip=-1)=>{ let l=0,h=layout.levels-1; s.forEach((x,i)=>{ if (i!==skip && x<layout.stops) { l=Math.max(l,layout.keys[i].lo[x]); h=Math.min(h,layout.keys[i].hi[x]); } }); return [l,h]; };
  // Ring heights at which key i can pass between stops a and b with the rest standing still.
  function pass(layout,s,i,a,b) {
    let [l,h]=heights(layout,s,i);
    for (const x of [a,b]) if (x<layout.stops) { if (x<0) return [1,0]; l=Math.max(l,layout.keys[i].lo[x]); h=Math.min(h,layout.keys[i].hi[x]); }
    return [l,h];
  }
  function steps(layout,s) {
    const out=[];
    for (const i of range(3)) for (const e of [1,-1]) {
      const b=s[i]+e; if (s[i]>=layout.stops || b<0 || b>layout.stops) continue;
      const [l,h]=pass(layout,s,i,s[i],b); if (l<=h) out.push({i,e,to:s.map((x,j)=>j===i?b:x)});
    }
    return out;
  }

  // ---- generator ---------------------------------------------------------
  const smooth=k=>k.lo.every((l,s)=>!s || Math.max(l,k.lo[s-1])<=Math.min(k.hi[s],k.hi[s-1]));
  function blank(rand,L,H) {
    for (;;) { const k={lo:[],hi:[]}; for (let s=0;s<L;s++) { const p=rand(H),q=rand(H); k.lo.push(Math.min(p,q)); k.hi.push(Math.max(p,q)); } if (smooth(k)) return k; }
  }
  // Start from random teeth, recut one to three stops at a time and keep what
  // lengthens the shortest way out, then what leaves more places to wander.
  function carve(stops,levels,aim,seed,limit=60000) {
    const rand=random(seed),score=q=>{ const r=solve(q,{lean:true,path:false}); return !r || !Number.isFinite(r.slides)?-1:r.slides; };
    let best=null,top=-1;
    for (let n=0;n<limit && top<aim;) {
      let now={stops,levels,keys:range(3).map(()=>blank(rand,stops,levels))},s=score(now);
      for (let still=0;still<1500 && n<limit && s<aim;still++) {
        const next={stops,levels,keys:now.keys.map(k=>({lo:k.lo.slice(),hi:k.hi.slice()}))};
        for (let m=1+rand(3);m--;) { const k=next.keys[rand(3)],x=rand(stops),p=rand(levels),q=rand(levels); k.lo[x]=Math.min(p,q); k.hi[x]=Math.max(p,q); }
        if (!next.keys.every(smooth)) continue;
        n++; const t=score(next); if (t<s) continue;
        if (t>s) still=0; now=next; s=t;
      }
      if (s>top) { top=s; best=now; }
    }
    return {layout:best,slides:top};
  }
  // Key sets found by a long search, one digit for the lowest and one for the
  // highest ring at each stop. A seed swaps the keys, turns them over and then
  // recuts tooth after tooth, as long as the way out stays long enough.
  const bases=[
    "13331311131333,23121212020200,12010202230200","23120202120200,12111223331301,23120212020200","23020212020200,12011313130300,23133313111333",
    "2434130303130300,1224441413111444,1213030103340300","3413111444241411,1312242424240300,2444242424240200","1212122444240200,2434231212110300,1311033303110400","2313341401131444,0201131413131444,2302000303330300","0300032303000333,2213331412011444,1212011224131444",
    "000222020001122444,011333030003330300,011222231224243444","000222020001122444,011333030302000333,022202000201122444","241434141313011444,230200032303000333,121113133314011444","121301122334230200,122444141114441401,243423121313130300","341311131444240200,342312011333130100,342312111313330300",
    "030334030113350300,133555351311133555,244524222444240200","122525442525022555,033323131113352555,240200022444240200"];
  const read=text=>{
    const keys=text.split(",").map(k=>({lo:[...k].filter((_,i)=>i%2===0).map(Number),hi:[...k].filter((_,i)=>i%2).map(Number)}));
    return {stops:keys[0].lo.length,levels:1+Math.max(...keys.flatMap(k=>k.hi)),keys};
  };
  function recut(stops,levels,aim,seed,tries=160) {
    const rand=random(seed),set=bases.map(read).filter(q=>q.stops===stops && q.levels===levels).map(layout=>({layout,slides:solve(layout,{lean:true,path:false}).slides})).filter(q=>q.slides>=aim);
    if (!set.length) return null;
    let {layout:now,slides}=set[rand(set.length)];
    const order=[0,1,2]; for (let i=2;i>0;i--) { const j=rand(i+1); [order[i],order[j]]=[order[j],order[i]]; }
    const over=rand(2)===1,turn=k=>over?{lo:k.hi.map(h=>levels-1-h),hi:k.lo.map(l=>levels-1-l)}:{lo:k.lo.slice(),hi:k.hi.slice()};
    now={stops,levels,keys:order.map(i=>turn(now.keys[i]))};
    for (let n=0;n<tries;n++) {
      const next={stops,levels,keys:now.keys.map(k=>({lo:k.lo.slice(),hi:k.hi.slice()}))},k=next.keys[rand(3)],x=rand(stops),p=rand(levels),q=rand(levels);
      k.lo[x]=Math.min(p,q); k.hi[x]=Math.max(p,q);
      if (!smooth(k)) continue;
      const r=solve(next,{lean:true,path:false}); if (!r || !Number.isFinite(r.slides) || r.slides<aim) continue;
      now=next; slides=r.slides;
    }
    return {layout:now,slides};
  }
  const levels=[{stops:7,levels:4,minimum:9},{stops:8,levels:5,minimum:14},{stops:9,levels:5,minimum:19},{stops:9,levels:6,minimum:36}];

  // ---- rig ---------------------------------------------------------------
  function rigOf(layout,c) {
    const M=KeyBunchMesh,N=M.names,L=layout.stops,p=M.D.pitch,gone=-(L*p+75);
    const keyAt=x=>x>=L?false:{dx:-x*p},ringAt=h=>({Ring:M.ring(layout,h),Clip:M.ring(layout,h)});
    const first=[0,0,0],state={s:first,h:Math.round(heights(layout,first).reduce((a,b)=>a+b)/2)};
    const pose=({s,h})=>({...Object.fromEntries(s.map((x,i)=>[N[i],keyAt(x)])),...ringAt(h)});
    const near=(h,[a,b])=>Math.min(b,Math.max(a,h));
    // All stops key i can be pulled or pushed to in one go, with the ring hopping along.
    function runs(st,i,e) {
      const out=[]; let s=st.s,h=st.h; const path=[{}]; let run=false;
      for (;;) {
        const a=s[i],b=a+e; if (a>=L || b<0 || b>L) break;
        const r=pass(layout,s,i,a,b); if (r[0]>r[1]) break;
        const g=near(h,r); if (g!==h) { path.push(ringAt(g)); h=g; run=false; }
        if (run) path.pop(); path.push({[N[i]]:{dx:b===L?gone:-b*p}}); run=true;
        s=s.map((x,j)=>j===i?b:x);
        out.push({id:"ABC"[i]+(e>0?"+":"-")+Math.abs(b-st.s[i]),to:{s,h},path:b===L?[...path,{[N[i]]:false}]:path.slice(),
          say:b===L?"Pull the "+N[i].toLowerCase()+" right off.":(e>0?"Pull the ":"Push the ")+N[i].toLowerCase()+(e>0?" out ":" in ")+(Math.abs(b-st.s[i])===1?"one tooth.":Math.abs(b-st.s[i])+" teeth.")});
      }
      return out;
    }
    const won=st=>st.s.includes(L),ids=[0,1,2];
    const moves=st=>won(st)?[]:ids.flatMap(i=>[...runs(st,i,1),...runs(st,i,-1)]);
    function blocked(st) {
      if (won(st)) return [];
      const out=[],{s}=st,[lo,hi]=heights(layout,s),push=(id,...path)=>out.push({id,path});
      const no=(i,e,t=s)=>{ const b=t[i]+e; if (b<0) return true; const r=pass(layout,t,i,t[i],b); return r[0]>r[1]; };
      for (let h=lo;h<=hi;h++) for (const i of ids) for (const e of [1,-1]) {
        // One key too far, at every height the ring has here.
        if (no(i,e)) push("ABC"[i]+(e>0?"+":"-")+" ring at "+h,{},ringAt(h),{[N[i]]:{dx:-(s[i]+e)*p}});
        // Two keys as one.
        for (const j of ids) if (j>i && no(i,e) && no(j,e)) push("ABC"[i]+"ABC"[j]+(e>0?"+":"-")+" together, ring at "+h,{},ringAt(h),{[N[i]]:{dx:-(s[i]+e)*p},[N[j]]:{dx:-(s[j]+e)*p}});
      }
      // The ring one tooth too high or too low.
      if (lo>0) push("ring to "+(lo-1),{},ringAt(lo-1));
      if (hi<layout.levels-1) push("ring to "+(hi+1),{},ringAt(hi+1));
      // Lift, tip or twist a key out of the bunch.
      for (const i of ids) {
        const X=-s[i]*p;
        for (const d of [1,-1]) {
          push(N[i]+(d>0?" up":" down"),{},{[N[i]]:{dx:X,dz:60*d}}); push(N[i]+(d>0?" to the left":" to the right"),{},{[N[i]]:{dx:X,dy:60*d}});
          push(N[i]+" swung "+d,{},{[N[i]]:{dx:X,rotate:.35*d,pivot:[0,0,0]}}); push(N[i]+" tipped "+d,{},{[N[i]]:{dx:X,rotate:.35*d,axis:[0,1,0],pivot:[0,0,M.layer(i)+3]}});
          push(N[i]+" rolled "+d,{},{[N[i]]:{dx:X,rotate:.35*d,axis:[1,0,0],pivot:[0,0,M.layer(i)+3]}});
        }
      }
      // Stop a key half way, then try another one.
      for (const i of ids) for (const e of [1,-1]) if (!no(i,e) && s[i]+e<L) {
        const t=s.map((x,j)=>j===i?x+e:x),r=pass(layout,s,i,s[i],s[i]+e);
        for (const j of ids) for (const f of [1,-1]) if (j!==i && no(j,f) && no(j,f,t)) {
          const h=near(st.h,r),k=s[j]+f; if (k>=0) { const q=layout.keys[j],a=Math.max(r[0],q.lo[s[j]],q.lo[k]??-BIG),b=Math.min(r[1],q.hi[s[j]],q.hi[k]??BIG); if (a<=b) continue; }
          push("ABC"[i]+" half way, then "+"ABC"[j]+(f>0?"+":"-"),{...ringAt(h),[N[i]]:{dx:-(s[i]+e/2)*p}},{[N[j]]:{dx:-(s[j]+f)*p}});
        }
      }
      return out;
    }
    return {start:state,pose,moves,blocked,won};
  }
  // The ring hops to `h` on the way, so the rig's states carry it along.
  function solutionIds(layout,rig,route) {
    let st=rig.start; const ids=[];
    for (const p of route.slice(1)) { const m=rig.moves(st).find(m=>m.to.s.join()===p.join()); if (!m) throw Error("The route and the rig disagree"); ids.push(m.id); st=m.to; }
    return {ids,end:st};
  }

  engines.keybunch={
    title:"Key Bunch",
    subtitle:"Take one key off",
    fields:[["stops","Teeth on each key",6,10],["levels","Heights of the ring",3,6],["minimum","Fewest slides to ask for",4,60]],
    printFields:[["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:level=>({...levels[level],clearance:.35}),
    build(p,level,seed) {
      const {layout,slides:tipped}=recut(p.stops,p.levels,p.minimum,seed)||carve(p.stops,p.levels,p.minimum,seed),best=solve(layout),M=KeyBunchMesh;
      const parts=M.parts(layout,p.clearance),rig=rigOf(layout,p.clearance),{ids,end}=solutionIds(layout,rig,best.route),about=survey(layout);
      const names=M.names,off=names[end.s.indexOf(layout.stops)].toLowerCase(),build=PuzzleRig.posed;
      rig.solution=ids;
      rig.press={"Ring|Clip":.3};
      rig.built=()=>{ const q=rig.pose(rig.start); return parts.map(x=>build(x,q[x.name])); };
      rig.show={start:rig.pose(rig.start),win:{...rig.pose(end),[names[end.s.indexOf(layout.stops)]]:{dx:-58,dy:-64}}};
      const startText="All three keys are home: the ring sits at their shoulders and the bows make a fan.",winText="The "+off+" is in your hand.";
      return {layout,parts,rig,slides:best.slides,tipped,places:about.places,ways:about.ways,
        walkthrough:PuzzleRig.walkthrough(parts,rig,{start:startText,end:winText}),path:best.route,
        startText,winText,setupText:"Slide the three keys together with the bows at one end. Press the two halves of the ring together round the shoulders.",
        metric:[best.slides,"slides"],secondary:[about.places,"places to be"],
        difficulty:{metric:"slides",value:best.slides,unit:"slides"},
        difficultyNote:"One slide moves one key one way, any distance. With the ring tipped as far as it goes, the shortest way takes "+tipped+" slides.",
        rules:"Slide the keys lengthwise, one at a time. The ring rides up and down by itself. A key is off when its tip leaves the ring.",
        print:"Five flat parts, no supports. Keys print with the side that has a groove down. The two halves of the ring print lying down.",
        solution:ids.join(" "),reusable:false};
    },
    page:{
      note:"Three keys ride on each other and share one ring. A new seed cuts new teeth.",
      steps:r=>["Pull one key off the ring. Any key will do.","Slide the keys lengthwise, one at a time. The ring rides up and down with them.",
        "A tooth that points up needs the ring high. A tooth that points down needs it low. It cannot be both.","To start again, push the key back in and mix them."],
      info:r=>r.slides+" slides · 3 keys",
      kit:()=>"A new seed needs three new keys. The ring stays."
    }
  };
  globalThis.KeyBunch={solve,survey,heights,pass,steps,carve,recut,read,bases,levels,rigOf};
})();
