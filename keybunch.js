// Key Bunch. Three jagged keys share one tight ring. Free the gold key.
//
// The ring can sit at a few heights. Stop s of a key leaves it the heights
// lo[s] to hi[s]: a tooth pointing up needs the ring high, a tooth pointing down
// needs it low. All three keys are in the same ring, so at every moment one
// height must suit all of them. The two steel keys end in a tooth too tall for
// the ring, so only the gold key can ever leave. That is the shared height law of
// research/travel/height_bounds.md.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab,range=n=>Array.from({length:n},(_,i)=>i),BIG=99,GOLD=2;
  // Lowest and highest ring that key i allows at stop s. The stop after the last
  // is off for the gold key. On a steel key it is the tall tooth, which points up
  // on the round key and down on the square one.
  const needs=(layout,i,s)=>s<0?[BIG,-BIG]:s<layout.stops?[layout.keys[i].lo[s],layout.keys[i].hi[s]]:i===GOLD?[-BIG,BIG]:i?[0,-BIG]:[BIG,layout.levels-1];

  // ---- solver ------------------------------------------------------------
  // A place is [a,b,c]: the stop of each key that is inside the ring, 0 is home.
  // The gold key is c, and it is off at `stops`. One slide moves one key one way,
  // any distance.
  // With lean, the ring may also tip so that its upper bar stands over one stop
  // and its lower bar over the next one. That costs one tooth step of room.
  function solve(layout,{lean=false,start=[0,0,0],path=true}={}) {
    const L=layout.stops,W=L+1,n=3,T=lean?3:1,size=W**n,pow=range(n).map(i=>W**i);
    // low[t][i][s] and top[t][i][s]: lowest and highest ring at stop s, tipped way t.
    // Left of home the lower bar stands at the shoulder, which a tipped ring may touch.
    const low=range(T).map(()=>range(n).map(i=>range(W).map(s=>needs(layout,i,s)[0])));
    const top=range(T).map(t=>range(n).map(i=>range(W).map(s=>{ const u=s-[0,1,-1][t]; return u<0?BIG:u>L?(i===GOLD?BIG:-BIG):needs(layout,i,u)[1]; })));
    const seen=new Int32Array(size*T).fill(-1),from=path?new Int32Array(size*T).fill(-1):null,x=new Int32Array(n);
    const fits=t=>{ let l=-BIG,h=BIG; for (let i=0;i<n;i++) { l=Math.max(l,low[t][i][x[i]]); h=Math.min(h,top[t][i][x[i]]); } return l<=h-(t?1:0); };
    const tips=t=>{ let l=-BIG,h=BIG; for (let i=0;i<n;i++) { l=Math.max(l,low[0][i][x[i]]); h=Math.min(h,top[0][i][x[i]],top[t][i][x[i]]); } return l<=h-1; };
    const s0=start.reduce((a,s,i)=>a+s*pow[i],0); start.forEach((s,i)=>{ x[i]=s; });
    if (!fits(0)) return null;
    let now=[s0],cost=0,places=0,ways=0,goal=-1; seen[s0]=0;
    while (now.length && goal<0) {
      const next=[];
      for (let q=0;q<now.length;q++) {
        const u=now[q],v=u%size,t=(u-v)/size;
        for (let i=0,r=v;i<n;i++) { x[i]=r%W; r=(r-x[i])/W; }
        if (x[GOLD]===L) { goal=u; break; }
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
  // Every place that can be reached while the gold key is still on the ring.
  function survey(layout) {
    const L=layout.stops,seen=new Map([["0,0,0",0]]),list=[[0,0,0]]; let links=0;
    for (const s of list) for (const m of steps(layout,s)) {
      links++; if (m.to[GOLD]===L) continue;
      const k=m.to.join(); if (!seen.has(k)) { seen.set(k,seen.get(s.join())+1); list.push(m.to); }
    }
    return {places:list.length,ways:links/list.length,list};
  }
  const meet=(...r)=>[Math.max(0,...r.map(x=>x[0])),Math.min(...r.map(x=>x[1]))];
  const heights=(layout,s,skip=-1)=>meet([0,layout.levels-1],...s.map((x,i)=>i===skip?[-BIG,BIG]:needs(layout,i,x)));
  // Ring heights at which key i can pass between stops a and b with the rest standing still.
  const pass=(layout,s,i,a,b)=>meet(heights(layout,s,i),needs(layout,i,a),needs(layout,i,b));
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
    "13010202020102,22020001022302,12033303000333","13020202020202,12220201000223,01011333030300","12011313131313,23133323120112,23020003131323","02020200011223,13231201020202,03330302000333","12230202020212,01120200020223,01133303010333","02000202130202,13230202010201,01133303000333","13111323331302,23231302131313,23020003330300",
    "2414121434131201,1201122414141414,0300022444040300","3413010303030303,3413010303030303,2402000224440400","0224441414141414,0333231311133423,0224442402140400","2412244424022434,3303111334141414,0400041414440400","1301133424241414,2413122444140214,3423020004340400","0300030203022424,3413010202020303,1404442402000444","1201122433131313,1433131311133303,2302000224040444","2302000324131303,2413340302020202,0201144404010444",
    "130113331311142323,243403130212020203,022444240200022444","231334131113233303,230200021212231224,221201122324232444","020113133414241413,241444341313010313,240200022444240200","233414443434240201,033333131113341414,240200044414040300","231223020002222402,141412111333130102,230444040002030444","241224443413231201,331313011334141314,240300044424120400","133413111333131301,231412132444342402,331304030004440400","241333131113331301,120102232323232324,240202000224242444",
    "151215552525351301,353545141114442402,350300032555050500","452422244424020303,351311144414140204,350300031335550500","352525222444240203,030401144414111335,131225553503000555","020444040400022445,030301133313111335,250225550500040555","155525252224442403,041224144414111435,350300033555350300","022444141114451515,253513111333130102,122402000225550500","352335553503030303,030402244424222445,350311055515110555","133555351313131301,030401144414111435,354524120300022555"];
  const read=text=>{
    const keys=text.split(",").map(k=>({lo:[...k].filter((_,i)=>i%2===0).map(Number),hi:[...k].filter((_,i)=>i%2).map(Number)}));
    return {stops:keys[0].lo.length,levels:1+Math.max(...keys.flatMap(k=>k.hi)),keys};
  };
  function recut(stops,levels,aim,seed,tries=160) {
    const rand=random(seed),set=bases.map(read).filter(q=>q.stops===stops && q.levels===levels).map(layout=>({layout,slides:solve(layout,{lean:true,path:false}).slides})).filter(q=>q.slides>=aim);
    if (!set.length) return null;
    let {layout:now,slides}=set[rand(set.length)];
    // The steel keys may trade places, and the bunch may turn over.
    const swap=rand(2)===1,over=rand(2)===1,turn=k=>over?{lo:k.hi.map(h=>levels-1-h),hi:k.lo.map(l=>levels-1-l)}:k;
    const other={stops,levels,keys:(swap?[1,0,2]:[0,1,2]).map(i=>turn(now.keys[i]))},found=solve(other,{lean:true,path:false}).slides;
    if (found>=aim && Number.isFinite(found)) { now=other; slides=found; }
    for (let n=0;n<tries;n++) {
      const next={stops,levels,keys:now.keys.map(k=>({lo:k.lo.slice(),hi:k.hi.slice()}))},k=next.keys[rand(3)],x=rand(stops),p=rand(levels),q=rand(levels);
      k.lo[x]=Math.min(p,q); k.hi[x]=Math.max(p,q);
      if (!smooth(k)) continue;
      const r=solve(next,{lean:true,path:false}); if (!r || !Number.isFinite(r.slides) || r.slides<aim) continue;
      now=next; slides=r.slides;
    }
    return {layout:now,slides};
  }
  const levels=[{stops:7,levels:4,minimum:9},{stops:8,levels:5,minimum:15},{stops:9,levels:5,minimum:22},{stops:9,levels:6,minimum:40}];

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
    const won=st=>st.s[GOLD]===L,ids=[0,1,2];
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
          const h=near(st.h,r),[a,b]=meet(r,needs(layout,j,s[j]),needs(layout,j,s[j]+f)); if (a<=b) continue;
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
    subtitle:"Free the gold key",
    fields:[["stops","Teeth on each key",6,10],["levels","Heights of the ring",3,6],["minimum","Fewest slides to ask for",4,60]],
    printFields:[["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:level=>({...levels[level],clearance:.35}),
    build(p,level,seed,found) {
      const {layout,slides:tipped}=found?.cut||recut(p.stops,p.levels,p.minimum,seed)||carve(p.stops,p.levels,p.minimum,seed);
      if (tipped<p.minimum) throw Error("The longest way out found with these keys takes "+tipped+" slides. Ask for fewer slides, more teeth or more ring heights.");
      const best=solve(layout),M=KeyBunchMesh;
      const parts=found?.parts||M.parts(layout,p.clearance),rig=rigOf(layout,p.clearance),{ids,end}=solutionIds(layout,rig,best.route),about=survey(layout);
      const names=M.names,build=PuzzleRig.posed;
      rig.solution=ids;
      let at=rig.start; const says=ids.map(id=>{ const m=rig.moves(at).find(m=>m.id===id); at=m.to; return m.say; });
      rig.press={"Ring|Clip":.3};
      rig.built=()=>{ const q=rig.pose(rig.start); return parts.map(x=>build(x,q[x.name])); };
      // For the picture the whole scene is shifted, so that the steel keys lie where they lay.
      const last=rig.pose(end),back=Math.min(end.s[0],end.s[1])*M.D.pitch,put=q=>({...q,dx:(q.dx||0)+back});
      rig.show={start:rig.pose(rig.start),win:{...Object.fromEntries(names.filter(n=>last[n]).map(n=>[n,put(last[n])])),[names[GOLD]]:{dx:4,dy:-66,dz:-M.layer(GOLD)}}};
      const startText="All three keys are home. The ring sits at their shoulders and the gold star sticks out the furthest.",winText="The gold key is in your hand.";
      return {layout,parts,rig,keep:{cut:{layout,slides:tipped}},slides:best.slides,tipped,places:about.places,ways:about.ways,
        walkthrough:PuzzleRig.walkthrough(parts,rig,{start:startText,end:winText}),path:best.route,
        startText,winText,setupText:"Slide the three keys together with the bows at one end. Press the two halves of the ring together round the shoulders.",
        metric:[best.slides,"slides"],secondary:[about.places,"places to be"],
        difficulty:{metric:"slides",value:best.slides,unit:"slides"},
        difficultyNote:"One slide moves one key one way, any distance. With the ring tipped as far as it goes, the shortest way takes "+tipped+" slides.",
        rules:"Get the gold key off the ring. Slide the keys lengthwise, one at a time. The ring rides up and down by itself. Each steel key ends in a tooth too tall for the ring, so those two stay on.",
        print:"Five flat parts, no supports. Print the star key in gold. Keys print with the side that has a groove down. The two halves of the ring print lying down.",
        solution:says.map((w,i)=>(i+1)+". "+w).join(" "),reusable:false};
    },
    page:{
      note:"Three keys ride on each other in one tight ring. Only the gold key can leave. A new seed cuts new teeth.",
      steps:()=>["Get the gold key off the ring. Its star is your handle.","Slide the keys lengthwise, one at a time. The ring rides up and down with them.",
        "A tooth that points up needs the ring high. A tooth that points down needs it low. It cannot be both.","You win when the gold key is in your hand. To start again, push it back in and mix the keys."],
      info:r=>r.slides+" slides · 3 keys",
      kit:()=>"A new seed needs three new keys. The ring stays."
    }
  };
  globalThis.KeyBunch={solve,survey,heights,pass,steps,carve,recut,read,bases,levels,rigOf,needs,gold:GOLD};
})();
