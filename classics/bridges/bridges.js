// Two crossing rings of twelve pucks. Six carry tall pegs. A peg cannot pass
// under a bridge, so it stops the whole ring. Load after docs/core.js.
//
// Slots 0..11 are the left ring, counterclockwise from its lower crossing at
// -45 degrees. A half turn of the board carries ring 0 onto ring 1. Slots 0
// and 3 are the crossings. Gate i of a ring lies between its places i and i+1.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab, G=PuzzleGeometry;
  const N=12, K=3, S=22, LOW=(1<<11)-1, UNSEEN=255;
  const rings=[G.range(N),G.range(N).map(i=>i===0?K:i===K?0:i<K?N+i-1:N+i-2)];
  const gates=[4,5,6,7,8,9,10];       // Clear of the other track and of the narrow eye.
  const sockets=[0,1].flatMap(ring=>gates.map(gate=>({ring,gate})));
  const eyeSlots=[0,1,2,3,rings[1][1],rings[1][2]];
  const eye=eyeSlots.reduce((m,s)=>m|1<<s,0);
  const names=["left","right"];

  // One-place turns as table lookups. 0 left ccw, 1 left cw, 2 right ccw, 3 right cw.
  const tables=[0,1,2,3].map(q=>{
    const to=G.range(S), ring=rings[q>>1], d=q&1?-1:1;
    ring.forEach((s,i)=>{to[s]=ring[(i+d+N)%N];});
    return [0,11].map(base=>{
      const t=new Int32Array(1<<11);
      for (let x=1;x<t.length;x++) t[x]=t[x&x-1]|1<<to[base+31-Math.clz32(x&-x)];
      return t;
    });
  });
  const step=(x,q)=>tables[q][0][x&LOW]|tables[q][1][x>>>11];
  // A peg waiting on this side of a bridge blocks that direction.
  function blockers(bridges) {
    const m=[0,0,0,0];
    for (const {ring,gate} of bridges) {
      m[2*ring]|=1<<rings[ring][gate];
      m[2*ring+1]|=1<<rings[ring][(gate+1)%N];
    }
    return m;
  }
  const pack=slots=>slots.reduce((m,s)=>m|1<<s,0);
  const unpack=x=>G.range(S).filter(s=>x>>s&1);

  // A turn is one ring moved any number of places without stopping.
  function turns(x,block) {
    const out=[];
    for (let q=0;q<4;q++) for (let y=x,n=1;n<N && !(y&block[q]);n++) {
      y=step(y,q);
      out.push({ring:q>>1,places:q&1?-n:n,state:y});
    }
    return out;
  }
  // Exhaustive search outward from the finished eye. Every turn can be undone,
  // so these are also the distances to the finish.
  const scratch=new Uint8Array(1<<S).fill(UNSEEN);
  function explore(bridges) {
    const block=blockers(bridges), order=[eye], layers=[0];
    scratch[eye]=0;
    for (let at=0,d=0;at<order.length;d++) {
      layers.push(order.length);
      const end=order.length;
      for (;at<end;at++) for (let q=0;q<4;q++)
        for (let y=order[at],n=1;n<N && !(y&block[q]);n++) {
          y=step(y,q);
          if (scratch[y]===UNSEEN) { scratch[y]=d+1; order.push(y); }
        }
    }
    for (const x of order) scratch[x]=UNSEEN;
    // order[layers[d]..layers[d+1]) holds the states d turns away.
    return {order,layers,depth:layers.length-2,block,
      at:d=>order.slice(layers[d]??order.length,layers[d+1]??order.length)};
  }
  const profile=e=>e.layers.join();

  // Shortest in turns, then in places moved.
  function solver(bridges) {
    const e=explore(bridges), dist=new Map(), memo=new Map([[eye,[0,null]]]);
    for (let d=0;d<=e.depth;d++) for (const x of e.at(d)) dist.set(x,d);
    function best(x) {
      if (!memo.has(x)) {
        let pick=[Infinity,null];
        for (const t of turns(x,e.block)) if (dist.get(t.state)===dist.get(x)-1) {
          const cost=Math.abs(t.places)+best(t.state)[0];
          if (cost<pick[0]) pick=[cost,t];
        }
        memo.set(x,pick);
      }
      return memo.get(x);
    }
    return {explored:e,distance:x=>dist.get(x),path(x) {
      if (!dist.has(x)) throw Error("These pegs cannot reach the eye with these bridges.");
      const out=[];
      while (x!==eye) { const t=best(x)[1]; out.push(t); x=t.state; }
      return out;
    }};
  }
  const solve=(start,bridges)=>solver(bridges).path(typeof start==="number"?start:pack(start));

  // Would repeating two or four turns blindly finish it? A blocked turn goes
  // as far as it can. Such a start teaches a knack and nothing else.
  const AMOUNTS=[-5,-4,-3,-2,-1,1,2,3,4,5];
  function rote(start,block,limit=36) {
    const go=(x,ring,a)=>{
      const q=2*ring+(a<0?1:0);
      for (let n=Math.abs(a);n && !(x&block[q]);n--) x=step(x,q);
      return x;
    };
    for (const length of [2,4]) for (let w=0;w<10**length;w++) for (const first of [0,1]) {
      const word=G.range(length).map(i=>AMOUNTS[Math.floor(w/10**i)%10]);
      let x=start;
      for (let n=0;n<limit;n++) {
        x=go(x,first+n&1,word[n%length]);
        if (x===eye) return {first,word,turns:n+1};
        if (x===start && n%length===length-1) break;
      }
    }
    return null;
  }

  const fields=[["turns","Shortest solution (turns)",5,24],["bridges","Number of bridges",["Any","2","3","4"]]];
  function design({turns:want,bridges},seed) {
    const rand=random(seed+want*1000000);
    for (let tries=0;tries<4000;tries++) {
      const count=bridges==="Any"?2+rand(3):Number(bridges), pool=sockets.slice();
      const chosen=G.range(count).map(()=>pool.splice(rand(pool.length),1)[0])
        .sort((a,b)=>a.ring-b.ring || a.gate-b.gate);
      const e=explore(chosen);
      if (e.depth<want) continue;
      // Every bridge must change the puzzle.
      const mine=profile(e);
      if (chosen.some(b=>profile(explore(chosen.filter(c=>c!==b)))===mine)) continue;
      const starts=e.at(want).filter(x=>unpack(x&eye).length<=3);
      for (let i=0;i<4 && starts.length;i++) {
        const start=starts.splice(rand(starts.length),1)[0];
        if (!rote(start,e.block)) return {bridges:chosen,start,explored:e};
      }
    }
    throw Error("No bridge layout matched these settings. Try Any for the number of bridges.");
  }

  const count=x=>unpack(x&eye).length;
  const say=({ring,places})=>"Turn the "+names[ring]+" ring "+Math.abs(places)+
    (Math.abs(places)===1?" place ":" places ")+(places>0?"counterclockwise":"clockwise");

  // Follow each puck and the peg standing in it.
  function frames(parts,start,path,dims) {
    let slots=G.range(S), pegs=unpack(start);   // puck -> slot, peg -> puck
    const frame=(caption,state,move)=>({caption,state,move,slots:slots.slice(),duration:970,
      parts:BridgesMesh.place(parts,slots.map(s=>BridgesMesh.slotPose(s,dims)),pegs,dims)});
    const steps=[frame("Plug in the bridges and stand the six pegs as the sheet shows.",start)];
    for (const t of path) {
      const ring=rings[t.ring];
      slots=slots.map(s=>{const i=ring.indexOf(s); return i<0?s:ring[(i+t.places+N)%N];});
      steps.push(frame(say(t)+". "+(t.state===eye?"All six pegs stand around the eye. You win!":
        count(t.state)+" of 6 pegs are at the eye."),t.state,t));
    }
    return {steps,pegs};
  }
  function pose(r,index,t) {
    const now=r.walkthrough[index];
    if (!index || t>=1) return now.parts;
    const before=r.walkthrough[index-1], {ring,places}=now.move, dims=r.dims;
    const ease=t<=0?0:t*t*(3-2*t);
    const poses=before.slots.map(s=>{
      const i=rings[ring].indexOf(s);
      return i<0?BridgesMesh.slotPose(s,dims):BridgesMesh.pose(ring,i+places*ease,dims);
    });
    return BridgesMesh.place(r.parts,poses,r.pegs,dims);
  }

  // Plan view for the challenge sheet. No solution marks.
  function diagram(layout,finish=false) {
    const dims=BridgesMesh.dims({pitch:20,gap:.3}), at=p=>p[0].toFixed(1)+" "+(-p[1]).toFixed(1);
    const on=new Set(finish?eyeSlots:layout.start), [w,h]=dims.size.map(a=>a+4);
    let s='<svg xmlns="http://www.w3.org/2000/svg" viewBox="'+[-w/2,-h/2,w,h].map(a=>a.toFixed(1)).join(" ")+'">';
    s+='<path fill="#fff" stroke="#222" d="'+BridgesMesh.outline(dims).map(l=>"M"+l.map(at).join("L")+"Z").join("")+'"/>';
    for (let i=0;i<S;i++) {
      const [x,y]=BridgesMesh.slotPose(i,dims);
      s+='<circle class="'+(on.has(i)?"peg":"puck")+'" cx="'+x.toFixed(1)+'" cy="'+(-y).toFixed(1)+
        '" r="'+(on.has(i)?5.5:4)+'" fill="'+(on.has(i)?"#222":"#fff")+'" stroke="#222"/>';
    }
    for (const b of sockets) for (const f of BridgesMesh.feet(b,dims)) s+='<path class="socket" fill="#fff" stroke="#999" stroke-width=".6" d="M'+f.map(at).join("L")+'Z"/>';
    for (const b of layout.bridges) s+='<path class="bridge" fill="#999" stroke="#222" d="M'+
      BridgesMesh.footprint(b,dims).map(at).join("L")+'Z"/>';
    const [px,py]=BridgesMesh.pose(0,7.5,dims);
    return s+'<text x="'+px.toFixed(1)+'" y="'+(-py+2).toFixed(1)+'" font-size="6" text-anchor="middle">gap</text></svg>';
  }

  engines.bridges={
    title:"Bridges",subtitle:"Stand the pegs around the eye",fields,generationFields:fields,
    printFields:[["pitch","Puck spacing (mm)",18,22],["gap","Track clearance per side (mm)",.2,.45,.05]],
    defaults:(level,size)=>({turns:[6,11,16,22][level],bridges:"Any",pitch:[18,20,22][size],gap:.3}),
    model:{N,S,rings,gates,sockets,eye,eyeSlots,pack,unpack,step,blockers,turns,explore,solver,rote,design},
    solve,pose,diagram,
    build(params,level,seed) {
      const d=design(params,seed), start=unpack(d.start), bridges=d.bridges;
      const layout={bridges:bridges.map(b=>({...b})),start};
      const path=solve(d.start,bridges), dims=BridgesMesh.dims(params);
      const parts=BridgesMesh.parts(layout,dims);
      const {steps,pegs}=frames(parts,d.start,path,dims);
      const startText="Put the wide gap in the track on the left. Plug in the bridges and stand the six pegs as the sheet shows.";
      const winText="All six pegs stand around the raised eye in the middle.";
      const where=b=>names[b.ring]+" ring, gate "+(b.gate-3);
      return {parts,layout,dims,pegs,path,walkthrough:steps,reusable:true,
        metric:[path.length,"turns"],secondary:[d.explored.order.length,"reachable positions"],
        difficulty:{metric:"Shortest solution",value:path.length,unit:"turns"},
        difficultyNote:"One turn moves one ring any distance. The same start without bridges needs "+
          solver([]).distance(d.start)+" turns.",
        startText,winText,setupText:startText,
        diagrams:["Bridges: "+bridges.map(where).join(", ")+". Pegs in slots "+start.join(", ")+".",
          "Pegs in slots "+eyeSlots.join(", ")+"."],
        rules:"Push any puck or peg and its whole ring turns. Low pucks pass under a bridge. A peg does not. "+
          "Leave the pegs and bridges plugged in while you play. "+winText,
        print:"Print every part as it lies on the plate, without supports. Drop the pucks in through the wide gap with that ring turned half a place. Leave spare bridges off the board.",
        solution:path.map((t,i)=>(i+1)+". "+say(t)).join("\n")};
    }
  };
})();
