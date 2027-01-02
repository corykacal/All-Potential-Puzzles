// Latchkey. A key with one arm in front of a plate and one behind it.
//
// The plate is N x N squares, N odd. A slot joins the squares into a tree. Any
// other square may carry a wall on the front, on the back, on both or neither.
// A position is (square of the shaft, way the arms point, pushed in or pulled
// out). Pushed in, the front arm lies among the front walls and the back arm
// floats clear. Pulled out it is the other way round. The arms cover the next
// square in the direction they point.
//
//   slide   to the next square of the slot, if the arm's new square is free
//   turn    a quarter, if the corner square and the new square are free
//   push    or pull, if the arm's square is free on the other face
//   out     lift the key out when the arms lie along the keyhole
// "Free" always means no wall on the face the key is working on.
(() => {
  "use strict";
  if (typeof require==="function" && !globalThis.LatchkeyMesh) require("./latchkey-mesh.js");
  const {engines,random}=PuzzleLab, DX=[0,1,0,-1],DY=[1,0,-1,0],ways=["up","right","down","left"];
  const pack=(p,d,z)=>p*8+d*2+z, open=u=>({p:u>>3,d:u>>1&3,z:u&1});

  const clear=(b,z,x,y)=>x<0||y<0||x>=b.N||y>=b.N||!b.F[z][y*b.N+x];
  const shaft=(b,x,y)=>x>=0&&y>=0&&x<b.N&&y<b.N&&(b.slot[y*b.N+x]===1||y*b.N+x===b.k);
  // Calls f(next, kind, steps) for every move. kind: 0 push or pull, 1 and 3 turns, 4 to 7 slides.
  function each(b,u,f) {
    const N=b.N,z=u&1,d=u>>1&3,p=u>>3,x=p%N,y=(p-x)/N,ax=DX[d],ay=DY[d];
    if (clear(b,1-z,x+ax,y+ay)) f(u^1,0,1);
    for (let q=1;q<4;q+=2) { const e=d+q&3; if (clear(b,z,x+DX[e],y+DY[e])&&clear(b,z,x+DX[e]+ax,y+DY[e]+ay)) f(pack(p,e,z),q,1); }
    for (let k=0;k<4;k++) for (let cx=x+DX[k],cy=y+DY[k],n=1;shaft(b,cx,cy)&&clear(b,z,cx+ax,cy+ay);cx+=DX[k],cy+=DY[k],n++) f(pack(cy*N+cx,d,z),4+k,n);
  }
  const exits=b=>[pack(b.e,b.ed,0),pack(b.e,b.ed,1),pack(b.k,b.ed+2&3,0),pack(b.k,b.ed+2&3,1)];
  // Every move can be undone, so one sweep from the keyhole gives the fewest moves from everywhere.
  // Written out flat, because the generator runs it thousands of times. test.js holds it against each().
  const room=new Int32Array(8*13*13);
  function distances(b) {
    const {N,slot,k}=b,D=new Int16Array(N*N*8).fill(-1),Q=room,A=[N,1,-N,-1]; let n=0;
    for (const u of exits(b)) { D[u]=1; Q[n++]=u; }
    // Stops never touch the rim, but an arm may hang over it. Every index below stays on the board.
    for (let h=0;h<n;h++) {
      const u=Q[h],z=u&1,d=u>>1&3,p=u>>3,F=b.F[z],a=A[d],next=D[u]+1;
      if (!b.F[1-z][p+a] && D[u^1]<0) { D[u^1]=next; Q[n++]=u^1; }
      for (let q=1;q<4;q+=2) { const e=d+q&3,v=p*8+e*2+z; if (D[v]<0 && !F[p+A[e]] && !F[p+A[e]+a]) { D[v]=next; Q[n++]=v; } }
      for (let w=0;w<4;w++) for (let c=p+A[w];(slot[c]||c===k) && !F[c+a];c+=A[w]) { const v=c*8+d*2+z; if (D[v]<0) { D[v]=next; Q[n++]=v; } }
    }
    return {D,Q:Q.slice(0,n)};
  }
  function solve(b,from=b.start) {
    const {D,Q}=distances(b); if (D[from]<0) return null;
    const path=[]; let u=from;
    while (D[u]>1) { let best=null; each(b,u,(v,kind,n)=>{ if (D[v]===D[u]-1 && (!best || n<best.n)) best={to:v,kind,n}; }); path.push(best); u=best.to; }
    return {moves:D[from],path,reach:Q.length};
  }

  // Stops per side, moves to aim for, fewest and most moves.
  const levels=[[3,8,7,9],[3,15,14,16],[3,22,18,24],[4,32,28,36]];

  // ---- generator ----
  // One stop, called solid, has no slot. The keyhole points at it. Without it the keyhole would end 2 mm
  // from the next slot, a strip that could snap and that the key could hook round and swing out.
  function tree(rand,M,solid) {
    const N=2*M+1,slot=new Uint8Array(N*N),root=Array.from({length:M*M},(_,i)=>i),find=a=>{ while (root[a]!==a) a=root[a]; return a; },list=[];
    for (let y=0;y<M;y++) for (let x=0;x<M;x++) { if (x+1<M) list.push([x,y,0]); if (y+1<M) list.push([x,y,1]); }
    for (let i=list.length-1;i>0;i--) { const j=rand(i+1); [list[i],list[j]]=[list[j],list[i]]; }
    for (const [x,y,up] of list) { const i=y*M+x,j=up?i+M:i+1,a=find(i),c=find(j); if (a===c||i===solid||j===solid) continue; root[a]=c;
      const p=(2*y+1)*N+2*x+1,s=up?N:1; slot[p]=slot[p+s]=slot[p+2*s]=1; }
    return slot;
  }
  function keyhole(rand,b,solid) {
    const {N,M}=b;
    for (;;) { const d=rand(4),x=solid%M-DX[d],y=Math.floor(solid/M)-DY[d]; if (x<0||y<0||x>=M||y>=M) continue;
      b.solid=solid; b.e=(2*y+1)*N+2*x+1; b.ed=d; b.k=b.e+DX[d]+DY[d]*N; return b; }
  }
  function tidy(b) {
    const N=b.N; for (let p=0;p<N*N;p++) if (b.slot[p]||p===b.k) b.F[0][p]=b.F[1][p]=0;
    for (const a of [1,-1,N,-N]) b.F[0][b.e+a]=b.F[1][b.e+a]=0;     // The round end of the keyhole needs this room.
    for (const p of [0,N-1,N*N-N,N*N-1]) b.F[0][p]=b.F[1][p]=1;     // The four posts hold the pegs.
    for (const p of LatchkeyMesh.dockSquares(b)) b.F[1][p]=1;       // The dock stands in front like any wall.
    return b;
  }
  // Single steps (one square, one quarter, one push or pull) from the keyhole to every position.
  function steps(b) {
    const {D}=distances(b),S=new Map(exits(b).filter(u=>D[u]>=0).map(u=>[u,0]));
    for (const u of S.keys()) each(b,u,(t,k,n)=>{ if (n===1 && !S.has(t)) S.set(t,S.get(u)+1); });
    return S;
  }
  // The keyhole is wide, so a key there can slide and turn at once. With a wall on both corners it slips between
  // them, where the rule allows neither turn. A plate where that saves a step is refused.
  function wobbles(b) {
    const S=steps(b);
    for (const z of [0,1]) for (const s of [1,3]) for (const [from,to,way] of [[b.k,b.e,b.ed+2&3],[b.e,b.k,b.ed]]) {
      const u=S.get(pack(from,way,z)),v=S.get(pack(to,way+s&3,z)); if (u!==undefined && v!==undefined && Math.abs(u-v)>2) return true; }
    return false;
  }
  const copy=b=>({...b,slot:b.slot.slice(),F:[b.F[0].slice(),b.F[1].slice()]});
  function fresh(rand,M) {
    const N=2*M+1,solid=rand(M*M);
    return tidy(keyhole(rand,{N,M,slot:tree(rand,M,solid),F:[0,1].map(()=>Uint8Array.from({length:N*N},()=>rand(2)))},solid));
  }
  // The start is a full stop (both counts odd) as near the keyhole as the wanted length allows.
  // It is always pushed in, which is how a plate lies on the table, and its marks never fall on the dock.
  function begin(b,D,Q,aim) {
    const N=b.N,dock=LatchkeyMesh.dockSquares(b); let best=-1,score=-Infinity;
    for (const u of Q) { const p=u>>3,x=p%N,y=(p-x)/N; if (!(u&1)||!(x&1)||!(y&1)||LatchkeyMesh.marks(b,u).some(q=>dock.includes(q))) continue;
      const far=Math.abs(x-b.e%N)+Math.abs(y-Math.floor(b.e/N)),s=-10*Math.abs(D[u]-aim)-far; if (s>score) { score=s; best=u; } }
    return best;
  }
  // Take away every wall that stops nothing a player can reach.
  function prune(b) {
    const size=()=>{ let n=0; for (const u of distances(b).Q) each(b,u,()=>n++); return n; };
    const full=size(),N=b.N,posts=[0,N-1,N*N-N,N*N-1],dock=LatchkeyMesh.dockSquares(b);
    for (const F of b.F) for (let p=0;p<N*N;p++) if (F[p] && !posts.includes(p) && !(F===b.F[1] && dock.includes(p))) { F[p]=0; if (size()!==full) F[p]=1; }
  }
  function search(M,aim,seed,budget) {
    const rand=random(seed); let top=null,topScore=-1,best=null,now=-1,still=0;
    for (let n=0;n<budget;n++) {
      if (!best||still>900) { best=fresh(rand,M); now=-1; still=0; }
      const q=copy(best),N=q.N;
      for (let m=1+rand(3);m--;) { const k=rand(20);
        if (k<17) { let p; do p=rand(N*N); while (q.slot[p]); q.F[rand(2)][p]^=1; }
        else if (k<18) q.slot=tree(rand,M,q.solid);
        else if (rand(2)) keyhole(rand,q,q.solid);
        else { const solid=rand(M*M); q.slot=tree(rand,M,solid); keyhole(rand,q,solid); } }
      tidy(q);
      const {D,Q}=distances(q); let far=0; for (const u of Q) { const p=u>>3; if (u&1 && p%N&1 && Math.floor(p/N)&1 && D[u]>far) far=D[u]; }
      const walls=F=>{ let n=0; for (let p=0;p<N*N;p++) n+=F[p]; return Math.min(n,.3*N*N); };
      const score=Math.min(far,aim)+.006*Q.length+.06*Math.min(walls(q.F[0]),walls(q.F[1])); still++;
      if (score>=now) { if (score>now) still=0; now=score; best=q; if (now>topScore) { topScore=now; top=copy(q); } }
    }
    prune(top); const {D,Q}=distances(top); top.start=begin(top,D,Q,aim); return top;
  }

  // A plate as text. One digit for each square, row by row: 4 slot, 1 wall in front, 2 wall behind, 3 both, 0 none.
  // Then the square, the way and the start of the keyhole and the key.
  const write=b=>[[...b.slot].map((s,p)=>s?4:b.F[1][p]+2*b.F[0][p]).join(""),b.e,b.ed,b.start].join("-");
  function read(text) {
    const [squares,e,ed,start]=text.split("-"),N=Math.sqrt(squares.length),has=f=>Uint8Array.from(squares,c=>f(+c)?1:0);
    return {N,M:(N-1)/2,slot:has(c=>c===4),F:[has(c=>c&2),has(c=>c&1)],e:+e,ed:+ed,k:+e+[N,1,-N,-1][+ed],start:+start};
  }

  // ---- plates that passed the leaning test ----
  // passed.js made these. On each one a loose key (gap 0.6 mm) that may lean, lift and turn freely wandered everywhere
  // it could, and never stood at a stop the rule forbids nor came closer to the keyhole than the rule says. That takes
  // a minute for each plate, too long for a page, so the page only deals plates from this list.
  const passed=[
    ["3110323030404221140420444440040004304044403330003-10-3-307"],
    ["3013103040104024311421444042300404224444423112023-12-3-67"],
    ["3013203040104004133411404442243412004444403032003-8-1-103",
     "3302003044431114341010404040242214314444403030013-26-2-199",
     "3021223240444004143013444113343010104444403020303-40-2-97"],
    ["301110103040304443142110342044404440303414121044424442142023243244444440311200323-14-3-87"]
  ];
  // The same plate seen in a mirror. The key is its own mirror image, so what holds for one holds for the other.
  function mirror(b) {
    const N=b.N,at=p=>p-p%N+N-1-p%N,flip=F=>F.map((_,p)=>F[at(p)]),way=d=>4-d&3,u=b.start;
    return {...b,slot:flip(b.slot),F:b.F.map(flip),e:at(b.e),ed:way(b.ed),k:at(b.k),start:pack(at(u>>3),way(u>>1&3),u&1)};
  }
  // All puzzles of a level. The leaning test counts from the keyhole, so it covers every start on a plate. An easier
  // level also takes nearer starts on the harder plates with 3 stops a side.
  const dealt=[];
  function deal(level,seed) {
    const list=dealt[level]??=(()=>{
      const [,,least,most]=levels[level],all=(level===3?passed[3]:passed.slice(level,3).flat()).map(read).map(b=>{
        const {D,Q}=distances(b),N=b.N,dock=LatchkeyMesh.dockSquares(b),seen=new Set(),aim=levels[level][1];
        // One start for each stop, nearest to the wanted length first.
        return [...Q].filter(u=>{ const p=u>>3; return u&1 && p%N&1 && Math.floor(p/N)&1 && D[u]>=least && D[u]<=most && !LatchkeyMesh.marks(b,u).some(q=>dock.includes(q)); })
          .sort((u,v)=>Math.abs(D[u]-aim)-Math.abs(D[v]-aim)||u-v).filter(u=>!seen.has(u>>3) && seen.add(u>>3)).slice(0,3).map(u=>({...b,start:u}));
      }),out=[];
      for (let n=0;n<3;n++) for (const turn of [b=>b,mirror]) for (const starts of all) if (starts[n]) out.push(turn(starts[n]));
      return out;
    })();
    return copy(list[seed%list.length]);
  }

  // ---- the moving model ----
  // The key lies flat in `parts`. This stands it up at a square, pointing along d.
  function stand(b,c,{p,d,z},turned=0,lift=0) {
    const {mid,sizes,Z}=LatchkeyMesh,N=b.N,a=Math.PI/2-d*Math.PI/2+turned,x=Math.round(Math.cos(a)*1e12)/1e12,y=Math.round(Math.sin(a)*1e12)/1e12,w=sizes(c).wide;
    const m=[x,0,y,y,0,-x,0,1,0];            // columns: along the arm, up, across
    const at=[mid(N,p%N)-w*y,mid(N,Math.floor(p/N))+w*x,(z?-1:1)*Z.wall/2+lift];
    return {m,at};
  }
  // The same turn written as one angle about one line, which the checker sweeps exactly.
  function axial({m,at}) {
    const t=m[0]+m[4]+m[8],rotate=Math.acos(Math.max(-1,Math.min(1,(t-1)/2)));
    let axis=[m[7]-m[5],m[2]-m[6],m[3]-m[1]];
    if (Math.hypot(...axis)<1e-6) { const s=[0,4,8].map(i=>Math.sqrt(Math.max(0,(m[i]+1)/2))),k=s.indexOf(Math.max(...s)); axis=[0,1,2].map(i=>i===k?s[k]:(m[3*k+i]+m[3*i+k])/(4*s[k])); }
    return {rotate,axis,pivot:[0,0,0],dx:at[0],dy:at[1],dz:at[2]};
  }
  function rigFor(b,parts,c) {
    const key=(s,...more)=>({Key:axial(stand(b,c,s,...more))}),free=u=>({Key:(({m,at})=>({matrix:m,t:at}))(u)});
    const gone=u=>typeof u==="string",last=exits(b)[0],rear=exits(b)[2];
    const pose=u=>u==="out"?key(open(last),0,45):u==="out backwards"?key(open(rear),0,45):key(open(u));
    const turnPath=(u,q,n=12)=>{ const s=open(u),sign=q===1?-1:1; return Array.from({length:n+1},(_,i)=>free(stand(b,c,s,sign*i/n*Math.PI/2))); };
    const shift=(u,dx,dy,dz)=>{ const k=key(open(u)).Key; return [{},{Key:{...k,dx:k.dx+dx,dy:k.dy+dy,dz:k.dz+dz}}]; };
    const exit=u=>exits(b).includes(u),U=LatchkeyMesh.U,h=LatchkeyMesh.Z.wall;
    function moves(u) {
      if (gone(u)) return [];
      const list=[],s=open(u);
      each(b,u,(to,kind,n)=>{
        if (kind===0) list.push({id:s.z?"pull":"push",to,say:s.z?"Pull the key up until it stops.":"Push the key all the way in.",path:shift(u,0,0,s.z?h:-h)});
        else if (kind<4) list.push({id:kind===1?"cw":"ccw",to,say:"Turn the key to point "+ways[to>>1&3]+".",path:turnPath(u,kind),dense:true});
        else list.push({id:ways[kind-4]+n,to,say:"Slide "+ways[kind-4]+(n>1?", "+n+" squares.":"."),path:shift(u,n*U*DX[kind-4],n*U*DY[kind-4],0)});
      });
      if (exit(u)) {
        const back=s.p===b.k,to=back?"out backwards":"out";
        list.push({id:"out",to,say:"Lift the key out.",path:[{},pose(to)]});
      }
      return list;
    }
    function blocked(u) {
      if (gone(u)) return [];
      const ok=new Set(moves(u).map(m=>m.id)),s=open(u),list=[];
      for (let k=0;k<4;k++) if (!ok.has(ways[k]+1)) list.push({id:ways[k]+"!",path:shift(u,U*DX[k],U*DY[k],0)});
      if (!ok.has("push")&&!s.z) list.push({id:"push!",path:shift(u,0,0,-h)});
      if (!ok.has("pull")&&s.z) list.push({id:"pull!",path:shift(u,0,0,h)});
      if (!ok.has("cw")) list.push({id:"cw!",dense:true,path:turnPath(u,1,2)});
      if (!ok.has("ccw")) list.push({id:"ccw!",dense:true,path:turnPath(u,3,2)});
      if (!exit(u)) list.push({id:"lift out!",path:shift(u,0,0,45)});
      list.push({id:"push through!",path:shift(u,0,0,-30)});
      return list;
    }
    const sol=solve(b); let u=b.start; const ids=[];
    for (const s of sol.path) { const m=moves(u).find(m=>m.to===s.to); ids.push(m.id); u=m.to; } ids.push("out");
    // Built with the key in the keyhole, because that is the only way it goes in.
    const built=()=>{ const {m,at}=stand(b,c,open(exits(b)[0])); return parts.map(p=>p.name!=="Key"?p:{name:p.name,color:p.color,f:p.f,v:PuzzleGeometry.assemble(p).v.map(q=>[0,1,2].map(i=>m[3*i]*q[0]+m[3*i+1]*q[1]+m[3*i+2]*q[2]+at[i]))}); };
    // For the picture of the win: the key lies on the table beside the plate, which rests on its back walls.
    const table=()=>{ const q=parts.find(p=>p.name==="Key"),[x,y]=q.center,half=b.N*U/2+LatchkeyMesh.edge; return {Key:{rotate:Math.PI/2,pivot:[x,y,0],dx:-half+q.size[1]/2+4-x,dy:-half-12-q.size[0]/2-y,dz:-LatchkeyMesh.Z.plate-h}}; };
    return {start:b.start,solution:ids,won:gone,pose,moves,blocked,built,show:{start:pose(b.start),keyhole:pose(exits(b)[0]),win:pose("out"),out:table()},press:{"Peg*|*plate":.2,"Peg*|Front plate":.2,"Peg*|Back plate":.2,"Dock|*plate":.2,"Dock|Front plate":.2,"Dock|Back plate":.2},directions:["+z","-z"]};
  }

  engines.latchkey={
    title:"Latchkey",subtitle:"Get the key out",
    // Level and seed choose a plate that passed the leaning test, so there is nothing else to set.
    fields:[],
    printFields:[["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:()=>({clearance:.35}),
    // found holds parts that a page has already made in the background.
    build(p,level,seed,found) {
      const b=deal(level,seed),sol=solve(b),parts=found?.parts||LatchkeyMesh.parts(b,p),rig=rigFor(b,parts,p.clearance);
      const count=k=>sol.path.filter(k).length,turns=count(s=>s.kind===1||s.kind===3),switches=count(s=>s.kind===0),slides=count(s=>s.kind>3);
      let at=rig.start; const says=rig.solution.map(id=>{ const m=rig.moves(at).find(m=>m.id===id); at=m.to; return m.say; });
      const layout={N:b.N,slot:[...b.slot].join(""),front:[...b.F[1]].join(""),back:[...b.F[0]].join(""),hole:[b.e,b.ed],start:b.start};
      const startText="The key is stuck in the slot.",winText="The key is out in your hand.";
      return {layout,board:b,parts,rig,walkthrough:PuzzleRig.walkthrough(parts,rig,{start:startText,end:winText}),path:rig.solution,startText,winText,
        setupText:"Drop the key in at the dock. Work it round until it is pushed in with its front arm between the two arrowheads, pointing their way.",
        metric:[sol.moves,"moves"],secondary:[switches,"times in or out"],difficulty:{metric:"moves",value:sol.moves,unit:"moves"},
        difficultyNote:"The fewest moves from a complete search. One move is one slide, one quarter turn, or one push or pull.",
        counts:{slides,turns,switches,reach:sol.reach},
        rules:"Slide, turn, push and pull the key. Pushed in, its front arm must fit between the front walls. Pulled out, its back arm must fit between the back walls. It comes out only through the wide keyhole in the dock.",
        print:"Two plates flat with the walls up, the key lying down, the dock face down, four pegs standing. No supports.",
        solution:says.map((w,i)=>(i+1)+". "+w).join(" "),reusable:false};
    },
    page:{
      // Both plates have a slot through them, so there is no clear place for a name.
      label:false,view:{yaw:.5,pitch:.85},
      note:"A key trapped in a plate with walls on both sides. Pass a wall on one side by working on the other.",
      steps:r=>["Press the plates back to back with the four pegs, press the dock in, then drop the key in there.","Slide the key along the slot, turn it, push it in or pull it out.","Pushed in, only the front walls stop it. Pulled up, only the back walls do.","You win when the key lifts out at the dock. To set it again, drop it in and work it back between the two arrowheads."],
      info:r=>r.board.M+" x "+r.board.M+" stops · "+r.metric[0]+" moves",
      kit:()=>"Print two new plates. The key, the dock and the pegs fit every puzzle of this gap."
    }
  };
  globalThis.Latchkey={wobbles,steps,write,read,mirror,deal,passed,begin,each,prune,distances,solve,exits,search,open,pack,copy,tidy,rigFor,stand,levels,DX,DY};
})();
