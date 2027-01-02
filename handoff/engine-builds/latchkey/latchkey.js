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
  // A new slot. The keyhole is the end of a branch right above the solid stop and points down at it, so the padlock
  // stands upright. Turning the whole plate would give the same puzzle, so no other way round is needed.
  function lay(rand,b,solid=-1) {
    const {N,M}=b;
    for (;;) { const s=solid<0?rand(M*(M-1)):solid,slot=tree(rand,M,s),e=(2*Math.floor(s/M)+3)*N+2*(s%M)+1;
      if (slot[e+1]+slot[e-1]+slot[e+N]===1) return Object.assign(b,{slot,solid:s,e,ed:2,k:e-N}); }
  }
  function tidy(b) {
    const N=b.N; for (let p=0;p<N*N;p++) if (b.slot[p]||p===b.k) b.F[0][p]=b.F[1][p]=0;
    for (const a of [1,-1,N,-N]) b.F[0][b.e+a]=0;                   // The round end of the keyhole needs this room.
    for (const p of [0,N-1,N*N-N,N*N-1]) b.F[0][p]=b.F[1][p]=1;     // The four posts hold the pegs.
    for (const p of LatchkeyMesh.rimSquares(b)) b.F[1][p]=1;        // The rim stands in front like any wall.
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
    const N=2*M+1;
    return tidy(lay(rand,{N,M,F:[0,1].map(()=>Uint8Array.from({length:N*N},()=>rand(2)))}));
  }
  // The start is a full stop (both counts odd) as far from the keyhole as the wanted length allows.
  // It is always pushed in, and its marks never fall on the rim.
  function begin(b,D,Q,aim) {
    const N=b.N,rim=LatchkeyMesh.rimSquares(b); let best=-1,score=-Infinity;
    for (const u of Q) { const p=u>>3,x=p%N,y=(p-x)/N; if (!(u&1)||!(x&1)||!(y&1)||LatchkeyMesh.marks(b,u).some(q=>rim.includes(q))) continue;
      const far=Math.abs(x-b.e%N)+Math.abs(y-Math.floor(b.e/N)),s=-10*Math.abs(D[u]-aim)+3*far; if (s>score) { score=s; best=u; } }
    return best;
  }
  // Take away every wall that stops nothing a player can reach.
  function prune(b) {
    const size=()=>{ let n=0; for (const u of distances(b).Q) each(b,u,()=>n++); return n; };
    const full=size(),N=b.N,posts=[0,N-1,N*N-N,N*N-1],rim=LatchkeyMesh.rimSquares(b);
    for (const F of b.F) for (let p=0;p<N*N;p++) if (F[p] && !posts.includes(p) && !(F===b.F[1] && rim.includes(p))) { F[p]=0; if (size()!==full) F[p]=1; }
  }
  function search(M,aim,seed,budget) {
    const rand=random(seed); let top=null,topScore=-1,best=null,now=-1,still=0;
    for (let n=0;n<budget;n++) {
      if (!best||still>900) { best=fresh(rand,M); now=-1; still=0; }
      const q=copy(best),N=q.N;
      for (let m=1+rand(3);m--;) { const k=rand(20);
        if (k<17) { let p; do p=rand(N*N); while (q.slot[p]); q.F[rand(2)][p]^=1; }
        else lay(rand,q,rand(2)?q.solid:-1); }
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

  // ---- the plates a page deals ----
  // gather() in passed.js made these, so that a page never has to search and a plate can be tested before it is dealt.
  // The README says which of them have passed the leaning test, where a loose key may lean, lift and turn freely.
  const plates=[
    ["3002223044444030040031314440101404014440423130323-36-2-321",
     "3002203244444030040030444331040410104044413230313-40-2-289"],
    ["3021003044433104241012404441341031104444403120003-26-2-321",
     "3012003044431320241010444141340314124444403210003-26-2-69"],
    ["3002023311444010103411414442143402004444403033003-22-2-103",
     "3002033311444010103411414442143412004444403210023-22-2-103",
     "3010003040411124341031404441343431104444403012203-26-2-67",
     "3030203044411320143011444141243034104444403210213-26-2-67",
     "3020203044411314301012444141021434104444403002303-26-2-67",
     "3021203144411324341010404141210434124444403003203-26-2-179",
     "3012003044424220341403114440101034314444403130023-36-2-65",
     "3300203044411334121010444141212434104444403021303-26-2-87",
     "3000123313444210143401414040143004124444423010033-22-2-195",
     "3021303044404010341431314440101034314444403130023-36-2-65",
     "3000213313444010143411414040341224304444403100303-22-2-195",
     "3021203144411304341012404141010434124444403002213-26-2-179",
     "3213203040444024143011444113343010104444413020313-40-2-97",
     "3021003044431312141012444141043034114444403230213-26-2-67",
     "3202003044411314301012444141120434104444403003303-26-2-67",
     "3020003311444010141201414442343434104440403012203-22-2-327",
     "3002023311444010103411414442143420304444403033003-22-2-103",
     "3020203311444010103411414442143402004444403033003-22-2-103",
     "3020203111444030103421414441143421004444403030023-22-2-103",
     "3002023311444010103411414442143402104444403031203-22-2-103"],
    ["301210303244424440012414142111444241303003240141444040141424340244404442321030123-46-2-85",
     "300021203313444140101434040141404443341200343240444440043412203244444440321200003-28-2-243",
     "300302003313444442101420341141424441143414203044404040042304342044404443300203013-28-2-423",
     "320300023044413140103410140044414440040031342044404440243034140044444242303012023-32-2-81",
     "320002213041314441041010340041444041041134242044444040043210340244444442303030303-30-2-135",
     "301220033044414442030424143313444040101120042141444042143404340044404442322330123-46-2-85",
     "300020323044444442210400241044411340343010103240414442043411342344444443310302023-50-2-275",
     "320023003244444442143202143043114440241034203141414442043410340244404441301230033-48-2-567",
     "300033023044404440030414301344444113242001101240444141240414341244424440322112233-52-2-129",
     "300011203113404441303434340141444043141424001040424442243410040044444040321320303-28-2-279",
     "300021203313444442101430103141444440143000342044424441212414003244444440300231203-28-2-129",
     "300330323244444040001434041313404442101000341141444442343014300044444442320320303-46-2-245",
     "302302033044414440103404342313444042103000240141444042341404341044404440323030233-46-2-81",
     "302000123041134440041014342044414042343130140244414443021424303044444440300212003-30-2-259",
     "302213023044404440342034003144444313243001101040444141243414343044424440301202103-52-2-261",
     "322021003244444440143034302143134443241014040041414040343410342044404442301230123-48-2-567",
     "312212123244404440042434120041444313040120101040444141141404341244434440303000233-52-2-261",
     "300312023044404442121434020244404113142124101041444141240434341144404442321011223-52-2-99",
     "301220223044444440032430003113444440301100343141444442143420241044444040303210303-46-2-85",
     "322100213044444440203420143044404442301234210044444131242430101240444441303210113-70-2-229"]
  ];
  // The same plate seen in a mirror. The key is its own mirror image, so what holds for one holds for the other.
  function mirror(b) {
    const N=b.N,at=p=>p-p%N+N-1-p%N,flip=F=>F.map((_,p)=>F[at(p)]),way=d=>4-d&3,u=b.start;
    return {...b,slot:flip(b.slot),F:b.F.map(flip),e:at(b.e),ed:way(b.ed),k:at(b.k),start:pack(at(u>>3),way(u>>1&3),u&1)};
  }
  // All puzzles of a level. An easier level also takes nearer starts on the harder plates with 3 stops a side.
  const dealt=[];
  function deal(level,seed) {
    const list=dealt[level]??=(()=>{
      const [,,least,most]=levels[level],all=(level===3?plates[3]:plates.slice(level,3).flat()).map(read).map(b=>{
        const {D,Q}=distances(b),N=b.N,rim=LatchkeyMesh.rimSquares(b),seen=new Set(),aim=levels[level][1];
        // One start for each stop, far from the keyhole and near the wanted length first.
        const miss=u=>{ const p=u>>3; return Math.abs(D[u]-aim)-Math.abs(p%N-b.e%N)-Math.abs(Math.floor(p/N)-Math.floor(b.e/N)); };
        return [...Q].filter(u=>{ const p=u>>3; return u&1 && p%N&1 && Math.floor(p/N)&1 && D[u]>=least && D[u]<=most && !LatchkeyMesh.marks(b,u).some(q=>rim.includes(q)); })
          .sort((u,v)=>miss(u)-miss(v)||u-v).filter(u=>!seen.has(u>>3) && seen.add(u>>3)).slice(0,3).map(u=>({...b,start:u}));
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
  // The head is drawn lying flat, so it needs its own way to stand. Takes the pose of the key.
  function onTop({m,at},c) {
    const {sizes,Z}=LatchkeyMesh,{wide,gap}=sizes(c),h=gap/2+Z.arm,mix=(a,b,k)=>[0,1,2].map(i=>m[3*i]*a+m[3*i+1]*b+m[3*i+2]*k),[a,b,k]=[mix(1,0,0),mix(0,0,-1),mix(0,1,0)],t=mix(0,h,wide);
    return {m:[a[0],b[0],k[0],a[1],b[1],k[1],a[2],b[2],k[2]],at:at.map((x,i)=>x+t[i])};
  }
  // The same turn written as one angle about one line, which the checker sweeps exactly.
  function axial({m,at}) {
    const t=m[0]+m[4]+m[8],rotate=Math.acos(Math.max(-1,Math.min(1,(t-1)/2)));
    let axis=[m[7]-m[5],m[2]-m[6],m[3]-m[1]];
    if (Math.hypot(...axis)<1e-6) { const s=[0,4,8].map(i=>Math.sqrt(Math.max(0,(m[i]+1)/2))),k=s.indexOf(Math.max(...s)); axis=[0,1,2].map(i=>i===k?s[k]:(m[3*k+i]+m[3*i+k])/(4*s[k])); }
    return {rotate,axis,pivot:[0,0,0],dx:at[0],dy:at[1],dz:at[2]};
  }
  function rigFor(b,parts,c) {
    const both=(f,u)=>({Key:f(u),Head:f(onTop(u,c))}),key=(s,...more)=>both(axial,stand(b,c,s,...more)),free=u=>both(({m,at})=>({matrix:m,t:at}),u);
    const gone=u=>typeof u==="string",last=exits(b)[0],rear=exits(b)[2];
    const pose=u=>u==="out"?key(open(last),0,45):u==="out backwards"?key(open(rear),0,45):key(open(u));
    const turnPath=(u,q,n=12)=>{ const s=open(u),sign=q===1?-1:1; return Array.from({length:n+1},(_,i)=>free(stand(b,c,s,sign*i/n*Math.PI/2))); };
    const shift=(u,dx,dy,dz)=>{ const k=key(open(u)),move=q=>({...q,dx:q.dx+dx,dy:q.dy+dy,dz:q.dz+dz}); return [{},{Key:move(k.Key),Head:move(k.Head)}]; };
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
      for (const m of list) m.inside=s.z;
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
    const built=()=>{ const key=stand(b,c,open(exits(b)[0])),at={Key:key,Head:onTop(key,c)};
      return parts.map(p=>{ const q=at[p.name]; return q?{name:p.name,color:p.color,f:p.f,v:PuzzleGeometry.assemble(p).v.map(v=>[0,1,2].map(i=>q.m[3*i]*v[0]+q.m[3*i+1]*v[1]+q.m[3*i+2]*v[2]+q.at[i]))}:p; }); };
    // For the picture of the win: the key lies on the table beside the plate, resting on the edge of its head and the
    // end of its back arm. The plate rests on its back walls.
    const table=()=>{ const M=LatchkeyMesh,s=M.sizes(c),half=b.N*U/2+M.edge,g=s.gap/2,lean=Math.atan2(M.HEAD.r-s.wide,s.gap+2*M.Z.arm+M.TIP+M.HEAD.high/2),x=Math.cos(lean),y=Math.sin(lean);
      // The shaft points along +x, its head to the right, and the arms point to -y.
      const m=[0,x,-y,-1,0,0,0,y,x],z=-M.Z.plate-h+y*(g+M.Z.arm+M.TIP);
      return both(({m,at})=>({matrix:m,t:at}),{m,at:[-half+30,-half-34,z]}); };
    // Where finger and thumb hold: the edge of the head when the key is pushed in, the flat sides of the back arm when it
    // is pulled out. friction.js reads this.
    const S=LatchkeyMesh.sizes(c),{HEAD,TIP,Z}=LatchkeyMesh,low=-S.gap/2-Z.arm-TIP/2,y=HEAD.high/2;
    const grip=(name,m)=>m.id==="push"||m.id==="pull"||m.id==="out"?name==="Head"&&[[[-HEAD.r,0,y],[HEAD.r,0,y]]]:m.inside?name==="Head"&&[[[-HEAD.r,0,y],[HEAD.r,0,y]],[[0,-HEAD.r,y],[0,HEAD.r,y]]]:name==="Key"&&[[[0,low,0],[0,low,2*S.wide]]];
    return {grip,start:b.start,solution:ids,won:gone,pose,moves,blocked,built,show:{start:pose(b.start),keyhole:pose(exits(b)[0]),win:pose("out"),out:table()},press:{"Head|Key":.2,"Key|Head":.2,"Peg*|*plate":.2,"Peg*|Front plate":.2,"Peg*|Back plate":.2,"Keyhole|*plate":.2,"Keyhole|Front plate":.2,"Keyhole|Back plate":.2},directions:["+z","-z"]};
  }

  engines.latchkey={
    title:"Latchkey",subtitle:"Get the key out",
    // Level and seed choose a plate from the list, so there is nothing else to set.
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
        setupText:"Drop the key in at the keyhole. Work it round until it is pushed in with its front arm between the two arrowheads, pointing their way.",
        metric:[sol.moves,"moves"],secondary:[switches,"times in or out"],difficulty:{metric:"moves",value:sol.moves,unit:"moves"},
        difficultyNote:"The fewest moves from a complete search. One move is one slide, one quarter turn, or one push or pull.",
        counts:{slides,turns,switches,reach:sol.reach},
        rules:"Slide, turn, push and pull the key. Pushed in, its front arm must fit between the front walls. Pulled out, its back arm must fit between the back walls. It comes out only through the raised keyhole.",
        print:"Two plates flat with the walls up, the key lying down, its head and the keyhole rim face down, four pegs standing. No supports.",
        solution:says.map((w,i)=>(i+1)+". "+w).join(" "),reusable:false};
    },
    page:{
      // Both plates have a slot through them, so there is no clear place for a name.
      label:false,view:{yaw:.5,pitch:.85},
      note:"A key trapped in a plate with walls on both sides. Pass a wall on one side by working on the other.",
      steps:r=>["Press the plates back to back with the four pegs, press the keyhole rim in and the round head onto the key. Then drop the key in at the keyhole.","Hold the key between finger and thumb. Slide it along the slot, turn it, push it in or pull it out. When it is pulled out, turn the lock over and hold the toothed arm. One finger alone can jam it.","Pushed in, only the front walls stop it. Pulled up, only the back walls do.","You win when the key lifts out at the keyhole. To set it again, drop it in and work it back between the two arrowheads."],
      info:r=>r.board.M+" x "+r.board.M+" stops · "+r.metric[0]+" moves",
      kit:()=>"Print two new plates. The key, its head, the keyhole rim and the pegs fit every puzzle of this gap."
    }
  };
  globalThis.Latchkey={wobbles,steps,write,read,mirror,deal,plates,begin,each,prune,distances,solve,exits,search,open,pack,copy,tidy,rigFor,stand,levels,DX,DY};
})();
