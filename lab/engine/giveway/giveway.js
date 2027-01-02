// Give Way. Two knobs sit in each other's seats in one loose maze block.
//
// The block has N x N stations joined by channels. The floor under it has
// (N+1) x (N+1) places with low walls between some of them. The block can stand
// one step left or right and one step up or down. A knob's neck stands in a
// channel and its foot stands between the floor walls.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab;
  const DX=[1,-1,0,0],DY=[0,0,1,-1],names=["right","left","down","up"];

  // ---- The rule, on whole numbers ----------------------------------------
  // place = r + K*(s + K*(u + 2v)), r and s are stations, u and v the block.
  function model(b) {
    const N=b.N,Q=N+1,K=N*N,street=new Uint8Array(4*K),wall=new Uint8Array(4*Q*Q);
    for (const [x,y,d] of b.streets) { const n=y*N+x,m=d?n+N:n+1; street[4*n+(d?2:0)]=1; street[4*m+(d?3:1)]=1; }
    for (let y=0;y<Q;y++) for (let x=0;x<Q;x++) { const n=4*(y*Q+x); if (x===N) wall[n]=1; if (!x) wall[n+1]=1; if (y===N) wall[n+2]=1; if (!y) wall[n+3]=1; }
    for (const [x,y,d] of b.walls) { const n=y*Q+x,m=d?n+Q:n+1; wall[4*n+(d?2:0)]=1; wall[4*m+(d?3:1)]=1; }
    const A=b.round[1]*N+b.round[0],B=b.square[1]*N+b.square[0];
    const pack=(r,s,u,v)=>r+K*(s+K*(u+2*v)), open=p=>[p%K,Math.floor(p/K)%K,Math.floor(p/K/K)%2,Math.floor(p/K/K/2)];
    // visit(next, kind, direction, ride): kind 0 round knob, 1 square knob, 2 block.
    // ride has bit 1 when the round knob goes along, bit 2 for the square one.
    function each(p,visit) {
      const k=p%K,l=(p-k)/K%K,o=(p-k-K*l)/K/K,u=o%2,v=o>>1;
      const fk=(Math.floor(k/N)+v)*Q+k%N+u,fl=(Math.floor(l/N)+v)*Q+l%N+u;
      for (let d=0;d<4;d++) {
        const dn=DY[d]*N+DX[d],dq=DY[d]*Q+DX[d];
        if (street[4*k+d] && !wall[4*fk+d] && k+dn!==l) visit(p+dn,0,d,0);
        if (street[4*l+d] && !wall[4*fl+d] && l+dn!==k) visit(p+K*dn,1,d,0);
        const U=u+DX[d],V=v+DY[d]; if (U<0 || V<0 || U>1 || V>1) continue;
        for (let ride=3;ride>=0;ride--) {
          const kr=ride&1,lr=ride&2;
          if (kr?wall[4*fk+d]:!street[4*k+(d^1)]) continue;
          if (lr?wall[4*fl+d]:!street[4*l+(d^1)]) continue;
          if (fk+(kr?dq:0)===fl+(lr?dq:0)) continue;
          visit(pack(k-(kr?0:dn),l-(lr?0:dn),U,V),2,d,ride);
        }
      }
    }
    return {N,Q,K,A,B,street,wall,pack,open,each,won:p=>p%K===A && Math.floor(p/K)%K===B,
      starts:[0,1,2,3].map(o=>pack(B,A,o&1,o>>1)),size:4*K*K};
  }
  // Steps to the nearest win from every place. All moves can be undone.
  function distances(m) {
    const dist=new Int16Array(m.size).fill(-1),queue=new Int32Array(m.size); let n=0;
    for (let o=0;o<4;o++) { const p=m.pack(m.A,m.B,o&1,o>>1); dist[p]=0; queue[n++]=p; }
    for (let i=0;i<n;i++) { const d=dist[queue[i]]+1; m.each(queue[i],q=>{ if (dist[q]<0) { dist[q]=d; queue[n++]=q; } }); }
    return {dist,reached:n};
  }
  const idOf=(kind,d,ride)=>kind<2?(kind?"square ":"round ")+names[d]:"block "+names[d]+["",""," "," "][0]+(ride===3?"":ride===1?", hold square":ride===2?", hold round":", hold both");
  // The shortest way, keeping the same hand on the same thing where it can.
  function solve(m,from,dist) {
    const path=[]; let p=from,last=-1;
    while (dist[p]>0) {
      let best=null;
      m.each(p,(q,kind,d,ride)=>{ if (dist[q]!==dist[p]-1) return; const score=(kind===last?4:0)+(ride===3?1:0); if (!best || score>best.score) best={score,q,kind,d,ride}; });
      path.push(best); p=best.q; last=best.kind;
    }
    return path;
  }
  // How a board plays. forks counts places on the shortest way with a choice
  // that is not simply going back. runs counts how often the hand changes over.
  function measure(b) {
    const m=model(b),{dist,reached}=distances(m),start=m.starts.reduce((a,p)=>dist[p]>dist[a]?p:a,m.starts[0]);
    if (dist[start]<0) return null;
    const path=solve(m,start,dist); let p=start,before=-1,forks=0,wrong=0,runs=0,last=-1;
    for (const s of path) { let n=0; m.each(p,q=>{ if (q!==before) n++; }); if (n>1) forks++; wrong+=n-1; if (s.kind!==last || s.kind===2) runs++; last=s.kind; before=p; p=s.q; }
    return {steps:dist[start],start,path,reached,forks,wrong:wrong/path.length,runs,m,dist};
  }
  // ---- Boards ------------------------------------------------------------
  const read=text=>{
    const [n,streets,walls,seats]=text.split(" "),N=+n,list=(t,w,h)=>{ const o=[]; for (let y=0,k=0;y<h;y++) for (let x=0;x<w;x++,k++) { const c=parseInt(t[k],4); if (c&1) o.push([x,y,0]); if (c&2) o.push([x,y,1]); } return o; };
    return {N,streets:list(streets,N,N),walls:list(walls,N+1,N+1),round:[+seats[0],+seats[1]],square:[+seats[2],+seats[3]]};
  };
  const write=b=>{
    const pack=(l,n)=>{ const a=Array(n*n).fill(0); for (const [x,y,d] of l) a[y*n+x]|=d?2:1; return a.join(""); };
    return [b.N,pack(b.streets,b.N),pack(b.walls,b.N+1),[...b.round,...b.square].join("")].join(" ");
  };
  // One of the eight ways to turn or mirror a board.
  function turned(b,k) {
    const f=n=>([x,y])=>{ if (k&1) x=n-1-x; if (k&2) y=n-1-y; return k&4?[y,x]:[x,y]; };
    const edges=(l,n)=>l.map(([x,y,d])=>{ const p=f(n)([x,y]),q=f(n)(d?[x,y+1]:[x+1,y]),a=p[0]+p[1]<q[0]+q[1]?p:q; return [...a,p[0]===q[0]?1:0]; }).sort((a,b)=>a[1]-b[1]||a[0]-b[0]||a[2]-b[2]);
    return {N:b.N,streets:edges(b.streets,b.N),walls:edges(b.walls,b.N+1),round:f(b.N)(b.round),square:f(b.N)(b.square)};
  }
  // TABLE
  // Boards found by a long search, easiest level first: size, channels, walls, seats.
  // In each digit 1 means a link to the right and 2 a link downward.
  const tables=[
    ["4 1212133212201010 0000000000020000100001000 0103",
     "4 3130012231320100 0010000100003000000000000 1131"],
    ["4 1212303011301110 0000000000012200032000000 3303",
     "4 2122213031221010 0002000300003000000000000 1030"],
    ["5 3023232320012101133211000 000000003300002000002300023000000000 2034",
     "5 1221211130213222301211100 000000001030011300001130000000000000 1220"],
    ["5 2311011330222101311011110 201000032000201000033200022300000000 0204"]
  ];
  // END TABLE
  function pick(level,seed) {
    const rand=random(seed),list=tables[level]; let b=read(list[rand(list.length)]);
    b=turned(b,rand(8)); if (rand(2)) b={...b,round:b.square,square:b.round};
    return b;
  }

  function rig(b,s,sizes) {
    const {m,path,start}=s,P=sizes.P,H=GiveWayMesh.H,[r0,s0,u0,v0]=m.open(start),N=b.N;
    const at=(k,l,u,v)=>({r:[k%N,Math.floor(k/N)],s:[l%N,Math.floor(l/N)],u,v}), code=q=>m.pack(q.r[1]*N+q.r[0],q.s[1]*N+q.s[0],q.u,q.v);
    const home={r:b.round,s:b.square}, same=(a,c)=>a[0]===c[0] && a[1]===c[1];
    const spot=(q,k)=>{ const n=q[k],f=at(r0,s0,u0,v0),o=f[k]; return {dx:(n[0]-o[0]+q.u-u0)*P,dy:-(n[1]-o[1]+q.v-v0)*P,dz:same(n,home[k])?-H.drop:0}; };
    const pair={r:["Round knob","Round foot"],s:["Square knob","Square foot"]},slab=["Block","Round seat","Square seat"];
    const give=(names,p)=>Object.fromEntries(names.map(n=>[n,p]));
    const pose=q=>({...give(slab,{dx:(q.u-u0)*P,dy:-(q.v-v0)*P,dz:0}),...give(pair.r,spot(q,"r")),...give(pair.s,spot(q,"s"))});
    const shift=(p,x,y,z)=>({dx:p.dx+x,dy:p.dy+y,dz:z});
    // A knob leaves its own seat with a small lift and drops when it gets home.
    function push(q,k,d,to) {
      const p=spot(q,k),x=DX[d]*P,y=-DY[d]*P,path=[give(pair[k],p)];
      if (p.dz) path.push(give(pair[k],{...p,dz:0}));
      path.push(give(pair[k],shift(p,x,y,0)));
      if (to && same(to[k],home[k])) path.push(give(pair[k],shift(p,x,y,-H.drop)));
      return path;
    }
    // The block rides over its four bumps, which lift it half a millimetre. A
    // knob that is held stays over its floor place. Held at home, it lifts out first.
    function slide(q,d,ride,to) {
      const x=DX[d]*P,y=-DY[d]*P,lift={},far=give(slab,shift(pose(q).Block,x,y,0)),drop={};
      for (const [k,bit] of [["r",1],["s",2]]) {
        const p=spot(q,k),go=ride&bit,z=go?p.dz:0,end=to?spot(to,k).dz:z;
        if (p.dz!==z) Object.assign(lift,give(pair[k],{...p,dz:z}));
        if (go) Object.assign(far,give(pair[k],shift(p,x,y,z)));
        if (end!==z) Object.assign(drop,give(pair[k],go?shift(p,x,y,end):{...p,dz:end}));
      }
      return [{},...[lift,far,drop].filter(s=>Object.keys(s).length)];
    }
    const say=(kind,d,ride)=>kind<2?"Push the "+(kind?"square":"round")+" knob "+names[d]+".":"Push the block "+names[d]+(ride===3?". Both knobs ride along.":ride===1?". Hold the square knob where it is.":ride===2?". Hold the round knob where it is.":". Hold both knobs where they are.");
    const list=q=>{ const o=[]; m.each(code(q),(t,kind,d,ride)=>{ const to=at(...m.open(t)); o.push({id:idOf(kind,d,ride),to,say:say(kind,d,ride),path:kind<2?push(q,kind?"s":"r",d,to):slide(q,d,ride,to)}); }); return o; };
    function blocked(q) {
      const can=new Set(list(q).map(x=>x.id)),o=[];
      for (const [kind,k] of [[0,"r"],[1,"s"]]) {
        for (let d=0;d<4;d++) if (!can.has(idOf(kind,d,0))) o.push({id:idOf(kind,d,0),path:push(q,k,d,null)});
        const p=spot(q,k); o.push({id:(kind?"square":"round")+" lift",path:[give(pair[k],p),give(pair[k],{...p,dz:20})]});
        if (same(q[k],home[k==="r"?"s":"r"])) o.push({id:(kind?"square":"round")+" into the wrong seat",path:[give(pair[k],p),give(pair[k],{...p,dz:-H.drop})]});
      }
      for (let d=0;d<4;d++) for (let ride=0;ride<4;ride++) if (!can.has(idOf(2,d,ride))) o.push({id:idOf(2,d,ride),path:slide(q,d,ride,null)});
      const all=pose(q); o.push({id:"lift the block",path:[{},Object.fromEntries(Object.entries(all).map(([n,p])=>[n,{...p,dz:p.dz+20}]))]});
      return o;
    }
    const first=at(r0,s0,u0,v0); let p=start; for (const x of path) p=x.q;
    return {start:first,solution:path.map(x=>idOf(x.kind,x.d,x.ride)),won:q=>same(q.r,home.r) && same(q.s,home.s),pose,moves:list,blocked,
      show:{start:pose(first),win:pose(at(...m.open(p)))},press:{"Round seat|Block":.35,"Square seat|Block":.35,"Round knob|Round foot":.3,"Square knob|Square foot":.3,"Rim|Base":.35,"Block|Base":H.hop+.05}};
  }

  engines.giveway={
    title:"Give Way",subtitle:"Swap the two knobs",
    fields:[],printFields:[["pitch","Step (mm)",16,20,1],["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:(level,size)=>({pitch:[16,16,18][size],clearance:.35}),
    build(p,level,seed) {
      const layout=pick(level,seed),s=measure(layout),z=GiveWayMesh.sizes(layout.N,p.pitch,p.clearance),[r,q,u,v]=s.m.open(s.start),N=layout.N;
      const parts=GiveWayMesh.parts(z,layout,{r:[r%N,Math.floor(r/N)],s:[q%N,Math.floor(q/N)],u,v}), moving=rig(layout,s,z);
      const result={layout,parts,rig:moving,path:moving.solution,
        startText:"Each knob stands on the other one's seat.",winText:"The round knob has dropped into the round seat and the square knob into the square seat.",
        setupText:"Put the two feet on the floor, lower the block over them, press the knobs on, then the rim.",
        metric:[s.steps,"pushes"],secondary:[layout.walls.length,"walls"],difficulty:{metric:"pushes",value:s.steps,unit:"pushes"},
        difficultyNote:"The fewest pushes that swap the two knobs.",
        rules:"Push a knob one step along a channel, or push the whole block one step. Knobs ride along with the block unless you hold them. Low walls under the block stop the feet of the knobs.",
        print:"Print every part flat side down, without supports.",solution:moving.solution.join(", "),reusable:true};
      result.walkthrough=PuzzleRig.walkthrough(parts,moving,{start:result.startText,end:"Both knobs are home."});
      return result;
    },
    page:{
      note:"Two knobs, one loose block of channels, and low walls on the floor below. Nothing comes out and every push can be undone.",
      steps:()=>["Each knob sits on the seat of the other. Swap them.","Push a knob along its channel, or push the whole block one step.","Low walls under the block stop the knobs. A stuck knob also stops the block.","A knob drops only into the seat of its own shape. Get both down."],
      info:r=>r.metric[0]+" pushes · "+r.layout.walls.length+" walls · "+r.layout.N+" x "+r.layout.N,
      kit:()=>"A new seed needs a new base, block and seats. Keep the rim, knobs and feet if the size stays the same."
    }
  };
  globalThis.GiveWay={model,distances,solve,measure,read,write,turned,pick,tables,idOf};
  if (typeof module==="object" && module.exports) module.exports=globalThis.GiveWay;
})();
