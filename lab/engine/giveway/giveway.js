// Give Way. Two knobs stand on each other's homes on one loose slab.
//
// The slab has N x N stations joined by channels. The floor under it has
// (N+1) x (N+1) places with bars between some of them. The slab can stand
// one step left or right and one step up or down. A knob's neck stands in a
// channel and its foot stands between the bars.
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
    const A=b.round[1]*N+b.round[0],B=b.cross[1]*N+b.cross[0];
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
  const idOf=(kind,d,ride)=>kind<2?(kind?"cross ":"round ")+names[d]:"slab "+names[d]+["",""," "," "][0]+(ride===3?"":ride===1?", hold cross":ride===2?", hold round":", hold both");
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
    return {N,streets:list(streets,N,N),walls:list(walls,N+1,N+1),round:[+seats[0],+seats[1]],cross:[+seats[2],+seats[3]]};
  };
  const write=b=>{
    const pack=(l,n)=>{ const a=Array(n*n).fill(0); for (const [x,y,d] of l) a[y*n+x]|=d?2:1; return a.join(""); };
    return [b.N,pack(b.streets,b.N),pack(b.walls,b.N+1),[...b.round,...b.cross].join("")].join(" ");
  };
  // One of the eight ways to turn or mirror a board.
  function turned(b,k) {
    const f=n=>([x,y])=>{ if (k&1) x=n-1-x; if (k&2) y=n-1-y; return k&4?[y,x]:[x,y]; };
    const edges=(l,n)=>l.map(([x,y,d])=>{ const p=f(n)([x,y]),q=f(n)(d?[x,y+1]:[x+1,y]),a=p[0]+p[1]<q[0]+q[1]?p:q; return [...a,p[0]===q[0]?1:0]; }).sort((a,b)=>a[1]-b[1]||a[0]-b[0]||a[2]-b[2]);
    return {N:b.N,streets:edges(b.streets,b.N),walls:edges(b.walls,b.N+1),round:f(b.N)(b.round),cross:f(b.N)(b.cross)};
  }
  // TABLE
  // Boards found by a long search, easiest level first: size, channels, bars, homes.
  // In each digit 1 means a link to the right and 2 a link downward. Channels and
  // bars that change nothing are left out. Boards where a slab that stops half way,
  // or twists, would save a push are rejected.
  const tables=[
    ["3 130012000 0100010000300000 0020",
     "3 200320010 0000220000300000 0200",
     "3 200320000 0000220000000000 0200",
     "3 002032000 0000002200000000 2022",
     "3 200310000 0000220000000000 0002",
     "3 122012000 0200002200000000 2022",
     "3 002032000 0000002200000000 2220"],
    ["4 0000330003001110 0000002000112000100001000 3303",
     "4 1310012003000000 0120001200003000000000000 0030",
     "4 1310230011000000 0100001200130000000000000 0030",
     "4 0302033200020000 0020001222001000000000000 3330",
     "4 2000200031200110 0000000000222000030000000 0300",
     "4 0002032210120000 0000000200011320000000000 3330",
     "4 0022022203120000 0000000002013300100000000 3330"],
    ["5 1203001302001300013000100 002000001100001230000320000100000000 4000",
     "5 0000200222003320100200000 000000000000001322001100000000000000 4044",
     "5 0000001300023000120011110 000000002200001200003000001000001100 0444",
     "5 2000020020333202020000000 000000200000122300011100000000000000 0004",
     "5 1113000300013000230001000 000100000300001200001200013000000000 4000",
     "5 0000202222033120010200000 000000000000013322011000000000000000 4440",
     "5 0000020200123320300011110 000000000000020220013110012000001000 4404"],
    ["5 1120212230013120130001100 000000000200012320001210003200000000 4000",
     "5 1131000222131121120000000 012000001000003330032010000000000000 0040",
     "5 2000020310313002030200110 000000000200223200001200001230000000 0004",
     "5 0200203330122203201200000 000000012200031120030020110000000000 4044",
     "5 2030023320322322000000000 000200003200231120010110000000000000 0004",
     "5 2020022232233023000000000 000000000020013310231010000000000000 0400",
     "5 0200223310102000031211100 000000002000131200002220012210000000 4004"]
  ];
  // END TABLE
  function pick(level,seed) {
    const rand=random(seed),list=tables[level]; let b=read(list[rand(list.length)]);
    b=turned(b,rand(8)); if (rand(2)) b={...b,round:b.cross,cross:b.round};
    return b;
  }

  function rig(b,s,sizes) {
    const {m,path,start}=s,P=sizes.P,H=GiveWayMesh.H,[r0,s0,u0,v0]=m.open(start),N=b.N;
    const at=(k,l,u,v)=>({r:[k%N,Math.floor(k/N)],s:[l%N,Math.floor(l/N)],u,v}), code=q=>m.pack(q.r[1]*N+q.r[0],q.s[1]*N+q.s[0],q.u,q.v);
    const home={r:b.round,s:b.cross}, same=(a,c)=>a[0]===c[0] && a[1]===c[1];
    const spot=(q,k)=>{ const n=q[k],f=at(r0,s0,u0,v0),o=f[k]; return {dx:(n[0]-o[0]+q.u-u0)*P,dy:-(n[1]-o[1]+q.v-v0)*P,dz:same(n,home[k])?-H.sink:0}; };
    const pair={r:["Round knob","Round foot"],s:["Cross knob","Cross foot"]},slab=["Slab","Round home","Cross home"];
    const give=(names,p)=>Object.fromEntries(names.map(n=>[n,p]));
    const pose=q=>({...give(slab,{dx:(q.u-u0)*P,dy:-(q.v-v0)*P,dz:0}),...give(pair.r,spot(q,"r")),...give(pair.s,spot(q,"s"))});
    const shift=(p,x,y,z)=>({dx:p.dx+x,dy:p.dy+y,dz:z});
    // A knob leaves its own home with a small lift and drops when it gets home.
    function push(q,k,d,to) {
      const p=spot(q,k),x=DX[d]*P,y=-DY[d]*P,path=[give(pair[k],p)];
      if (p.dz) path.push(give(pair[k],{...p,dz:0}));
      path.push(give(pair[k],shift(p,x,y,0)));
      if (to && same(to[k],home[k])) path.push(give(pair[k],shift(p,x,y,-H.sink)));
      return path;
    }
    // The slab rides over its four bumps, which lift it half a millimetre. A
    // knob that is held stays over its floor place. Held at home, it lifts out first.
    function slide(q,d,ride,to) {
      const x=DX[d]*P,y=-DY[d]*P,lift={},far=give(slab,shift(pose(q).Slab,x,y,0)),drop={};
      for (const [k,bit] of [["r",1],["s",2]]) {
        const p=spot(q,k),go=ride&bit,z=go?p.dz:0,end=to?spot(to,k).dz:z;
        if (p.dz!==z) Object.assign(lift,give(pair[k],{...p,dz:z}));
        if (go) Object.assign(far,give(pair[k],shift(p,x,y,z)));
        if (end!==z) Object.assign(drop,give(pair[k],go?shift(p,x,y,end):{...p,dz:end}));
      }
      return [{},...[lift,far,drop].filter(s=>Object.keys(s).length)];
    }
    const say=(kind,d,ride)=>kind<2?"Push the "+(kind?"cross":"round")+" knob "+names[d]+".":"Push the slab "+names[d]+(ride===3?". Both knobs ride along.":ride===1?". Hold the cross knob where it is.":ride===2?". Hold the round knob where it is.":". Hold both knobs where they are.");
    const list=q=>{ const o=[]; m.each(code(q),(t,kind,d,ride)=>{ const to=at(...m.open(t)); o.push({id:idOf(kind,d,ride),to,say:say(kind,d,ride),path:kind<2?push(q,kind?"s":"r",d,to):slide(q,d,ride,to)}); }); return o; };
    function blocked(q) {
      const can=new Set(list(q).map(x=>x.id)),o=[];
      for (const [kind,k] of [[0,"r"],[1,"s"]]) {
        for (let d=0;d<4;d++) if (!can.has(idOf(kind,d,0))) o.push({id:idOf(kind,d,0),path:push(q,k,d,null)});
        const p=spot(q,k); o.push({id:(kind?"cross":"round")+" lift",path:[give(pair[k],p),give(pair[k],{...p,dz:20})]});
        if (same(q[k],home[k==="r"?"s":"r"])) o.push({id:(kind?"cross":"round")+" into the wrong home",path:[give(pair[k],p),give(pair[k],{...p,dz:-H.sink})]});
      }
      for (let d=0;d<4;d++) for (let ride=0;ride<4;ride++) if (!can.has(idOf(2,d,ride))) o.push({id:idOf(2,d,ride),path:slide(q,d,ride,null)});
      const all=pose(q); o.push({id:"lift the slab",path:[{},Object.fromEntries(Object.entries(all).map(([n,p])=>[n,{...p,dz:p.dz+20}]))]});
      return o;
    }
    const first=at(r0,s0,u0,v0); let p=start; for (const x of path) p=x.q;
    return {start:first,solution:path.map(x=>idOf(x.kind,x.d,x.ride)),won:q=>same(q.r,home.r) && same(q.s,home.s),pose,moves:list,blocked,
      show:{start:pose(first),win:pose(at(...m.open(p)))},press:{"Round home|Slab":.35,"Cross home|Slab":.35,"Round knob|Round foot":.3,"Cross knob|Cross foot":.3,"Rim|Frame":.35,"Bars|Frame":.35,"Slab|Frame":H.hop+.05}};
  }

  engines.giveway={
    title:"Give Way",subtitle:"Swap the two knobs",
    fields:[],printFields:[["pitch","Step (mm)",12.5,20,.5],["clearance","Gap per side (mm)",.15,.6,.05]],
    // More stations get smaller steps, so that every frame is at most 105 mm wide.
    defaults:(level,size)=>({pitch:[[16,18,20],[14,15.5,16.5],[12.5,13,13.5],[12.5,13,13.5]][level][size],clearance:.35}),
    build(p,level,seed) {
      const layout=pick(level,seed),s=measure(layout),z=GiveWayMesh.sizes(layout.N,p.pitch,p.clearance),[r,q,u,v]=s.m.open(s.start),N=layout.N;
      const parts=GiveWayMesh.parts(z,layout,{r:[r%N,Math.floor(r/N)],s:[q%N,Math.floor(q/N)],u,v}), moving=rig(layout,s,z);
      const result={layout,parts,rig:moving,path:moving.solution,
        startText:"The round knob stands on the home of the cross, and the cross on the home of the round one.",winText:"Each knob has sunk into the home of its own shape and colour.",
        setupText:"Press the frame onto the bars. Stand the two feet on the floor, lower the slab over them, press the knobs on, then the rim.",
        metric:[s.steps,"pushes"],secondary:[layout.walls.length,"bars"],difficulty:{metric:"pushes",value:s.steps,unit:"pushes"},
        difficultyNote:"The fewest pushes that swap the two knobs.",
        rules:"Push a knob one step along a channel, or push an arm of the slab to move the whole slab one step. Knobs ride along with the slab unless you hold them. The bars on the floor stop the feet of the knobs.",
        print:"Print every part flat side down, without supports. It takes two plates of 220 mm: bars, frame and rim on one, all the rest on the other.",solution:moving.solution.join(", "),reusable:true};
      result.walkthrough=PuzzleRig.walkthrough(parts,moving,{start:result.startText,end:"Both knobs are home."});
      return result;
    },
    page:{
      note:"Two knobs, a slab of channels you push by its arms, and bars on the floor that stop the knobs. Nothing comes out and every push can be undone. It prints on two plates.",
      steps:()=>["Each knob stands on the home of the other. Swap them.","Push a knob along its channel, or push an arm to slide the whole slab.","Bars on the floor stop the knobs. A knob against a bar also stops the slab.","A knob sinks only into the home of its own shape. Get both down."],
      info:r=>r.metric[0]+" pushes · "+r.layout.walls.length+" bars · "+r.layout.N+" x "+r.layout.N,
      kit:()=>"A new seed needs new bars, frame, slab and homes. Keep the rim, knobs and feet if the frame and the step stay the same."
    }
  };
  globalThis.GiveWay={model,distances,solve,measure,read,write,turned,pick,tables,idOf};
  if (typeof module==="object" && module.exports) module.exports=globalThis.GiveWay;
})();
