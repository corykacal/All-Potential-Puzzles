// DOME. Seven posts turn in place, a sixth of a turn at a time.
(() => {
  "use strict";
  const {engines,random}=PuzzleLab, N=7, S=6**N, range=n=>Array.from({length:n},(_,i)=>i);
  const pow=range(N).map(i=>6**i);
  // Post 0 is the centre. Posts 1 to 6 stand at 0, 60 up to 300 degrees.
  const next=range(N).map(i=>range(6).map(d=>{
    const at=i=>i?[Math.cos((i-1)*Math.PI/3),Math.sin((i-1)*Math.PI/3)]:[0,0], [x,y]=at(i);
    return range(N).findIndex(j=>{ const [u,v]=at(j); return Math.hypot(u-x-Math.cos(d*Math.PI/3),v-y-Math.sin(d*Math.PI/3))<.01; });
  }));
  // The rule. A post may turn when every sharp corner that passes a neighbour
  // meets a scooped side there. Sides and corners are numbered in the dome pose.
  function stopper(layout,a,i,way) {
    for (let d=0;d<6;d++) {
      const j=next[i][d]; if (j<0) continue;
      const corner=(way>0?d-1:d)-a[i]+12;
      if (layout.corners[i]>>corner%6&1 && layout.flats[j]>>(d+3-a[j]+6)%6&1) return j;
    }
    return -1;
  }
  const turned=(a,i,way)=>a.map((q,k)=>k===i?(q+way+6)%6:q);
  const won=a=>a.slice(1).every(q=>!q);
  const code=a=>a.reduce((s,q,i)=>s+q*pow[i],0), decode=s=>range(N).map(i=>Math.floor(s/pow[i])%6);

  // Clicks to the nearest dome from everywhere, by one sweep back from the domes.
  function distances(layout) {
    const D=new Int16Array(S).fill(-1), Q=new Int32Array(S); let n=0;
    // open[i][own turn][way] lists which neighbours must show a scoop.
    const dig=new Uint8Array(N);
    const sharp=range(N).map(i=>range(6).map(q=>[-1,1].map(w=>range(6).filter(d=>next[i][d]>=0 && layout.corners[i]>>((w>0?d-1:d)-q+12)%6&1).map(d=>[next[i][d],d]))));
    const flat=range(N).map(j=>range(6).map(d=>range(6).map(q=>layout.flats[j]>>(d+3-q+6)%6&1)));
    for (let q=0;q<6;q++) { D[q]=0; Q[n++]=q; }
    for (let h=0;h<n;h++) {
      const s=Q[h]; let x=s; for (let i=0;i<N;i++) { const y=(x/6)|0; dig[i]=x-6*y; x=y; }
      for (let i=0;i<N;i++) for (let w=0;w<2;w++) {
        let ok=true; for (const [j,d] of sharp[i][dig[i]][w]) if (flat[j][d][dig[j]]) { ok=false; break; }
        if (!ok) continue;
        const q=dig[i], t=w?(q===5?s-5*pow[i]:s+pow[i]):(q===0?s+5*pow[i]:s-pow[i]);
        if (D[t]<0) { D[t]=D[s]+1; Q[n++]=t; }
      }
    }
    return {D,Q:Q.subarray(0,n)};
  }
  // Found by a long search, easiest level first. Corners, then sides, as bit masks.
  const found=[
   [
    "0 36 2 9 33 50 24|51 27 42 35 43 61 22"
   ],
   [
    "46 18 41 13 7 5 47|49 5 53 2 2 0 30",
    "9 13 33 32 45 40 17|12 8 5 62 57 9 61",
    "40 52 19 16 11 21 22|40 38 57 25 45 18 40",
    "0 36 2 9 33 50 24|51 27 42 35 43 61 22"
   ],
   [
    "44 61 3 2 36 55 47|25 45 62 36 14 11 36",
    "13 9 36 48 47 17 23|23 30 50 22 40 29 49",
    "40 32 8 51 9 17 22|62 35 57 38 0 47 19"
   ],
   [
    "24 25 4 37 43 50 59|39 59 55 51 4 62 20",
    "45 47 52 51 58 29 51|9 18 51 26 38 45 14",
    "12 8 30 40 13 10 55|53 47 57 43 31 23 59"
   ]
  ];
  // A pattern can also be used turned round or mirrored, which makes 12 of each.
  const spin=(m,n)=>(m<<n|m>>6-n)&63, flip=(m,f)=>range(6).reduce((s,k)=>s|(m>>k&1)<<f(k),0);
  function pattern(level,pick) {
    const list=found[level]; let [corners,flats]=list[pick%list.length].split("|").map(r=>r.split(" ").map(Number));
    const n=Math.floor(pick/list.length)%6, mirror=Math.floor(pick/list.length/6)%2;
    if (mirror) { const to=i=>i?(7-i)%6+1:0; corners=range(N).map(i=>flip(corners[to(i)],k=>5-k)); flats=range(N).map(i=>flip(flats[to(i)],k=>(6-k)%6)); }
    const from=i=>i?(i-1+6-n)%6+1:0;
    return {corners:range(N).map(i=>spin(corners[from(i)],n)),flats:range(N).map(i=>spin(flats[from(i)],n))};
  }
  const label=(i,way)=>i+(way>0?"+":"-");
  function rigOf(layout,parts,p,start,solution) {
    const M=globalThis.DomeMesh, s=M.sizes(p), T=Math.PI/3, pivot=i=>[...M.spot(s,i),0];
    const clip=Object.fromEntries(range(N).map(i=>{ const c=parts.find(q=>q.name==="Clip "+(i+1)).center; return ["Clip "+(i+1),{rotate:Math.PI/2,axis:[1,0,0],pivot:[...c]}]; }));
    const pose=a=>({...clip,...Object.fromEntries(a.map((q,i)=>[M.names[i],{rotate:q*T,pivot:pivot(i)}]))});
    const path=(a,i,way)=>[{},{[M.names[i]]:{rotate:(a[i]+way)*T,pivot:pivot(i)}}];
    const both=f=>range(N).flatMap(i=>[1,-1].flatMap(way=>f(i,way)));
    const say=(i,way)=>"Turn "+(i?"post "+i:"the centre")+" one click "+(way>0?"left.":"right.");
    return {start,solution,won,pose,
      moves:a=>both((i,way)=>stopper(layout,a,i,way)<0?[{id:label(i,way),to:turned(a,i,way),say:say(i,way),path:path(a,i,way)}]:[]),
      blocked:a=>[...both((i,way)=>stopper(layout,a,i,way)<0?[]:[{id:label(i,way),path:path(a,i,way)}]),
        ...range(N).map(i=>({id:"lift "+i,path:[{},{[M.names[i]]:{rotate:a[i]*T,pivot:pivot(i),dz:20},["Clip "+(i+1)]:{...clip["Clip "+(i+1)],dz:20}}]}))],
      show:{start:pose(start),win:pose([0,0,0,0,0,0,0]),flower:pose([0,3,3,3,3,3,3])},
      press:{"Clip*|*":1.5}};
  }
  engines.dome={
    title:"Dome",subtitle:"Make one smooth hill",
    fields:[["minimum","Fewest turns",4,40]],
    printFields:[["pitch","Post pitch (mm)",40,46,1],["clearance","Gap per side (mm)",.15,.6,.05]],
    defaults:(level,size)=>({minimum:[10,16,24,36][level],pitch:44,clearance:.35}),
    build(p,level,seed) {
      const rand=random(seed), layout=pattern(level,rand(found[level].length*12)), {D,Q}=distances(layout);
      const pool=[...Q].filter(s=>Math.abs(D[s]-p.minimum)<=1 && decode(s).slice(1).filter(q=>q).length>4);
      let a=decode(pool[rand(pool.length)]); const start=a, solution=[];
      while (!won(a)) { const d=D[code(a)]; let best=null; for (let i=0;i<N;i++) for (const w of [1,-1]) if (stopper(layout,a,i,w)<0) { const b=turned(a,i,w); if (D[code(b)]===d-1 && (!best || label(i,w)===solution.at(-1))) best=[label(i,w),b]; } solution.push(best[0]); a=best[1]; }
      const parts=DomeMesh.parts(layout,p), rig=rigOf(layout,parts,p,start,solution);
      rig.built=()=>PuzzleRig.frame(parts,rig,[0,0,0,0,0,0,0]);
      return {layout:{...layout,start},parts,rig,path:solution,
        walkthrough:PuzzleRig.walkthrough(parts,rig,{start:"Seven posts, all askew.",end:"One smooth hill."}),
        startText:"The posts are turned every way.",winText:"The seven tops make one smooth hill.",setupText:"Twist posts at random for a minute.",
        metric:[solution.length,"turns"],secondary:[7,"posts"],difficulty:{metric:"turns",value:solution.length,unit:"turns"},difficultyNote:"",
        rules:"Turn one post at a time.",print:"Print everything as it lies.",solution:"Follow the turns.",reusable:false};
    },
    page:{note:"Seven posts turn in place.",steps:()=>["Twist posts at random.","Turn one post at a time.","A sharp corner needs a scoop to pass.","Stop when the tops make one smooth hill."],
      info:r=>"7 posts · "+r.metric[0]+" turns",kit:()=>"New posts."}
  };
  globalThis.DomeRule={pattern,found,next,stopper,turned,won,distances,code,decode,S};
})();
